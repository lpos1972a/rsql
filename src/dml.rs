//! INSERT, UPDATE, DELETE, MERGE e UPDATE OR INSERT, com restrições e gatilhos.

use crate::disk::Stash;
use crate::ast::*;
use crate::catalog::*;
use crate::compile::*;
use crate::error::*;
use crate::exec::*;
use crate::optimizer::{Join, Leaf};
use crate::plan::*;
use crate::psql;
use crate::store::{Snap, TxMode};
use crate::value::*;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;
use std::sync::Arc;

// ---------------------------------------------------------------- regras da tabela

pub struct Fk {
    name: String,
    /// Colunas locais, na ordem do índice referenciado.
    cols: Vec<usize>,
    parent: Arc<Relation>,
    parent_index: u32,
    classes: Vec<Desc>,
}
pub struct RefBy {
    name: String,
    child: Arc<Relation>,
    index: u32,
    /// Colunas da filha e as correspondentes nesta tabela.
    cols: Vec<usize>,
    mine: Vec<usize>,
    on_update: RefAction,
    on_delete: RefAction,
}

/// Regras compiladas de uma tabela ou visão.
pub struct RelC {
    pub rel: Arc<Relation>,
    nslots: usize,
    defaults: HashMap<usize, Expr>,
    checks: Vec<(String, u32, Expr)>,
    domains: Vec<(String, Arc<DomainCheck>, usize)>,
    pub fks: Vec<Fk>,
    pub refs: Vec<RefBy>,
    trigs: HashMap<(bool, char), Vec<Arc<Trigger>>>,
}
impl RelC {
    pub fn has_triggers(&self, ev: char) -> bool {
        [true, false].iter().any(|b| self.trigs.get(&(*b, ev)).is_some_and(|v| !v.is_empty()))
    }
}

impl Att {
    pub fn rel_c(&self, name: &str) -> Res<Arc<RelC>> {
        if let Some(r) = self.rels.borrow().1.get(name) {
            return Ok(r.clone());
        }
        let cat = self.catalog();
        let rel = cat.relations.get(name).cloned().ok_or_else(|| gds("relnotdef").s(name))?;
        let mut c = Compiler::new(self, cat.clone(), "");
        c.check = false;
        let slot = c.slot();
        let mut defaults = HashMap::new();
        let mut domains = vec![];
        for f in rel.fields.iter().filter(|f| f.computed.is_none()) {
            let dom = f.domain.as_ref().and_then(|d| cat.domains.get(d));
            if let Some(t) = f.default.as_ref().or(dom.and_then(|d| d.default.as_ref())) {
                defaults.insert(f.id, c.meta_expr(t, vec![], &f.desc)?);
            }
            if let Some(i) = &f.identity {
                let g = cat.generators.get(&i.generator).ok_or_else(|| gds("gennotdef").s(&i.generator))?;
                defaults.insert(f.id, Expr::GenId(g.id, g.increment, None));
            }
            if let (Some(d), Some(n)) = (dom, &f.domain) {
                if d.check.is_some() {
                    domains.push((f.name.clone(), c.domain_check(n)?, f.id));
                }
            }
        }
        let mut item = Compiler::table_item(&rel, slot, &rel.name);
        c.computed(&rel, &mut item)?;
        let (mut checks, mut fks) = (vec![], vec![]);
        for k in &rel.constraints {
            match &k.kind {
                ConType::Check { text, trig } => checks.push((k.name.clone(), *trig, c.check_expr(text, vec![item.clone()])?)),
                ConType::Foreign { index, table, ref_index, .. } => {
                    let (Some(p), Some(pi), Some(ix)) = (cat.relations.get(table), cat.indexes.get(ref_index), cat.indexes.get(index)) else { continue };
                    let cols = ix.cols.iter().filter_map(|c| rel.field(c).map(|f| f.id)).collect();
                    let classes = pi.cols.iter().filter_map(|c| p.field(c).map(|f| f.desc)).collect();
                    fks.push(Fk { name: k.name.clone(), cols, parent: p.clone(), parent_index: pi.id, classes });
                }
                _ => {}
            }
        }
        let mut refs = vec![];
        for (child, k) in cat.referencing(name) {
            let ConType::Foreign { index, ref_index, on_update, on_delete, .. } = &k.kind else { continue };
            let (Some(ix), Some(pi)) = (cat.indexes.get(index), cat.indexes.get(ref_index)) else { continue };
            refs.push(RefBy {
                name: k.name.clone(),
                cols: ix.cols.iter().filter_map(|c| child.field(c).map(|f| f.id)).collect(),
                mine: pi.cols.iter().filter_map(|c| rel.field(c).map(|f| f.id)).collect(),
                child,
                index: ix.id,
                on_update: *on_update,
                on_delete: *on_delete,
            });
        }
        let mut trigs = HashMap::new();
        if !self.no_triggers.get() {
            for b in [true, false] {
                for ev in ['I', 'U', 'D'] {
                    trigs.insert((b, ev), cat.table_triggers(name, b, ev));
                }
            }
        }
        let r = Arc::new(RelC { rel, nslots: c.nslots, defaults, checks, domains, fks, refs, trigs });
        self.rels.borrow_mut().1.insert(name.into(), r.clone());
        Ok(r)
    }

    /// Valor padrão de uma coluna.
    fn default(&self, r: &RelC, id: usize, c: &Ctx) -> Res<Value> {
        match r.defaults.get(&id) {
            Some(e) => self.eval(e, &mut Frame::new(c.clone(), r.nslots, Rc::new([]))),
            None => Ok(Value::Null),
        }
    }

    pub fn default_of(&self, r: &RelC, id: usize, c: &Ctx) -> Res<Value> {
        self.default(r, id, c)
    }
    /// Confere as chaves estrangeiras dos registros já gravados.
    pub fn check_existing(&self, c: &Ctx, rel: &Relation) -> Res<()> {
        let r = self.rel_c(&rel.name)?;
        let t = self.table(rel, &c.tx)?;
        let g = self.db.take_snap();
        let mut from = Some(0);
        while let Some(n) = from {
            let mut rows = vec![];
            from = t.scan(&self.db, Snap { tx: c.tx.id, cn: g.cn }, n, u64::MAX, 1024, &mut rows)?;
            rows.iter().try_for_each(|(_, row)| self.check_parents(c, &r, row, None))?;
        }
        Ok(())
    }

    fn validate(&self, c: &Ctx, r: &RelC, row: &Row, update: bool) -> Res<()> {
        let nulls = |to: usize| match r.rel.fields.iter().take(to).find(|f| f.not_null && f.computed.is_none() && row.get(f.id).is_none_or(Value::is_null)) {
            Some(f) => Err(gds("not_valid").s(format!("\"{}\".\"{}\"", r.rel.name, f.name)).s("*** null ***")),
            None => Ok(()),
        };
        if r.checks.is_empty() && r.domains.is_empty() {
            return nulls(usize::MAX);
        }
        // Os CHECKs da tabela são gatilhos e vêm antes da validação, que segue a ordem das colunas.
        let mut f = Frame::new(c.clone(), r.nslots, Rc::new([]));
        f.slots[0] = Some(Rec { row: row.clone(), rel: r.rel.id, recno: 0 });
        for (n, trig, e) in &r.checks {
            if self.eval(e, &mut f)?.as_bool() == Some(false) {
                return Err(gds("check_constraint").s(n).s(&r.rel.name).gds("stack_trace").s(format!("At trigger 'CHECK_{}'", trig + update as u32)));
            }
        }
        for (n, d, id) in &r.domains {
            if let Err(e) = self.domain_ok(d, row.get(*id).unwrap_or(&Value::Null), &mut f, || format!("\"{}\".\"{n}\"", r.rel.name)) {
                nulls(r.rel.fields.iter().position(|f| f.id == *id).unwrap_or(0))?;
                return Err(e);
            }
        }
        nulls(usize::MAX)
    }

    fn fire(&self, c: &Ctx, r: &RelC, before: bool, ev: char, old: Option<&Rec>, new: &mut Option<Rec>) -> Res<()> {
        let Some(v) = r.trigs.get(&(before, ev)) else { return Ok(()) };
        for t in v {
            psql::fire_trigger(self, c, t, ev, old, new)?;
        }
        Ok(())
    }

    fn can_write(&self, c: &Ctx, rel: &Relation) -> Res<()> {
        if c.tx.mode.read_only && !matches!(rel.kind, RelKind::GttDelete | RelKind::GttPreserve) {
            return Err(gds("read_only_trans"));
        }
        Ok(())
    }

    fn key_of(&self, row: &Row, cols: &[usize], classes: &[Desc]) -> Res<Option<Vec<u8>>> {
        let mut k = vec![];
        for (i, d) in cols.iter().zip(classes) {
            let v = row.get(*i).unwrap_or(&Value::Null);
            if v.is_null() {
                return Ok(None);
            }
            push_key(&mut k, v, KeyClass::of(d));
        }
        Ok(Some(k))
    }
    fn check_parents(&self, c: &Ctx, r: &RelC, row: &Row, old: Option<&Row>) -> Res<()> {
        for k in &r.fks {
            let Some(key) = self.key_of(row, &k.cols, &k.classes)? else { continue };
            if let Some(o) = old {
                if self.key_of(o, &k.cols, &k.classes)?.as_ref() == Some(&key) {
                    continue;
                }
            }
            let t = self.table(&k.parent, &c.tx)?;
            let fail = |_| {
                let v = self.key_text(&r.rel, &k.cols, row);
                gds("foreign_key").s(&k.name).s(&r.rel.name).gds("foreign_key_target_doesnt_exist").gds("idx_key_value").s(v)
            };
            if self.write_else(c, &t, || t.key_exists(&self.db, c.tx.id, k.parent_index, &key), fail)? != Some(true) {
                return Err(fail(0));
            }
        }
        Ok(())
    }
    fn key_text(&self, r: &Relation, cols: &[usize], row: &Row) -> String {
        let s = self.sess();
        let v: Vec<String> = cols
            .iter()
            .filter_map(|i| {
                let f = r.fields.iter().find(|f| f.id == *i)?;
                let v = row.get(*i).unwrap_or(&Value::Null);
                let t = v.to_text(&s);
                Some(if f.desc.is_text() || f.desc.is_dt() { format!("\"{}\" = '{t}'", f.name) } else { format!("\"{}\" = {t}", f.name) })
            })
            .collect();
        format!("({})", v.join(", "))
    }
    /// Ações sobre as filhas quando a chave de `old` some ou muda.
    fn check_children(&self, c: &Ctx, r: &RelC, old: &Row, new: Option<&Row>) -> Res<()> {
        for k in &r.refs {
            let descs: Vec<Desc> = k.cols.iter().filter_map(|i| k.child.fields.iter().find(|f| f.id == *i)).map(|f| f.desc).collect();
            let Some(key) = self.key_of(old, &k.mine, &descs)? else { continue };
            if let Some(n) = new {
                if self.key_of(n, &k.mine, &descs)?.as_ref() == Some(&key) {
                    continue;
                }
            }
            let action = if new.is_some() { k.on_update } else { k.on_delete };
            let t = self.table(&k.child, &c.tx)?;
            if action != RefAction::NoAction {
                // Enxerga também o que foi confirmado depois do início da transação.
                let c = Ctx { tx: c.tx.clone(), snap: self.db.take_snap() };
                let mut rows = vec![];
                let range = crate::store::Range { lo: key.clone(), hi: crate::store::prefix_end(&key) };
                t.index_scan(&self.db, c.snap(), k.index, &range, None, false, usize::MAX, &mut rows)?;
                let child = self.rel_c(&k.child.name)?;
                for (n, row) in rows {
                    let rec = Rec { row, rel: k.child.id, recno: n };
                    if action == RefAction::Cascade && new.is_none() {
                        self.delete_row(&c, &child, &rec)?;
                        continue;
                    }
                    let mut v = rec.row.to_vec();
                    v.resize(v.len().max(k.child.next_field), Value::Null);
                    for (i, m) in k.cols.iter().zip(&k.mine) {
                        v[*i] = match (action, new) {
                            (RefAction::Cascade, Some(p)) => p[*m].clone(),
                            (RefAction::SetDefault, _) => self.default(&child, *i, &c)?,
                            _ => Value::Null,
                        };
                    }
                    self.update_row(&c, &child, &rec, v)?;
                }
            }
            let fail = |_| {
                let v = self.key_text(&r.rel, &k.mine, old);
                gds("foreign_key").s(&k.name).s(&k.child.name).gds("foreign_key_references_present").gds("idx_key_value").s(v)
            };
            if self.write_else(c, &t, || t.key_exists(&self.db, c.tx.id, k.index, &key), fail)? == Some(true) {
                return Err(fail(0));
            }
        }
        Ok(())
    }

    fn insert_row(&self, c: &Ctx, r: &RelC, vals: Vec<Value>) -> Res<Rec> {
        self.can_write(c, &r.rel)?;
        let mut new = Some(Rec { row: vals.into(), rel: r.rel.id, recno: 0 });
        self.fire(c, r, true, 'I', None, &mut new)?;
        let mut rec = new.take().unwrap_or_else(|| Rec::of(vec![]));
        if !r.rel.is_view() {
            self.validate(c, r, &rec.row, false)?;
            if r.rel.kind == RelKind::External {
                rec.recno = self.ext_insert(&r.rel, &rec.row)?;
            } else {
                let t = self.table(&r.rel, &c.tx)?;
                rec.recno = self.write(c, &t, || t.insert(&self.db, c.tx.id, rec.row.clone()))?.unwrap_or(0);
                c.tx.log(&t, rec.recno);
            }
            self.check_parents(c, r, &rec.row, None)?;
        }
        let mut new = Some(rec.clone());
        self.fire(c, r, false, 'I', None, &mut new)?;
        Ok(rec)
    }
    /// Devolve o registro gravado, ou `None` se ele já não existia.
    fn update_row(&self, c: &Ctx, r: &RelC, old: &Rec, vals: Vec<Value>) -> Res<Option<Rec>> {
        self.can_write(c, &r.rel)?;
        let mut new = Some(Rec { row: vals.into(), rel: r.rel.id, recno: old.recno });
        self.fire(c, r, true, 'U', Some(old), &mut new)?;
        let rec = new.take().unwrap_or_else(|| old.clone());
        if r.rel.kind == RelKind::External {
            return Err(gds("ext_file_modify"));
        }
        if !r.rel.is_view() {
            self.validate(c, r, &rec.row, true)?;
            let t = self.table(&r.rel, &c.tx)?;
            if self.write(c, &t, || t.write(&self.db, c.snap(), old.recno, Some(rec.row.clone())))?.is_none() {
                return Ok(None);
            }
            c.tx.log(&t, old.recno);
            self.check_parents(c, r, &rec.row, Some(&old.row))?;
            self.check_children(c, r, &old.row, Some(&rec.row))?;
        }
        let mut new = Some(rec.clone());
        self.fire(c, r, false, 'U', Some(old), &mut new)?;
        Ok(Some(rec))
    }
    fn delete_row(&self, c: &Ctx, r: &RelC, old: &Rec) -> Res<bool> {
        self.can_write(c, &r.rel)?;
        self.fire(c, r, true, 'D', Some(old), &mut None)?;
        if r.rel.kind == RelKind::External {
            return Err(gds("ext_file_delete"));
        }
        if !r.rel.is_view() {
            let t = self.table(&r.rel, &c.tx)?;
            if self.write(c, &t, || t.write(&self.db, c.snap(), old.recno, None))?.is_none() {
                return Ok(false);
            }
            c.tx.log(&t, old.recno);
            self.check_children(c, r, &old.row, None)?;
        }
        self.fire(c, r, false, 'D', Some(old), &mut None)?;
        Ok(true)
    }
    /// Reescreve todos os registros de uma tabela, para mudanças de estrutura.
    pub fn rewrite(&self, c: &Ctx, rel: &Relation, mut f: impl FnMut(Vec<Value>) -> Res<Vec<Value>>) -> Res<()> {
        if rel.kind == RelKind::External {
            return Ok(());
        }
        let t = self.table(rel, &c.tx)?;
        let c = Ctx { tx: c.tx.clone(), snap: self.db.take_snap() };
        let (mut from, end) = (Some(0), t.read().next_recno());
        while let Some(at) = from {
            let mut rows = vec![];
            from = t.scan(&self.db, c.snap(), at, end, 1024, &mut rows)?;
            for (n, r) in rows {
                let new: Row = f(r.to_vec())?.into();
                if self.write(&c, &t, || t.write(&self.db, c.snap(), n, Some(new.clone())))?.is_some() {
                    c.tx.log(&t, n);
                }
            }
        }
        Ok(())
    }
}

// ---------------------------------------------------------------- compilação

/// Destino de uma instrução de escrita.
#[derive(Debug)]
pub struct Target {
    /// Tabela de base, ou a visão, quando ela tem gatilhos para o evento.
    pub rel: Arc<Relation>,
    /// Registro lido (antigo) e registro gravado (novo).
    slot: Slot,
    new: Slot,
    /// Colunas da visão, para montar OLD quando há gatilhos.
    view: Option<Vec<Expr>>,
    /// Condições de WITH CHECK OPTION e a visão a que pertencem.
    check: Vec<(Expr, String, u32)>,
    /// Posição de cada coluna visível, por nome.
    cols: Vec<(String, usize, Desc)>,
}

#[derive(Debug)]
pub enum Src {
    /// Uma linha; `None` = DEFAULT.
    Values(Vec<Option<Expr>>),
    Query(SelectC),
}

#[derive(Debug)]
pub enum Action {
    Update(Vec<(usize, Option<Expr>)>),
    Delete,
    Insert { cols: Vec<usize>, vals: Vec<Option<Expr>> },
}

#[derive(Debug)]
pub enum Kind {
    Insert { cols: Vec<usize>, src: Src },
    Change { plan: Arc<Plan>, slots: Vec<Slot>, action: Action },
    CurrentOf { cursor: Result<Slot, String>, action: Action },
    /// Valores avaliados em `vals`; se nada casa com `plan`, insere.
    Upsert { vals: Slot, exprs: Vec<Option<Expr>>, cols: Vec<usize>, plan: Arc<Plan>, action: Action },
    Merge { plan: Arc<Plan>, slots: Vec<Slot>, source: Vec<Slot>, whens: Vec<(MergeKind, Option<Expr>, Action)> },
}

#[derive(Debug)]
pub struct Dml {
    pub kind: Kind,
    pub target: Target,
    pub returning: Vec<Expr>,
    pub cols: Vec<OutCol>,
    /// Garante no máximo uma linha de RETURNING.
    pub singleton: bool,
}

impl Dml {
    pub fn plan_text(&self) -> String {
        match &self.kind {
            Kind::Change { plan, .. } | Kind::Upsert { plan, .. } | Kind::Merge { plan, .. } => format!("\n{}", plan.text()),
            Kind::Insert { src: Src::Query(q), .. } => format!("\n{}", q.plan.text()),
            _ => String::new(),
        }
    }
}

impl Compiler<'_> {
    fn access(&self, p: char, rel: &Relation, cols: &[&str]) -> Res<()> {
        if !self.check {
            return Ok(());
        }
        if cols.is_empty() {
            return self.att.check_access(&self.cat, self.grantee.as_ref(), p, ObjKind::Table, &rel.name, &rel.owner, None);
        }
        cols.iter().try_for_each(|c| self.att.check_access(&self.cat, self.grantee.as_ref(), p, ObjKind::Table, &rel.name, &rel.owner, Some(c)))
    }

    /// Resolve o destino e o acrescenta ao escopo corrente. `evs` são os eventos previstos.
    fn target(&mut self, name: &str, alias: Option<&str>, evs: &[char]) -> Res<(Join, Target)> {
        let rel = self.relation(name).ok_or_else(|| self.unknown_table(name))?;
        if rel.kind == RelKind::System {
            return Err(gds("protect_sys_tab").s(if evs == ['D'] { "DELETE" } else if evs == ['I'] { "INSERT" } else { "UPDATE" }).s(name));
        }
        let alias = alias.unwrap_or(name);
        let new = self.slot();
        if !rel.is_view() {
            let slot = self.slot();
            let mut item = Self::table_item(&rel, slot, alias);
            self.computed(&rel, &mut item)?;
            self.push_item(item);
            let cols = rel.fields.iter().filter(|f| f.computed.is_none()).map(|f| (f.name.clone(), f.id, f.desc)).collect();
            let j = Join::Leaf(Leaf { slot, plan: None, rel: Some(rel.clone()), alias: alias.into(), lateral: BTreeSet::new() });
            return Ok((j, Target { rel, slot, new, view: None, check: vec![], cols }));
        }
        let rc = self.att.rel_c(name)?;
        let trig = evs.iter().any(|e| rc.has_triggers(*e));
        let chk = std::mem::replace(&mut self.check, false);
        let r = self.relation_leaf(rel.clone(), alias);
        self.check = chk;
        let j = r?;
        let Some(item) = self.scopes.last().and_then(|s| s.items.last()).cloned() else { return Err(gds("read_only_view").s(name)) };
        if trig {
            let slot = self.slot();
            let cols = rel.fields.iter().enumerate().map(|(i, f)| (f.name.clone(), i, f.desc)).collect();
            let view = Some(item.cols.iter().map(|c| c.expr.clone()).collect());
            // Quem grava é o gatilho, e a condição da visão vale para os valores dados.
            let mut check = vec![];
            if let Some(s) = item.slot {
                self.view_checks(&rel, s, &j, &mut check)?;
            }
            return Ok((j, Target { rel, slot, new, view, check, cols }));
        }
        let ro = || gds("read_only_view").s(name);
        let slot = item.slot.ok_or_else(ro)?;
        let mut check = vec![];
        let base = base_leaf(&j, slot).ok_or_else(ro)?;
        self.view_checks(&rel, slot, &j, &mut check)?;
        let mut cols = vec![];
        for (c, f) in item.cols.iter().zip(&rel.fields) {
            if let Expr::Field(s, id) = &c.expr {
                if *s == slot && base.fields.iter().any(|b| b.id == *id && b.computed.is_none()) {
                    cols.push((f.name.clone(), *id, c.desc));
                }
            }
        }
        Ok((j, Target { rel: base, slot, new, view: None, check, cols }))
    }
    /// Condições de todas as visões com CHECK OPTION até a tabela de base.
    fn view_checks(&self, rel: &Relation, _slot: Slot, j: &Join, out: &mut Vec<(Expr, String, u32)>) -> Res<()> {
        if rel.view.as_ref().is_some_and(|v| v.check) {
            fn go(j: &Join, n: &str, t: u32, out: &mut Vec<(Expr, String, u32)>) {
                if let Join::Inner(v, c) = j {
                    out.extend(c.iter().map(|c| (c.clone(), n.to_string(), t)));
                    v.iter().for_each(|j| go(j, n, t, out));
                }
            }
            go(j, &rel.name, rel.view.as_ref().map_or(0, |v| v.trig), out);
        }
        Ok(())
    }
    fn push_item(&mut self, i: ItemC) {
        if let Some(s) = self.scopes.last_mut() {
            s.items.push(i);
        }
    }

    fn col_of(&self, t: &Target, n: &str) -> Res<(usize, Desc)> {
        if let Some(c) = t.cols.iter().find(|c| c.0 == n) {
            return Ok((c.1, c.2));
        }
        // Coluna existente, mas calculada ou não atualizável.
        if t.rel.field(n).is_some() {
            return Err(dsql(-151).gds("read_only_field").s(format!("{}.{n}", t.rel.name)));
        }
        Err(self.unknown_column(n))
    }
    fn sets(&mut self, t: &Target, sets: &[(String, Option<Ex>)]) -> Res<Action> {
        let mut v = vec![];
        for (n, e) in sets {
            let (id, d) = self.col_of(t, n)?;
            if v.iter().any(|x: &(usize, _)| x.0 == id) {
                return Err(dsql(-206).gds("dsql_no_dup_name").s(n).s("UPDATE"));
            }
            v.push((id, e.as_ref().map(|e| self.to_col(t, id, e, &d)).transpose()?));
        }
        Ok(Action::Update(v))
    }
    /// Valor convertido para o tipo da coluna `id`.
    fn to_col(&mut self, t: &Target, id: usize, e: &Ex, d: &Desc) -> Res<Expr> {
        let x = self.to(e, d)?;
        if let (true, Expr::Param(i)) = (d.is_array(), &x) {
            if let Some(f) = t.rel.fields.iter().find(|f| f.id == id) {
                self.array_params.insert(*i, (t.rel.name.clone(), f.name.clone()));
            }
        }
        Ok(x)
    }
    fn insert_vals(&mut self, t: &Target, cols: Option<&Vec<String>>, vals: &[Option<Ex>]) -> Res<(Vec<usize>, Vec<Option<Expr>>)> {
        let cols = self.insert_cols(t, cols)?;
        if cols.len() != vals.len() {
            return Err(dsql(-804).gds("dsql_var_count_err"));
        }
        let mut v = vec![];
        for (e, (id, d)) in vals.iter().zip(&cols) {
            v.push(e.as_ref().map(|e| self.to_col(t, *id, e, d)).transpose()?);
        }
        Ok((cols.into_iter().map(|c| c.0).collect(), v))
    }
    fn insert_cols(&self, t: &Target, cols: Option<&Vec<String>>) -> Res<Vec<(usize, Desc)>> {
        match cols {
            Some(c) => {
                let mut v: Vec<(usize, Desc)> = vec![];
                for n in c {
                    let x = self.col_of(t, n)?;
                    if v.iter().any(|y| y.0 == x.0) {
                        return Err(dsql(-206).gds("dsql_no_dup_name").s(n).s("INSERT"));
                    }
                    v.push(x);
                }
                Ok(v)
            }
            None => Ok(t.cols.iter().map(|c| (c.1, c.2)).collect()),
        }
    }

    /// Item de escopo que lê o registro do destino em `slot`.
    fn target_item(&mut self, t: &Target, name: &str, alias: &str, slot: Slot, qualified: bool) -> Res<ItemC> {
        let Some(rel) = self.relation(name) else { return Err(self.unknown_table(name)) };
        let mut item = Self::table_item(&rel, slot, alias);
        if rel.is_view() && t.view.is_none() {
            // Visão atualizável: as colunas são as da tabela de base.
            for c in &mut item.cols {
                if let Some(x) = t.cols.iter().find(|x| x.0 == c.name) {
                    c.expr = Expr::Field(slot, x.1);
                }
            }
        } else if !rel.is_view() {
            self.computed(&rel, &mut item)?;
        }
        item.qualified = qualified;
        Ok(item)
    }

    /// Compila RETURNING; `cur` é o registro visto sem qualificador.
    #[allow(clippy::too_many_arguments)]
    fn returning(&mut self, t: &Target, name: &str, alias: &str, items: &[Item], cur: Slot, old: bool, new: bool, extra: Vec<ItemC>) -> Res<(Vec<Expr>, Vec<OutCol>)> {
        if items.is_empty() {
            return Ok((vec![], vec![]));
        }
        let mut v = vec![self.target_item(t, name, alias, cur, false)?];
        if old {
            v.push(self.target_item(t, name, "OLD", t.slot, true)?);
        }
        if new {
            v.push(self.target_item(t, name, "NEW", t.new, true)?);
        }
        v.extend(extra);
        let n = self.scopes.len();
        self.scopes.push(Scope::of(v));
        let r = self.out_items(items);
        self.scopes.truncate(n);
        r
    }

    pub fn dml(&mut self, s: &Stmt) -> Res<Dml> {
        self.scopes.push(Scope::default());
        let r = match s {
            Stmt::Insert(i) => self.insert(i),
            Stmt::Update(u) => self.update(u, false),
            Stmt::Delete(u) => self.update(u, true),
            Stmt::UpdateOrInsert(u) => self.upsert(u),
            Stmt::Merge(m) => self.merge_stmt(m),
            _ => Err(gds("wish_list")),
        };
        self.scopes.pop();
        r
    }

    fn insert(&mut self, i: &Insert) -> Res<Dml> {
        // O destino não é visível nos valores.
        self.scopes.push(Scope::default());
        let r = self.target(&i.table, None, &['I']);
        self.scopes.pop();
        let (_, t) = r?;
        self.access('I', &self.relation(&i.table).unwrap_or(t.rel.clone()), &[])?;
        let identity = |id: usize| t.rel.fields.iter().find(|f| f.id == id).and_then(|f| f.identity.as_ref());
        let any_identity = t.rel.fields.iter().any(|f| f.identity.is_some());
        if i.overriding_system.is_some() && !any_identity {
            return Err(gds("overriding_without_identity").s(&t.rel.name));
        }
        let (mut cols, mut src) = match &i.source {
            InsertSrc::Default => (vec![], Src::Values(vec![])),
            InsertSrc::Values(v) => {
                let (c, v) = self.insert_vals(&t, i.cols.as_ref(), v)?;
                (c, Src::Values(v))
            }
            InsertSrc::Query(q) => {
                let cols = self.insert_cols(&t, i.cols.as_ref())?;
                let mut q = self.query(q)?;
                if q.outs.len() != cols.len() {
                    return Err(dsql(-804).gds("dsql_var_count_err"));
                }
                q.outs = std::mem::take(&mut q.outs).into_iter().zip(&q.cols).zip(&cols).map(|((e, c), d)| self.conv((e, c.desc), &d.1)).collect();
                (cols.into_iter().map(|c| c.0).collect(), Src::Query(q))
            }
        };
        let is_id = |id: usize| identity(id).is_some();
        match i.overriding_system {
            Some(true) => {
                if !cols.iter().any(|c| identity(*c).is_some_and(|x| x.always)) {
                    return Err(gds("overriding_system_invalid").s(&t.rel.name));
                }
            }
            Some(false) => {
                // OVERRIDING USER VALUE: ignora o valor fornecido.
                let keep: Vec<bool> = cols.iter().map(|c| !is_id(*c)).collect();
                let mut k = keep.iter();
                if let Src::Values(v) = &mut src {
                    v.retain(|_| *k.next().unwrap_or(&true));
                } else if let Src::Query(q) = &mut src {
                    q.outs.retain(|_| *k.next().unwrap_or(&true));
                }
                cols.retain(|c| !is_id(*c));
            }
            None => {
                for (k, c) in cols.iter().enumerate() {
                    let given = !matches!(&src, Src::Values(v) if v[k].is_none());
                    if given && identity(*c).is_some_and(|x| x.always) {
                        return Err(gds("overriding_missing").s(&t.rel.name));
                    }
                }
            }
        }
        let singleton = matches!(src, Src::Values(_));
        let (returning, out) = self.returning(&t, &i.table, &i.table, &i.returning, t.new, false, true, vec![])?;
        Ok(Dml { kind: Kind::Insert { cols, src }, target: t, returning, cols: out, singleton })
    }

    fn update(&mut self, u: &Update, delete: bool) -> Res<Dml> {
        let ev = if delete { 'D' } else { 'U' };
        let (j, t) = self.target(&u.table, u.alias.as_deref(), &[ev])?;
        let named = self.relation(&u.table).unwrap_or(t.rel.clone());
        let cols: Vec<&str> = u.sets.iter().map(|s| s.0.as_str()).collect();
        self.access(ev, &named, &cols)?;
        if u.filter.is_some() {
            self.access('S', &named, &[])?;
        }
        let alias = u.alias.as_deref().unwrap_or(&u.table);
        let action = if delete { Action::Delete } else { self.sets(&t, &u.sets)? };
        if let Some(c) = &u.current_of {
            let cursor = match self.cursors.get(c) {
                Some((s, r)) => {
                    if *r != t.rel.name {
                        return Err(dsql(-510).gds("dsql_cursor_update_err"));
                    }
                    Ok(*s)
                }
                None if self.vars.is_empty() => Err(c.clone()),
                None => return Err(dsql(-504).gds("dsql_cursor_err").gds("dsql_cursor_not_found").s(c)),
            };
            let (returning, out) = self.returning(&t, &u.table, alias, &u.returning, if delete { t.slot } else { t.new }, !delete, !delete, vec![])?;
            return Ok(Dml { kind: Kind::CurrentOf { cursor, action }, target: t, returning, cols: out, singleton: true });
        }
        let mut conds = vec![];
        if let Some(w) = &u.filter {
            conjuncts(self.cond(w)?, &mut conds);
        }
        let mut plan = self.optimize(Join::Inner(vec![j], conds))?;
        if !u.order.is_empty() {
            let mut keys = vec![];
            for o in &u.order {
                let x = self.scalar(&o.ex)?;
                keys.push(sort_key(x, o)?);
            }
            if !self.index_order(&mut plan, &keys) {
                let mut s = BTreeSet::new();
                plan.slots(&mut s);
                plan = Plan::Sort { child: Arc::new(plan), keys, slots: s.into_iter().collect() };
            }
        }
        if u.skip_locked {
            plan = Plan::Lock { child: Arc::new(plan), slot: t.slot, rel: t.rel.clone(), skip_locked: true };
        }
        plan = self.limit(plan, u.skip.as_ref(), u.first.as_ref(), u.rows_to.as_ref())?;
        let mut s = BTreeSet::new();
        plan.slots(&mut s);
        let (returning, out) = self.returning(&t, &u.table, alias, &u.returning, if delete { t.slot } else { t.new }, !delete, !delete, vec![])?;
        Ok(Dml { kind: Kind::Change { plan: Arc::new(plan), slots: s.into_iter().collect(), action }, target: t, returning, cols: out, singleton: false })
    }

    fn upsert(&mut self, u: &UpdateOrInsert) -> Res<Dml> {
        self.scopes.push(Scope::default());
        let r = self.target(&u.table, None, &['I', 'U']);
        self.scopes.pop();
        let (j, t) = r?;
        let named = self.relation(&u.table).unwrap_or(t.rel.clone());
        self.access('I', &named, &[])?;
        self.access('U', &named, &[])?;
        self.access('S', &named, &[])?;
        let (cols, exprs) = self.insert_vals(&t, u.cols.as_ref(), &u.values)?;
        let keys: Vec<(usize, Desc)> = if u.matching.is_empty() {
            let pk = t.rel.primary().and_then(|i| self.cat.indexes.get(i)).ok_or_else(|| dsql(-804).gds("primary_key_required").s(&u.table))?;
            let mut v = vec![];
            for c in &pk.cols {
                let f = t.rel.field(c).ok_or_else(|| self.unknown_column(c))?;
                if !cols.contains(&f.id) {
                    return Err(dsql(-804).gds("upd_ins_doesnt_match_pk"));
                }
                v.push((f.id, f.desc));
            }
            v
        } else {
            let mut v = vec![];
            for c in &u.matching {
                let x = self.col_of(&t, c)?;
                if !cols.contains(&x.0) {
                    return Err(dsql(-804).gds("upd_ins_doesnt_match_matching"));
                }
                v.push(x);
            }
            v
        };
        let vals = self.slot();
        let mut conds = vec![];
        for (id, d) in keys {
            let k = cols.iter().position(|c| *c == id).unwrap_or(0);
            conds.push(Expr::Cmp(Cmp::Same, Box::new(Expr::Field(t.slot, id)), Box::new(Expr::Field(vals, k)), d.coll));
        }
        let plan = Arc::new(self.optimize(Join::Inner(vec![j], conds))?);
        let action = Action::Update(cols.iter().zip(&exprs).enumerate().map(|(k, (c, e))| (*c, e.as_ref().map(|_| Expr::Field(vals, k)))).collect());
        let (returning, out) = self.returning(&t, &u.table, &u.table, &u.returning, t.new, true, true, vec![])?;
        Ok(Dml { kind: Kind::Upsert { vals, exprs, cols, plan, action }, target: t, returning, cols: out, singleton: false })
    }

    fn merge_stmt(&mut self, m: &Merge) -> Res<Dml> {
        let src = self.from(&m.using)?;
        let source_items: Vec<ItemC> = self.scopes.last().map(|s| s.items.clone()).unwrap_or_default();
        let evs: Vec<char> = m
            .whens
            .iter()
            .map(|w| match w.action {
                MergeAction::Update(_) => 'U',
                MergeAction::Delete => 'D',
                MergeAction::Insert(..) => 'I',
            })
            .collect();
        let (tj, t) = self.target(&m.table, m.alias.as_deref(), &evs)?;
        let named = self.relation(&m.table).unwrap_or(t.rel.clone());
        for e in evs.iter().chain(&['S']) {
            self.access(*e, &named, &[])?;
        }
        let mut on = vec![];
        conjuncts(self.cond(&m.on)?, &mut on);
        let mut dest = BTreeSet::new();
        tj.slots(&mut dest);
        let has = |k: MergeKind| m.whens.iter().any(|w| w.kind == k);
        let join = if has(MergeKind::NotMatchedBySource) {
            Join::Full(Box::new(src), Box::new(tj), on)
        } else if has(MergeKind::NotMatched) {
            Join::Left(Box::new(src), Box::new(tj), on)
        } else {
            Join::Inner(vec![src, tj], on)
        };
        let plan = self.optimize(join)?;
        let mut whens = vec![];
        for w in &m.whens {
            let ins = matches!(w.kind, MergeKind::NotMatched);
            // Em NOT MATCHED só a origem é visível.
            let hidden = if ins { self.scopes.last_mut().and_then(|s| s.items.pop()) } else { None };
            let r = (|| -> Res<_> {
                let c = w.cond.as_ref().map(|c| self.cond(c)).transpose()?;
                let a = match &w.action {
                    MergeAction::Delete => Action::Delete,
                    MergeAction::Update(s) => self.sets(&t, s)?,
                    MergeAction::Insert(c, v) => {
                        let (cols, vals) = self.insert_vals(&t, c.as_ref(), v)?;
                        Action::Insert { cols, vals }
                    }
                };
                Ok((w.kind, c, a))
            })();
            if let (Some(h), Some(s)) = (hidden, self.scopes.last_mut()) {
                s.items.push(h);
            }
            whens.push(r?);
        }
        let mut s = BTreeSet::new();
        plan.slots(&mut s);
        // A otimização pode ter fundido tabelas derivadas: valem os registros que restaram.
        let source: Vec<Slot> = s.difference(&dest).copied().collect();
        let alias = m.alias.as_deref().unwrap_or(&m.table);
        let mut extra = source_items;
        extra.iter_mut().for_each(|i| i.qualified = i.cols.is_empty());
        let (returning, out) = self.returning(&t, &m.table, alias, &m.returning, t.new, true, true, extra)?;
        Ok(Dml {
            kind: Kind::Merge { plan: Arc::new(plan), slots: s.into_iter().collect(), source, whens },
            target: t,
            returning,
            cols: out,
            singleton: false,
        })
    }
}

/// Tabela de base de uma visão atualizável.
fn base_leaf(j: &Join, slot: Slot) -> Option<Arc<Relation>> {
    match j {
        Join::Leaf(l) if l.slot == slot => l.rel.clone(),
        Join::Inner(v, _) => v.iter().find_map(|j| base_leaf(j, slot)),
        _ => None,
    }
}

// ---------------------------------------------------------------- execução

/// Contagem de registros por tipo de operação.
#[derive(Clone, Copy, Default, Debug)]
pub struct Counts {
    pub sel: u64,
    pub ins: u64,
    pub upd: u64,
    pub del: u64,
}

pub type Sink<'s> = &'s mut dyn FnMut(Vec<Value>) -> Res<()>;

struct Run<'a, 's> {
    att: &'a Att,
    d: &'a Dml,
    rc: Arc<RelC>,
    n: Counts,
    sink: Sink<'s>,
}

/// Executa a instrução; cada linha de RETURNING vai para `sink`.
pub fn run(att: &Att, f: &mut Frame, d: &Dml, sink: Sink) -> Res<Counts> {
    let rc = att.rel_c(&d.target.rel.name)?;
    let mut r = Run { att, d, rc, n: Counts::default(), sink };
    r.go(f)?;
    f.row_count = (r.n.ins + r.n.upd + r.n.del) as i64;
    Ok(r.n)
}

impl Run<'_, '_> {
    fn go(&mut self, f: &mut Frame) -> Res<()> {
        let att = self.att;
        let t = &self.d.target;
        match &self.d.kind {
            Kind::Insert { cols, src } => match src {
                Src::Values(v) => self.act(f, None, Ins(cols, v)),
                Src::Query(q) => {
                    // Lê toda a origem antes de gravar: a instrução não vê o próprio efeito.
                    let (mut rows, mut blobs) = (Stash::<Saved>::new(&att.db.work_dir()), vec![]);
                    let mut c = Cur::new(&q.plan);
                    c.open(att, f)?;
                    while c.next(att, f)? {
                        let mut v = Vec::with_capacity(q.outs.len());
                        for e in &q.outs {
                            v.push(att.eval(e, f)?);
                        }
                        rows.push(&mut blobs, vec![Some(Rec::of(v))])?;
                    }
                    for i in 0..rows.len() {
                        let r = rows.get(&blobs, i)?;
                        let v = r.iter().flatten().flat_map(|r| r.row.iter().cloned().map(Some)).collect();
                        self.insert(f, cols, v)?;
                    }
                    Ok(())
                }
            },
            Kind::Change { plan, slots, action } => {
                let (rows, blobs) = self.collect(f, plan, slots)?;
                for i in 0..rows.len() {
                    let r = rows.get(&blobs, i)?;
                    self.load(f, slots, &r)?;
                    self.act(f, f.slots[t.slot].clone(), of(action))?;
                }
                Ok(())
            }
            Kind::CurrentOf { cursor, action } => {
                let rec = match cursor {
                    Ok(s) => f.slots[*s].clone(),
                    Err(n) => att.cursor_rec(n)?,
                };
                let rec = rec.ok_or_else(|| gds("no_cur_rec"))?;
                f.slots[t.slot] = self.fresh(f, rec)?;
                if f.slots[t.slot].is_none() {
                    return Err(gds("no_cur_rec"));
                }
                self.act(f, f.slots[t.slot].clone(), of(action))
            }
            Kind::Upsert { vals, exprs, cols, plan, action } => {
                let mut v = vec![];
                for e in exprs {
                    v.push(e.as_ref().map(|e| att.eval(e, f)).transpose()?);
                }
                f.slots[*vals] = Some(Rec::of(v.iter().map(|v| v.clone().unwrap_or_default()).collect()));
                let mut s = BTreeSet::new();
                plan.slots(&mut s);
                let s: Vec<Slot> = s.into_iter().collect();
                let (rows, blobs) = self.collect(f, plan, &s)?;
                if rows.len() > 1 && t.view.is_none() {
                    return Err(gds("sing_select_err"));
                }
                if rows.is_empty() {
                    f.slots[t.slot] = None;
                    return self.insert(f, cols, v);
                }
                for i in 0..rows.len() {
                    let r = rows.get(&blobs, i)?;
                    self.load(f, &s, &r)?;
                    self.act(f, f.slots[t.slot].clone(), of(action))?;
                }
                Ok(())
            }
            Kind::Merge { plan, slots, source, whens } => {
                let (rows, blobs) = self.collect(f, plan, slots)?;
                let mut seen = HashSet::new();
                for i in 0..rows.len() {
                    let r = rows.get(&blobs, i)?;
                    for (s, x) in slots.iter().zip(&r) {
                        f.slots[*s] = x.clone();
                    }
                    // Uma origem de linha fixa não ocupa nenhum registro.
                    let src = source.is_empty() || source.iter().any(|s| f.slots[*s].is_some());
                    let old = self.old(f)?;
                    let kind = match (src, old.is_some()) {
                        (true, true) => MergeKind::Matched,
                        (true, false) => MergeKind::NotMatched,
                        _ => MergeKind::NotMatchedBySource,
                    };
                    for (k, c, a) in whens {
                        if *k != kind || !c.as_ref().map_or(Ok(true), |c| att.test(c, f))? {
                            continue;
                        }
                        if let Some(o) = old.as_ref().filter(|_| t.view.is_none()) {
                            if !seen.insert(o.recno) {
                                return Err(gds("merge_dup_update"));
                            }
                        }
                        f.slots[t.slot] = old.clone();
                        self.act(f, old, of(a))?;
                        break;
                    }
                }
                Ok(())
            }
        }
    }
    fn collect(&self, f: &mut Frame, plan: &Arc<Plan>, slots: &[Slot]) -> Res<(Stash<Saved>, Vec<Arc<Blob>>)> {
        let (mut rows, mut blobs) = (Stash::new(&self.att.db.work_dir()), vec![]);
        let mut c = Cur::new(plan);
        c.open(self.att, f)?;
        while c.next(self.att, f)? {
            rows.push(&mut blobs, slots.iter().map(|s| f.slots[*s].clone()).collect())?;
        }
        Ok((rows, blobs))
    }
    /// Versão atual do registro, que um gatilho pode ter mudado durante a instrução.
    fn fresh(&self, f: &Frame, r: Rec) -> Res<Option<Rec>> {
        if self.d.target.rel.kind == RelKind::External {
            return Ok(Some(r));
        }
        let t = self.att.table(&self.d.target.rel, &f.ctx.tx)?;
        Ok(t.get(&self.att.db, f.ctx.snap(), r.recno)?.map(|row| Rec { row, ..r }))
    }
    /// Registro antigo do destino: o da tabela ou a linha montada da visão.
    fn old(&self, f: &mut Frame) -> Res<Option<Rec>> {
        let t = &self.d.target;
        let Some(v) = &t.view else {
            let Some(r) = f.slots[t.slot].clone() else { return Ok(None) };
            return self.fresh(f, r);
        };
        let mut row = vec![];
        for e in v {
            row.push(self.att.eval(e, f)?);
        }
        if row.iter().all(Value::is_null) && matches!(self.d.kind, Kind::Merge { .. }) {
            return Ok(None);
        }
        Ok(Some(Rec { row: row.into(), rel: t.rel.id, recno: 0 }))
    }
    fn load(&self, f: &mut Frame, slots: &[Slot], r: &Saved) -> Res<()> {
        for (s, x) in slots.iter().zip(r) {
            f.slots[*s] = x.clone();
        }
        f.slots[self.d.target.slot] = self.old(f)?;
        Ok(())
    }

    fn act(&mut self, f: &mut Frame, old: Option<Rec>, a: Act) -> Res<()> {
        let t = &self.d.target;
        let (att, rc) = (self.att, self.rc.clone());
        match a {
            Ins(cols, vals) => {
                let mut v = Vec::with_capacity(vals.len());
                for e in vals {
                    v.push(e.as_ref().map(|e| att.eval(e, f)).transpose()?);
                }
                self.insert(f, cols, v)
            }
            Upd(sets) => {
                let Some(old) = old else { return Ok(()) };
                let mut v = old.row.to_vec();
                v.resize(v.len().max(rc.rel.next_field), Value::Null);
                for fl in rc.rel.fields.iter().filter(|x| x.retyped) {
                    v[fl.id] = cast(&v[fl.id], &fl.desc, &att.sess())?;
                }
                for (id, e) in sets {
                    v[*id] = match e {
                        Some(e) => att.eval(e, f)?,
                        None => att.default(&rc, *id, &f.ctx)?,
                    };
                }
                let ctx = f.ctx.clone();
                let Some(rec) = att.update_row(&ctx, &rc, &old, v)? else { return Ok(()) };
                self.n.upd += 1;
                if t.view.is_none() {
                    self.check(f, &rec)?;
                }
                f.slots[t.new] = Some(rec);
                self.emit(f)
            }
            Del => {
                let Some(old) = old else { return Ok(()) };
                let ctx = f.ctx.clone();
                if !att.delete_row(&ctx, &rc, &old)? {
                    return Ok(());
                }
                self.n.del += 1;
                f.slots[t.new] = None;
                self.emit(f)
            }
        }
    }
    fn insert(&mut self, f: &mut Frame, cols: &[usize], vals: Vec<Option<Value>>) -> Res<()> {
        let rc = self.rc.clone();
        let n = rc.rel.next_field.max(rc.rel.fields.len());
        let mut v = vec![Value::Null; n];
        let mut given = vec![false; n];
        for (c, x) in cols.iter().zip(vals) {
            if let Some(x) = x {
                v[*c] = x;
                given[*c] = true;
            }
        }
        for fl in &rc.rel.fields {
            if !given[fl.id] {
                v[fl.id] = self.att.default(&rc, fl.id, &f.ctx)?;
            }
        }
        let ctx = f.ctx.clone();
        let rec = self.att.insert_row(&ctx, &rc, v)?;
        self.n.ins += 1;
        self.check(f, &rec)?;
        f.slots[self.d.target.new] = Some(rec);
        if !matches!(self.d.kind, Kind::Insert { .. }) {
            f.slots[self.d.target.slot] = None;
        }
        self.emit(f)
    }
    fn check(&self, f: &mut Frame, rec: &Rec) -> Res<()> {
        let t = &self.d.target;
        if t.check.is_empty() {
            return Ok(());
        }
        let (mut slot, mut rec) = (t.slot, rec.clone());
        if let Some(v) = &t.view {
            // As condições leem a tabela de base: põe nela os valores da visão.
            let mut row = vec![];
            for (e, x) in v.iter().zip(rec.row.iter()) {
                if let Expr::Field(s, id) = e {
                    slot = *s;
                    row.resize(row.len().max(id + 1), Value::Null);
                    row[*id] = x.clone();
                }
            }
            rec = Rec::of(row);
        }
        let insert = f.slots[t.slot].is_none() || t.view.is_some();
        let old = f.slots[slot].replace(rec);
        for (e, n, trig) in &t.check {
            if self.att.eval(e, f)?.as_bool() == Some(false) {
                return Err(gds("check_constraint").s("").s(n).gds("stack_trace").s(format!("At trigger 'CHECK_{}'", trig + insert as u32)));
            }
        }
        f.slots[slot] = old;
        Ok(())
    }
    fn emit(&mut self, f: &mut Frame) -> Res<()> {
        if self.d.returning.is_empty() {
            return Ok(());
        }
        let mut v = Vec::with_capacity(self.d.returning.len());
        for e in &self.d.returning {
            v.push(self.att.eval(e, f)?);
        }
        (self.sink)(v)
    }
}

enum Act<'a> {
    Ins(&'a [usize], &'a [Option<Expr>]),
    Upd(&'a [(usize, Option<Expr>)]),
    Del,
}
use Act::{Del, Ins, Upd};
fn of(a: &Action) -> Act<'_> {
    match a {
        Action::Update(v) => Upd(v),
        Action::Delete => Del,
        Action::Insert { cols, vals } => Ins(cols, vals),
    }
}

/// Modo de transação para trabalho interno (gatilhos de banco, metadados).
pub const INTERNAL: TxMode = TxMode { read_only: false, timeout: Some(10), read_committed: true, opts: 0 };
