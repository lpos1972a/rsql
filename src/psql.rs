//! PSQL: compilação para instruções lineares e máquina que as executa.
//!
//! Cada rotina vira uma lista de operações com saltos, de modo que SUSPEND apenas
//! interrompe o laço principal e a próxima leitura continua de onde parou.

use crate::ast::*;
use crate::catalog::*;
use crate::compile::*;
use crate::dml::{self, Dml};
use crate::error::*;
use crate::exec::*;
use crate::plan::*;
use crate::store::{Savepoint, Tx, TxMode};
use crate::value::*;
use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;
use std::sync::Arc;

/// Destino de atribuição.
#[derive(Clone, Debug)]
pub enum Dest {
    Var(usize, usize, Desc, Option<Arc<DomainCheck>>, String),
    /// `NEW.campo` em gatilhos.
    Field(Slot, usize, Desc),
}
impl Dest {
    fn desc(&self) -> &Desc {
        match self {
            Dest::Var(_, _, d, ..) | Dest::Field(_, _, d) => d,
        }
    }
}

#[derive(Debug)]
pub struct Dyn {
    sql: Expr,
    named: Option<Vec<String>>,
    params: Vec<(Expr, Desc)>,
    excess: Vec<String>,
    autonomous: bool,
    /// Banco, usuário, senha e papel, quando algum foi dado.
    target: Option<[Option<Expr>; 4]>,
}

/// Resultado de EXECUTE STATEMENT, desta conexão ou de outra.
enum DynCur {
    Here(Box<crate::stmt::Cursor>),
    There(Box<crate::external::RemoteCur>),
}
impl DynCur {
    fn descs(&self) -> Vec<Desc> {
        match self {
            DynCur::Here(c) => c.cols().iter().map(|c| c.desc).collect(),
            DynCur::There(c) => c.descs.clone(),
        }
    }
    fn next(&mut self, att: &Att) -> Res<Option<Vec<Value>>> {
        match self {
            DynCur::Here(c) => c.next(att),
            DynCur::There(c) => c.next(att),
        }
    }
    fn affected(&self) -> u64 {
        if let DynCur::Here(c) = self { c.affected() } else { 0 }
    }
    fn close(self, att: &Att) -> Res<()> {
        if let DynCur::There(mut c) = self { c.close(att, true) } else { Ok(()) }
    }
    fn singleton(&self, att: &Att) -> Error {
        if let DynCur::There(c) = self { c.singleton(att) } else { gds("sing_select_err") }
    }
}

#[derive(Debug)]
enum Op {
    Assign(Dest, Expr),
    /// Avalia e descarta.
    Eval(Expr),
    /// Destino, profundidade de guardas e de erros após o salto.
    Jump(usize, usize, usize),
    Unless(Expr, usize),
    Dml(Box<Dml>, Vec<Dest>),
    /// Consulta de uma linha.
    Into(SelectC, Vec<Dest>),
    Call(RoutineRef, Vec<Expr>, Vec<Dest>),
    /// Abre um cursor de laço.
    OpenFor(usize, Arc<SelectC>, Option<Slot>),
    /// O número de destinos é conferido antes da primeira linha.
    OpenDyn(usize, Dyn, usize),
    /// Lê a próxima linha ou salta para o fim.
    Next(usize, Vec<Dest>, usize),
    CloseFor(usize),
    Dynamic(Dyn, Vec<Dest>),
    Open(usize, Arc<SelectC>, Slot, bool, String),
    Fetch(usize, FetchDirC, Vec<Dest>, Slot, String),
    Close(usize, String),
    Suspend,
    Exit,
    Return(Expr),
    Raise,
    Exception(String, Option<Expr>, Vec<Expr>),
    Event(Expr),
    Guard(usize),
    Unguard,
    EndHandler(usize),
    BeginAuto,
    EndAuto,
    Stmt(Box<Stmt>),
}

#[derive(Debug)]
enum FetchDirC {
    Next,
    Prior,
    First,
    Last,
    Absolute(Expr),
    Relative(Expr),
}

/// Rotina compilada.
#[derive(Debug)]
pub struct Unit {
    pub kind: Option<ObjKind>,
    pub name: String,
    ops: Vec<Op>,
    pos: Vec<(u32, u32)>,
    line: u32,
    col: u32,
    nvars: usize,
    pub nslots: usize,
    pub ins: Vec<Param>,
    in_checks: Vec<Option<Arc<DomainCheck>>>,
    /// Variáveis de saída, em ordem.
    pub outs: Vec<usize>,
    pub out_params: Vec<Param>,
    ret: Option<(Param, Option<Arc<DomainCheck>>)>,
    handlers: Vec<Vec<(Vec<When>, usize)>>,
    ncursors: usize,
    locals: HashMap<String, Arc<Unit>>,
    pub suspends: bool,
}

// ---------------------------------------------------------------- compilação

struct Loop {
    label: Option<String>,
    top: usize,
    /// Saltos de LEAVE a corrigir.
    exits: Vec<usize>,
    guards: usize,
    errs: usize,
}
struct CurDef {
    id: usize,
    slot: Slot,
    scroll: bool,
    q: Arc<SelectC>,
}

struct Gen<'a, 'b> {
    c: &'b mut Compiler<'a>,
    ops: Vec<Op>,
    pos: Vec<(u32, u32)>,
    at: (u32, u32),
    vars: Vec<Option<Arc<DomainCheck>>>,
    loops: Vec<Loop>,
    guards: usize,
    errs: usize,
    handlers: Vec<Vec<(Vec<When>, usize)>>,
    ncursors: usize,
    cursors: HashMap<String, Arc<CurDef>>,
    locals: HashMap<String, Arc<Unit>>,
    suspends: bool,
    /// Gatilho BEFORE pode alterar NEW.
    new_slot: Option<Slot>,
    has_outs: bool,
    func: bool,
}

/// Parâmetro de catálogo a partir da declaração.
pub fn param_of(c: &Compiler, p: &ParamDef) -> Res<Param> {
    let (mut desc, domain, not_null) = c.type_desc(&p.ty)?;
    if desc.is_array() {
        return Err(gds("dsql_error").gds("wish_list").gds("random").s("Usage of domain or TYPE OF COLUMN of array type in PSQL"));
    }
    desc.nullable = !not_null;
    let like = match &p.ty.spec {
        TypeSpec::TypeOf(n) => Like::Domain(n.clone()),
        TypeSpec::ColumnOf(t, n) => Like::Column(t.clone(), n.clone()),
        _ => Like::None,
    };
    Ok(Param { name: p.name.clone(), desc, not_null, default: p.default.as_ref().map(|d| d.text.clone()), domain, like, comment: None })
}
pub fn sig_of(c: &Compiler, d: &RoutineDef) -> Res<Sig> {
    let ret = match &d.ret {
        Some(t) => Some(param_of(c, &ParamDef { name: String::new(), ty: t.clone(), default: None, bind: None })?),
        None => None,
    };
    Ok(Sig { ins: d.ins.iter().map(|p| param_of(c, p)).collect::<Res<_>>()?, outs: d.outs.iter().map(|p| param_of(c, p)).collect::<Res<_>>()?, ret })
}
fn check_of(c: &mut Compiler, p: &Param) -> Res<Option<Arc<DomainCheck>>> {
    let mut k = match &p.domain {
        Some(n) => c.domain_check(n)?,
        None if p.not_null => return Ok(Some(Arc::new(DomainCheck { name: String::new(), not_null: true, check: None }))),
        None => return Ok(None),
    };
    if p.not_null && !k.not_null {
        if let Some(k) = Arc::get_mut(&mut k) {
            k.not_null = true;
        }
    }
    Ok((k.not_null || k.check.is_some()).then_some(k))
}

/// O que há de específico em cada tipo de rotina.
pub struct Spec<'x> {
    pub kind: Option<ObjKind>,
    pub name: &'x str,
    pub sig: Sig,
    pub body: &'x Block,
    pub line: u32,
    pub col: u32,
    /// Tabela do gatilho e se é BEFORE.
    pub trigger: Option<(Arc<Relation>, bool)>,
    pub func: bool,
}

/// Compila uma rotina. `c.vars` contém os níveis externos, para sub-rotinas.
pub fn compile_unit(c: &mut Compiler, s: Spec) -> Res<Unit> {
    let mut map = HashMap::new();
    let mut g_vars = vec![];
    let mut in_checks = vec![];
    for p in &s.sig.ins {
        map.insert(p.name.clone(), (g_vars.len(), p.desc.null_if(true)));
        let k = check_of(c, p)?;
        in_checks.push(k.clone());
        g_vars.push(k);
    }
    let mut outs = vec![];
    for p in &s.sig.outs {
        outs.push(g_vars.len());
        map.insert(p.name.clone(), (g_vars.len(), p.desc.null_if(true)));
        g_vars.push(check_of(c, p)?);
    }
    c.vars.insert(0, map);
    let mut new_slot = None;
    let mut items = vec![];
    if let Some((rel, before)) = &s.trigger {
        let (o, n) = (c.slot(), c.slot());
        for (slot, name) in [(o, "OLD"), (n, "NEW")] {
            let mut i = Compiler::table_item(rel, slot, name);
            c.computed(rel, &mut i)?;
            i.qualified = true;
            i.cols.iter_mut().for_each(|c| c.desc.nullable = true);
            items.push(i);
        }
        if *before {
            new_slot = Some(n);
        }
    }
    let saved = std::mem::replace(&mut c.scopes, vec![Scope::of(items)]);
    let cursors = std::mem::take(&mut c.cursors);
    let locals = c.locals.clone();
    let mut g = Gen {
        c, ops: vec![], pos: vec![], at: (0, 0), vars: g_vars, loops: vec![], guards: 0, errs: 0, handlers: vec![], ncursors: 0, cursors: HashMap::new(),
        locals: HashMap::new(), suspends: false, new_slot, has_outs: !s.sig.outs.is_empty(), func: s.func,
    };
    // As saídas começam com o padrão do domínio, como as variáveis.
    let r = s.sig.outs.iter().zip(&outs).try_for_each(|(p, i)| g.default(*i, p)).and_then(|_| g.block(s.body));
    g.op(Op::Exit);
    let Gen { ops, pos, vars, handlers, ncursors, locals: units, suspends, .. } = g;
    c.scopes = saved;
    c.cursors = cursors;
    c.locals = locals;
    c.vars.remove(0);
    r?;
    let ret = match s.sig.ret {
        Some(p) => {
            let k = check_of(c, &p)?;
            Some((p, k))
        }
        None => None,
    };
    Ok(Unit {
        kind: s.kind, name: s.name.into(), ops, pos, line: s.line, col: s.col, nvars: vars.len(), nslots: c.nslots, ins: s.sig.ins, in_checks, outs, out_params: s.sig.outs, ret,
        handlers, ncursors, locals: units, suspends,
    })
}

impl Gen<'_, '_> {
    fn op(&mut self, o: Op) -> usize {
        self.ops.push(o);
        self.pos.push(self.at);
        self.ops.len() - 1
    }
    fn patch(&mut self, i: usize) {
        let n = self.ops.len();
        match &mut self.ops[i] {
            Op::Jump(t, ..) | Op::Unless(_, t) | Op::Next(_, _, t) => *t = n,
            _ => {}
        }
    }
    fn jump(&mut self, to: usize) -> usize {
        let (g, e) = (self.guards, self.errs);
        self.op(Op::Jump(to, g, e))
    }

    fn dest(&mut self, e: &Ex) -> Res<Dest> {
        let name = match e {
            Ex::Name(n) => n.clone(),
            Ex::Var(n) => vec![n.clone()],
            _ => return Err(dsql(-104).gds("dsql_command_err")),
        };
        if name.len() == 2 && name[0] == "NEW" {
            let Some(s) = self.new_slot else { return Err(dsql(-151).gds("read_only_field").s(name.join("."))) };
            let (x, d) = self.c.scalar(&Ex::Name(name.clone()))?;
            return match x {
                Expr::Field(sl, i) if sl == s => Ok(Dest::Field(sl, i, d)),
                _ => Err(dsql(-151).gds("read_only_field").s(name.join("."))),
            };
        }
        if name.len() == 1 {
            for (k, m) in self.c.vars.iter().enumerate() {
                if let Some((i, d)) = m.get(&name[0]) {
                    let check = if k == 0 { self.vars[*i].clone() } else { None };
                    return Ok(Dest::Var(k, *i, *d, check, name[0].clone()));
                }
            }
        }
        if name.len() == 2 && name[0] == "OLD" {
            return Err(dsql(-151).gds("read_only_field").s(name.join(".")));
        }
        Err(self.c.unknown_column(&name.join(".")))
    }
    fn dests(&mut self, v: &[Ex]) -> Res<Vec<Dest>> {
        v.iter().map(|e| self.dest(e)).collect()
    }
    /// Converte as saídas de uma consulta para os destinos.
    fn fit(&mut self, outs: &mut [Expr], cols: &mut [OutCol], into: &[Dest]) -> Res<()> {
        if outs.len() != into.len() {
            return Err(dsql(-313).gds("dsql_count_mismatch"));
        }
        for ((e, c), d) in outs.iter_mut().zip(cols).zip(into) {
            let x = std::mem::replace(e, Expr::Const(Value::Null));
            *e = self.c.conv((x, c.desc), d.desc());
            c.desc = *d.desc();
        }
        Ok(())
    }

    fn declare(&mut self, name: &str, p: &Param) -> Res<usize> {
        let k = check_of(self.c, p)?;
        self.vars.push(k);
        let i = self.vars.len() - 1;
        if self.c.vars[0].insert(name.into(), (i, p.desc.null_if(true))).is_some() {
            return Err(dsql(-901).gds("dsql_duplicate_spec").s(name));
        }
        Ok(i)
    }

    /// Valor inicial de uma variável, que pode vir do domínio.
    fn default(&mut self, i: usize, p: &Param) -> Res<()> {
        let text = p.default.clone().or_else(|| p.domain.as_ref().and_then(|n| self.c.cat.domains.get(n)).and_then(|d| d.default.clone()));
        if let Some(t) = text {
            let e = crate::parser::parse_expr(&t)?;
            let e = self.c.to(&e, &p.desc)?;
            let k = self.vars[i].clone();
            self.op(Op::Assign(Dest::Var(0, i, p.desc, k, p.name.clone()), e));
        }
        Ok(())
    }

    fn block(&mut self, b: &Block) -> Res<()> {
        // Sub-rotinas podem ser citadas antes do corpo; só a assinatura importa aqui.
        let mut subs = vec![];
        for d in &b.decls {
            if let Decl::Proc(r) | Decl::Func(r) = d {
                let sig = sig_of(self.c, r)?;
                self.c.locals.insert(r.name.clone(), (matches!(d, Decl::Func(_)), sig));
                if r.body.is_some() {
                    subs.push((r, matches!(d, Decl::Func(_))));
                }
            }
        }
        for d in &b.decls {
            match d {
                Decl::Var(p) => {
                    let q = param_of(self.c, p)?;
                    let i = self.declare(&p.name, &q)?;
                    self.default(i, &q)?;
                }
                Decl::Cursor { name, scroll, query } => {
                    let q = self.c.query(query)?;
                    let slot = self.cursor_slot(name, &q);
                    let id = self.ncursors;
                    self.ncursors += 1;
                    self.cursors.insert(name.clone(), Arc::new(CurDef { id, slot, scroll: *scroll, q: Arc::new(q) }));
                }
                _ => {}
            }
        }
        for (r, func) in subs {
            let sig = self.c.locals[&r.name].1.clone();
            let Some(body) = &r.body else { continue };
            let n = std::mem::replace(&mut self.c.nslots, 0);
            let u = compile_unit(self.c, Spec { kind: Some(if func { ObjKind::Function } else { ObjKind::Procedure }), name: &r.name, sig, body, line: self.c.base.0, col: self.c.base.1, trigger: None, func });
            self.c.nslots = n;
            self.locals.insert(r.name.clone(), Arc::new(u?));
        }
        if b.whens.is_empty() {
            return b.stmts.iter().try_for_each(|s| self.stmt(s));
        }
        let h = self.handlers.len();
        self.handlers.push(vec![]);
        self.op(Op::Guard(h));
        self.guards += 1;
        b.stmts.iter().try_for_each(|s| self.stmt(s))?;
        self.guards -= 1;
        self.op(Op::Unguard);
        let mut ends = vec![self.jump(0)];
        self.errs += 1;
        for w in b.whens.iter().flat_map(|w| &w.0) {
            if let When::Exception(n) = w {
                if !self.c.cat.exceptions.contains_key(n) {
                    return Err(gds("invalid_blr").n(0).gds("xcpnotdef").s(n));
                }
            }
        }
        for (w, s) in &b.whens {
            let at = self.ops.len();
            self.handlers[h].push((w.clone(), at));
            self.node(s)?;
            let g = self.guards;
            self.op(Op::EndHandler(self.errs - 1));
            ends.push(self.op(Op::Jump(0, g, self.errs - 1)));
        }
        self.errs -= 1;
        ends.into_iter().for_each(|e| self.patch(e));
        Ok(())
    }

    /// Reserva o fluxo em que um cursor nomeado expõe suas colunas.
    fn cursor_slot(&mut self, name: &str, q: &SelectC) -> Slot {
        let slot = self.c.slot();
        let cols = q.cols.iter().enumerate().map(|(i, c)| Col { name: c.alias.clone(), expr: Expr::Field(slot, i), desc: c.desc.null_if(true), base: String::new(), hidden: false, origin: None }).collect();
        if let Some(s) = self.c.scopes.last_mut() {
            s.items.retain(|i| i.alias != name);
            s.items.push(ItemC { alias: name.into(), rel: name.into(), owner: String::new(), cols, slot: None, qualified: true });
        }
        if let Some((s, r)) = &q.target {
            self.c.cursors.insert(name.into(), (*s, r.name.clone()));
        }
        slot
    }

    fn stmt(&mut self, s: &PStmt) -> Res<()> {
        self.at = (s.line, s.col);
        self.node(&s.node)
    }

    fn enter_loop(&mut self, label: &Option<String>, top: usize) {
        self.loops.push(Loop { label: label.clone(), top, exits: vec![], guards: self.guards, errs: self.errs });
    }
    fn end_loop(&mut self) {
        if let Some(l) = self.loops.pop() {
            l.exits.into_iter().for_each(|e| self.patch(e));
        }
    }
    fn find_loop(&self, l: &Option<String>) -> Res<usize> {
        match l {
            Some(n) => self.loops.iter().rposition(|x| x.label.as_ref() == Some(n)).ok_or_else(|| dsql(-104).gds("dsql_invalid_label").s(n).s("")),
            None => self.loops.len().checked_sub(1).ok_or_else(|| dsql(-104).gds("dsql_command_err")),
        }
    }

    fn dynamic(&mut self, x: &ExecStmt) -> Res<Dyn> {
        let mut target = None;
        let to = [&x.external, &x.user, &x.password, &x.role];
        if to.iter().any(|e| e.is_some()) {
            let t = Desc::text(4096, crate::charset::UTF8);
            let mut v = [const { None }; 4];
            for (v, e) in v.iter_mut().zip(to) {
                *v = e.as_ref().map(|e| self.c.to(e, &t)).transpose()?;
            }
            target = Some(v);
        }
        let Some(sql) = &x.sql else { return Err(dsql(-104)) };
        let sql = self.c.to(sql, &Desc::new(Ty::Blob(1)).with_cs(crate::charset::UTF8))?;
        let (mut params, mut named) = (vec![], None);
        if !x.named.is_empty() {
            named = Some(x.named.iter().map(|n| n.0.clone()).collect());
            for (_, e) in &x.named {
                params.push(self.c.scalar(e)?);
            }
        }
        for e in &x.params {
            params.push(self.c.scalar(e)?);
        }
        Ok(Dyn { sql, named, params, excess: x.excess.clone(), autonomous: x.autonomous, target })
    }

    fn for_loop(&mut self, label: &Option<String>, id: usize, into: Vec<Dest>, body: &PStmt) -> Res<()> {
        let top = self.ops.len();
        self.enter_loop(label, top);
        let next = self.op(Op::Next(id, into, 0));
        self.stmt(body)?;
        self.jump(top);
        self.patch(next);
        self.end_loop();
        self.op(Op::CloseFor(id));
        Ok(())
    }

    fn node(&mut self, n: &PNode) -> Res<()> {
        match n {
            PNode::Empty => {}
            PNode::Block(b) => self.block(b)?,
            PNode::Assign(Ex::Null, e) => {
                let x = self.c.scalar(e)?;
                self.op(Op::Eval(x.0));
            }
            PNode::Assign(t, e) => {
                let d = self.dest(t)?;
                let x = self.c.to(e, d.desc())?;
                self.op(Op::Assign(d, x));
            }
            PNode::If(c, a, b) => {
                let c = self.c.cond(c)?;
                let j = self.op(Op::Unless(c, 0));
                self.stmt(a)?;
                match b {
                    Some(b) => {
                        let e = self.jump(0);
                        self.patch(j);
                        self.stmt(b)?;
                        self.patch(e);
                    }
                    None => self.patch(j),
                }
            }
            PNode::While(l, c, b) => {
                let c = self.c.cond(c)?;
                let top = self.ops.len();
                self.enter_loop(l, top);
                let j = self.op(Op::Unless(c, 0));
                self.stmt(b)?;
                self.jump(top);
                self.patch(j);
                self.end_loop();
            }
            PNode::ForSelect { label, query, into, cursor, body } => {
                let mut q = self.c.query(query)?;
                let into = self.dests(into)?;
                if !into.is_empty() {
                    self.fit(&mut q.outs, &mut q.cols, &into)?;
                } else if cursor.is_none() {
                    return Err(dsql(-313).gds("dsql_count_mismatch"));
                }
                let slot = cursor.as_ref().map(|c| self.cursor_slot(c, &q));
                let id = self.ncursors;
                self.ncursors += 1;
                self.op(Op::OpenFor(id, Arc::new(q), slot));
                self.for_loop(label, id, into, body)?;
            }
            PNode::ForExec { label, exec, body } => {
                let d = self.dynamic(exec)?;
                let into = self.dests(&exec.into)?;
                let id = self.ncursors;
                self.ncursors += 1;
                self.op(Op::OpenDyn(id, d, into.len()));
                self.for_loop(label, id, into, body)?;
            }
            PNode::Leave(l) => {
                let i = self.find_loop(l)?;
                let (g, e) = (self.loops[i].guards, self.loops[i].errs);
                let j = self.op(Op::Jump(0, g, e));
                self.loops[i].exits.push(j);
            }
            PNode::Continue(l) => {
                let i = self.find_loop(l)?;
                let (t, g, e) = (self.loops[i].top, self.loops[i].guards, self.loops[i].errs);
                self.op(Op::Jump(t, g, e));
            }
            PNode::Exit => {
                self.op(Op::Exit);
            }
            PNode::Suspend => {
                if !self.has_outs {
                    return Err(dsql(-104).gds("suspend_without_returns"));
                }
                self.suspends = true;
                self.op(Op::Suspend);
            }
            PNode::Return(e) => {
                if !self.func {
                    return Err(dsql(-104).gds("dsql_command_err"));
                }
                // Convertido para o tipo de retorno na saída.
                let (x, d) = self.c.scalar(e)?;
                let x = if d.ty == Ty::Float { Expr::Cast(Box::new(x), d) } else { x };
                self.op(Op::Return(x));
            }
            PNode::SelectInto(q, into) => {
                let mut q = self.c.query(q)?;
                let into = self.dests(into)?;
                self.fit(&mut q.outs, &mut q.cols, &into)?;
                self.op(Op::Into(q, into));
            }
            PNode::Sql(s) => self.sql(s)?,
            PNode::ExecStmt(x) => {
                let d = self.dynamic(x)?;
                let into = self.dests(&x.into)?;
                self.op(Op::Dynamic(d, into));
            }
            PNode::Open(n) => {
                let c = self.cursor(n)?;
                self.op(Op::Open(c.id, c.q.clone(), c.slot, c.scroll, n.clone()));
            }
            PNode::Fetch(n, dir, into) => {
                let c = self.cursor(n)?;
                let into = self.dests(into)?;
                if !into.is_empty() && into.len() != c.q.outs.len() {
                    return Err(dsql(-313).gds("dsql_count_mismatch"));
                }
                let h = Desc::new(Ty::Long);
                let dir = match dir {
                    FetchDir::Next => FetchDirC::Next,
                    FetchDir::Prior => FetchDirC::Prior,
                    FetchDir::First => FetchDirC::First,
                    FetchDir::Last => FetchDirC::Last,
                    FetchDir::Absolute(e) => FetchDirC::Absolute(self.c.to(e, &h)?),
                    FetchDir::Relative(e) => FetchDirC::Relative(self.c.to(e, &h)?),
                };
                if !c.scroll && !matches!(dir, FetchDirC::Next) {
                    return Err(dsql(-104).gds("invalid_fetch_option").s("PRIOR"));
                }
                self.op(Op::Fetch(c.id, dir, into, c.slot, n.clone()));
            }
            PNode::Close(n) => {
                let c = self.cursor(n)?;
                self.op(Op::Close(c.id, n.clone()));
            }
            PNode::Raise => {
                self.op(Op::Raise);
            }
            PNode::Exception(n, msg, using) => {
                if !self.c.cat.exceptions.contains_key(n) {
                    return Err(dsql(-901).gds("xcpnotdef").s(n));
                }
                let text = Desc::text(1023, crate::charset::UTF8);
                let m = msg.as_ref().map(|m| self.c.to(m, &text)).transpose()?;
                let u = using.iter().map(|m| self.c.to(m, &text)).collect::<Res<Vec<_>>>()?;
                self.op(Op::Exception(n.clone(), m, u));
            }
            PNode::PostEvent(e, _) => {
                let e = self.c.to(e, &Desc::text(127, crate::charset::UTF8))?;
                self.op(Op::Event(e));
            }
            PNode::Autonomous(s) => {
                self.op(Op::BeginAuto);
                self.guards += 1;
                self.stmt(s)?;
                self.guards -= 1;
                self.op(Op::EndAuto);
            }
        }
        Ok(())
    }
    fn cursor(&self, n: &str) -> Res<Arc<CurDef>> {
        self.cursors.get(n).cloned().ok_or_else(|| dsql(-504).gds("dsql_cursor_err").gds("dsql_cursor_not_found").s(n))
    }

    fn sql(&mut self, s: &Stmt) -> Res<()> {
        match s {
            Stmt::Insert(Insert { into, .. }) | Stmt::Update(Update { into, .. }) | Stmt::Delete(Update { into, .. }) | Stmt::UpdateOrInsert(UpdateOrInsert { into, .. }) | Stmt::Merge(Merge { into, .. }) => {
                let mut d = self.c.dml(s)?;
                let into = self.dests(into)?;
                if d.returning.is_empty() && into.is_empty() {
                    self.op(Op::Dml(Box::new(d), into));
                    return Ok(());
                }
                self.fit(&mut d.returning, &mut d.cols, &into)?;
                self.op(Op::Dml(Box::new(d), into));
            }
            Stmt::ExecProc { pkg, name, args, into } => {
                let (r, ins, _) = self.c.routine(pkg.as_deref(), name, false)?;
                let args = self.c.args(&ins, args, name, false)?;
                let into = self.dests(into)?;
                let outs = match &r {
                    RoutineRef::Local(n) => self.c.locals[n].1.outs.len(),
                    RoutineRef::Stored(k) => self.c.cat.procedures.get(k).map_or(0, |p| p.outs.len()),
                };
                if outs != into.len() {
                    return Err(gds("dsql_error").gds("prc_out_param_mismatch").s(name));
                }
                self.op(Op::Call(r, args, into));
            }
            s => {
                self.op(Op::Stmt(Box::new(s.clone())));
            }
        }
        Ok(())
    }
}

impl Att {
    /// Rotina armazenada ou gatilho, compilado e em cache.
    pub fn unit(&self, kind: ObjKind, name: &str) -> Res<Arc<Unit>> {
        let key = (kind, name.to_string());
        if let Some(u) = self.units.borrow().1.get(&key) {
            return Ok(u.clone());
        }
        let u = Arc::new(self.compile_stored(kind, name)?);
        self.units.borrow_mut().1.insert(key, u.clone());
        Ok(u)
    }
    pub fn compile_stored(&self, kind: ObjKind, name: &str) -> Res<Unit> {
        let cat = self.catalog();
        if kind == ObjKind::Trigger {
            let t = cat.triggers.get(name).ok_or_else(|| gds("dyn_trig_not_found").s(name))?;
            let body = crate::parser_ddl::parse_trigger_body(&t.text)?;
            let rel = match &t.table {
                Some(n) => {
                    let r = cat.relations.get(n).ok_or_else(|| gds("relnotdef").s(n))?;
                    Some((r.clone(), matches!(t.events, TrigEvents::Dml(true, _))))
                }
                None => None,
            };
            let mut c = Compiler::new(self, cat.clone(), &t.text).stored();
            c.grantee = Some((kind, name.into()));
            c.base = (t.line, t.col.max(1));
            let sig = Sig { ins: vec![], outs: vec![], ret: None };
            return compile_unit(&mut c, Spec { kind: Some(kind), name, sig, body: &body, line: t.line, col: t.col, trigger: rel, func: false });
        }
        let func = kind == ObjKind::Function;
        let r = if func { cat.functions.get(name) } else { cat.procedures.get(name) };
        let r = r.ok_or_else(|| gds(if func { "funnotdef" } else { "prcnotdef" }).s(name))?;
        let def = crate::parser_ddl::parse_routine(&r.text, func)?;
        let Some(body) = &def.body else {
            return Err(gds(if func { "func_pack_not_implemented" } else { "proc_pack_not_implemented" }).s(&r.name).s(r.package.as_deref().unwrap_or("")));
        };
        let mut c = Compiler::new(self, cat.clone(), &r.text).stored();
        c.base = (r.line, r.col.max(1));
        c.grantee = Some(match &r.package {
            Some(p) => (ObjKind::Package, p.clone()),
            None => (kind, name.into()),
        });
        let sig = Sig { ins: r.ins.clone(), outs: r.outs.clone(), ret: r.ret.clone() };
        compile_unit(&mut c, Spec { kind: Some(kind), name: &r.name, sig, body, line: r.line, col: r.col, trigger: None, func })
    }
}

// ---------------------------------------------------------------- execução

enum Guard {
    Handler(usize),
    /// Transação autônoma: contexto a restaurar.
    Auto(Ctx),
}

enum CurRt {
    Closed,
    For { cur: Cur, q: Arc<SelectC>, slot: Option<Slot> },
    Dyn(DynCur),
    /// Cursor explícito: linhas lidas até aqui e posição (1 = primeira).
    Explicit { cur: Cur, q: Arc<SelectC>, scroll: bool, rows: Vec<(Vec<Value>, Option<Rec>)>, pos: usize, done: bool },
}

/// Execução em andamento de uma rotina.
pub struct Run {
    unit: Arc<Unit>,
    pub f: Frame,
    pc: usize,
    guards: Vec<Guard>,
    errs: Vec<Error>,
    cursors: Vec<CurRt>,
    ret: Option<Value>,
    finished: bool,
    /// Registros gravados diretamente por esta rotina.
    pub counts: dml::Counts,
}

pub enum Signal {
    Suspend,
    End,
}

const MAX_DEPTH: u32 = 1000;

struct Depth<'a>(&'a Att);
impl Drop for Depth<'_> {
    fn drop(&mut self) {
        self.0.depth.set(self.0.depth.get() - 1);
    }
}

impl Run {
    pub fn new(att: &Att, unit: Arc<Unit>, ctx: Ctx, args: Vec<Value>, outer: Option<&Frame>, level: usize) -> Res<Run> {
        let mut f = Frame::new(ctx, unit.nslots, Rc::new([]));
        let mut vars = vec![Value::Null; unit.nvars];
        for (i, v) in args.into_iter().enumerate() {
            if let Some(k) = &unit.in_checks[i] {
                att.domain_ok(k, &v, &mut f, || unit.ins[i].name.clone())?;
            }
            vars[i] = v;
        }
        f.vars.push(Rc::new(RefCell::new(vars)));
        f.units.push(unit.clone());
        if let Some(o) = outer {
            f.vars.extend(o.vars[level..].iter().cloned());
            f.units.extend(o.units[level..].iter().cloned());
        }
        let cursors = (0..unit.ncursors).map(|_| CurRt::Closed).collect();
        Ok(Run { unit, f, pc: 0, guards: vec![], errs: vec![], cursors, ret: None, finished: false, counts: Default::default() })
    }

    pub fn outputs(&self) -> Vec<Value> {
        let v = self.f.vars[0].borrow();
        self.unit.outs.iter().map(|i| v[*i].clone()).collect()
    }

    /// Executa até SUSPEND ou o fim.
    pub fn resume(&mut self, att: &Att) -> Res<Signal> {
        if self.finished {
            return Ok(Signal::End);
        }
        if att.depth.get() >= MAX_DEPTH {
            return Err(gds("req_max_clones_exceeded"));
        }
        att.depth.set(att.depth.get() + 1);
        let _d = Depth(att);
        // Uma rotina retomada pode estar em sua própria transação autônoma.
        att.cur_tx.set(self.f.ctx.tx.id);
        let unit = self.unit.clone();
        let mut n = 0u32;
        loop {
            n = n.wrapping_add(1);
            if n % 1024 == 0 {
                att.check_cancel()?;
            }
            let pc = self.pc;
            self.pc += 1;
            match self.step(att, &unit.ops[pc]) {
                Ok(None) => {}
                Ok(Some(s)) => {
                    if let Signal::End = s {
                        self.finished = true;
                        self.unwind(att, 0)?;
                    }
                    return Ok(s);
                }
                Err(e) => {
                    let (l, c) = unit.pos[pc];
                    let what = match unit.kind {
                        Some(ObjKind::Trigger) => format!("At trigger '{}'", unit.name),
                        Some(ObjKind::Function) => format!("At function '{}'", unit.name),
                        Some(_) => format!("At procedure '{}'", unit.name),
                        None => "At block".into(),
                    };
                    let e = if l > 0 {
                        let c = if l == 1 { c + unit.col.max(1) - 1 } else { c };
                        e.trace(format!("{what} line: {}, col: {c}", l + unit.line - 1))
                    } else {
                        e
                    };
                    self.catch(att, e)?;
                }
            }
        }
    }

    /// Procura um tratador para o erro; se não há, propaga.
    fn catch(&mut self, att: &Att, e: Error) -> Res<()> {
        // Cancelamento e conflito que reinicia a instrução não são tratáveis.
        let fatal = e.is("cancelled");
        while let Some(g) = self.guards.pop() {
            match g {
                Guard::Auto(old) => {
                    let _ = att.end_external(self.f.ctx.tx.id, false);
                    self.f.ctx.tx.rollback();
                    self.f.ctx = old;
                    att.enter(&self.f.ctx.tx);
                }
                Guard::Handler(h) if !fatal => {
                    let unit = self.unit.clone();
                    if let Some((_, pc)) = unit.handlers[h].iter().find(|(w, _)| w.iter().any(|w| matches_when(w, &e))) {
                        self.errs.push(e.clone());
                        self.f.err = Some(e);
                        self.pc = *pc;
                        return Ok(());
                    }
                }
                _ => {}
            }
        }
        self.finished = true;
        Err(e)
    }
    /// Sai de guardas até restarem `n`, confirmando transações autônomas.
    fn unwind(&mut self, att: &Att, n: usize) -> Res<()> {
        while self.guards.len() > n {
            if let Some(Guard::Auto(old)) = self.guards.pop() {
                let r = att.end_external(self.f.ctx.tx.id, true).and_then(|_| self.f.ctx.tx.commit());
                att.after_commit(&self.f.ctx.tx, r.is_ok());
                self.f.ctx = old;
                att.enter(&self.f.ctx.tx);
                r?;
            }
        }
        Ok(())
    }

    fn store(&mut self, att: &Att, d: &Dest, v: Value) -> Res<()> {
        match d {
            Dest::Var(k, i, _, check, name) => {
                if let Some(c) = check {
                    att.domain_ok(c, &v, &mut self.f, || format!("\"{name}\""))?;
                }
                self.f.vars[*k].borrow_mut()[*i] = v;
            }
            Dest::Field(s, i, _) => {
                if let Some(r) = &mut self.f.slots[*s] {
                    let mut row = r.row.to_vec();
                    if row.len() <= *i {
                        row.resize(*i + 1, Value::Null);
                    }
                    row[*i] = v;
                    r.row = row.into();
                }
            }
        }
        Ok(())
    }
    fn store_all(&mut self, att: &Att, d: &[Dest], v: Vec<Value>) -> Res<()> {
        for (d, v) in d.iter().zip(v) {
            self.store(att, d, v)?;
        }
        Ok(())
    }
    fn cast_all(&self, att: &Att, d: &[Dest], v: Vec<Value>, from: &[Desc]) -> Res<Vec<Value>> {
        if d.len() != v.len() {
            return Err(gds("eds_output_prm_mismatch"));
        }
        let s = att.sess();
        d.iter()
            .zip(v)
            .enumerate()
            .map(|(i, (d, v))| {
                let t = d.desc();
                let v = match from.get(i) {
                    Some(x) if x.is_text() && t.is_text() && x.cs != t.cs && t.cs != 1 => recode(v, x.cs, t.cs)?,
                    _ => v,
                };
                cast(&v, t, &s)
            })
            .collect()
    }

    /// Executa `g` como uma instrução: em erro, desfaz só o que ela fez.
    fn atomic<T>(&mut self, g: impl FnOnce(&mut Self) -> Res<T>) -> Res<T> {
        let tx: Arc<Tx> = self.f.ctx.tx.clone();
        let sp: Savepoint = tx.mark("");
        g(self).inspect_err(|_| tx.rollback_to(&sp))
    }

    fn step(&mut self, att: &Att, op: &Op) -> Res<Option<Signal>> {
        // Subconsultas em cache valem apenas dentro de uma instrução.
        if !self.f.cache.is_empty() && !matches!(op, Op::Next(..) | Op::Jump(..)) {
            self.f.cache.clear();
        }
        match op {
            Op::Assign(d, e) => {
                let v = self.eval(att, e)?;
                self.store(att, d, v)?;
            }
            Op::Eval(e) => {
                self.eval(att, e)?;
            }
            Op::Jump(t, g, e) => {
                self.pc = *t;
                self.unwind(att, *g)?;
                self.set_errs(*e);
            }
            Op::Unless(c, t) => {
                if !att.test(c, &mut self.f)? {
                    self.pc = *t;
                }
            }
            Op::Dml(d, into) => {
                let mut rows = vec![];
                let n = self.atomic(|s| {
                    dml::run(att, &mut s.f, d, &mut |r| {
                        rows.push(r);
                        Ok(())
                    })
                })?;
                self.counts.ins += n.ins;
                self.counts.upd += n.upd;
                self.counts.del += n.del;
                if rows.len() > 1 {
                    return Err(gds("sing_select_err"));
                }
                if let Some(r) = rows.pop() {
                    self.store_all(att, into, r)?;
                }
            }
            Op::Into(q, into) => {
                let r = self.atomic(|s| {
                    let mut c = Cur::new(&q.plan);
                    c.open(att, &mut s.f)?;
                    if !c.next(att, &mut s.f)? {
                        return Ok(None);
                    }
                    let mut v = Vec::with_capacity(q.outs.len());
                    for e in &q.outs {
                        v.push(att.eval(e, &mut s.f)?);
                    }
                    if c.next(att, &mut s.f)? {
                        return Err(gds("sing_select_err"));
                    }
                    Ok(Some(v))
                })?;
                self.f.row_count = r.is_some() as i64;
                if let Some(v) = r {
                    self.store_all(att, into, v)?;
                }
            }
            Op::Call(r, args, into) => {
                let (v, descs) = self.atomic(|s| {
                    let mut v = vec![];
                    for a in args {
                        v.push(att.eval(a, &mut s.f)?);
                    }
                    call_procedure(att, &s.f, r, v)
                })?;
                if !into.is_empty() {
                    if into.len() != v.len() {
                        return Err(gds("prc_out_param_mismatch").s(""));
                    }
                    let v = self.cast_all(att, into, v, &descs)?;
                    self.store_all(att, into, v)?;
                }
            }
            Op::OpenFor(id, q, slot) => {
                let mut cur = Cur::new(&q.plan);
                cur.open(att, &mut self.f)?;
                self.cursors[*id] = CurRt::For { cur, q: q.clone(), slot: *slot };
                self.f.row_count = 0;
            }
            Op::OpenDyn(id, d, n) => {
                let c = self.dynamic(att, d)?;
                let Some(c) = c else { return Err(gds("eds_output_prm_mismatch")) };
                if c.descs().len() != *n {
                    return Err(gds("eds_output_prm_mismatch"));
                }
                self.cursors[*id] = CurRt::Dyn(c);
            }
            Op::Next(id, into, end) => {
                let mut c = std::mem::replace(&mut self.cursors[*id], CurRt::Closed);
                let r = self.next_row(att, &mut c, into);
                self.cursors[*id] = c;
                match r? {
                    Some(v) => {
                        self.store_all(att, into, v)?;
                        self.f.row_count += 1;
                    }
                    None => self.pc = *end,
                }
            }
            Op::CloseFor(id) => {
                if let CurRt::Dyn(c) = std::mem::replace(&mut self.cursors[*id], CurRt::Closed) {
                    c.close(att)?;
                }
            }
            Op::Dynamic(d, into) => {
                let c = self.atomic(|s| s.dynamic(att, d))?;
                if let Some(mut c) = c {
                    let descs = c.descs();
                    let first = c.next(att)?;
                    if descs.len() != into.len() {
                        return Err(gds("eds_output_prm_mismatch"));
                    }
                    if let Some(v) = first {
                        if c.next(att)?.is_some() {
                            return Err(c.singleton(att));
                        }
                        if !into.is_empty() {
                            let v = self.cast_all(att, into, v, &descs)?;
                            self.store_all(att, into, v)?;
                        }
                    }
                    self.f.row_count = c.affected() as i64;
                    c.close(att)?;
                } else if !into.is_empty() {
                    return Err(gds("eds_output_prm_mismatch"));
                }
                att.enter(&self.f.ctx.tx);
            }
            Op::Open(id, q, slot, scroll, n) => {
                if !matches!(self.cursors[*id], CurRt::Closed) {
                    return Err(gds("cursor_already_open").s(n));
                }
                let mut cur = Cur::new(&q.plan);
                cur.open(att, &mut self.f)?;
                self.f.slots[*slot] = None;
                self.cursors[*id] = CurRt::Explicit { cur, q: q.clone(), scroll: *scroll, rows: vec![], pos: 0, done: false };
            }
            Op::Fetch(id, dir, into, slot, n) => {
                let mut c = std::mem::replace(&mut self.cursors[*id], CurRt::Closed);
                let r = self.fetch(att, &mut c, dir, *slot, n);
                self.cursors[*id] = c;
                let r = r?;
                self.f.row_count = r.is_some() as i64;
                if let Some(v) = r {
                    if !into.is_empty() {
                        let CurRt::Explicit { q, .. } = &self.cursors[*id] else { return Ok(None) };
                        let from: Vec<Desc> = q.cols.iter().map(|c| c.desc).collect();
                        let v = self.cast_all(att, into, v, &from)?;
                        self.store_all(att, into, v)?;
                    }
                }
            }
            Op::Close(id, n) => {
                if matches!(self.cursors[*id], CurRt::Closed) {
                    return Err(gds("cursor_not_open").s(n));
                }
                self.cursors[*id] = CurRt::Closed;
            }
            Op::Suspend => return Ok(Some(Signal::Suspend)),
            Op::Exit => return Ok(Some(Signal::End)),
            Op::Return(e) => {
                let v = self.eval(att, e)?;
                if let Some((p, k)) = &self.unit.clone().ret {
                    let v = cast(&v, &p.desc, &att.sess())?;
                    if let Some(k) = k {
                        att.domain_ok(k, &v, &mut self.f, || "RETURN".into())?;
                    }
                    self.ret = Some(v);
                }
                return Ok(Some(Signal::End));
            }
            Op::Raise => return Err(self.errs.last().cloned().unwrap_or_else(|| gds("wish_list"))),
            Op::Exception(n, msg, using) => {
                let code = if using.is_empty() { "random" } else { "formatted_exception" };
                let x = att.catalog().exceptions.get(n).cloned().ok_or_else(|| gds("xcpnotdef").s(n))?;
                let s = att.sess();
                let m = match msg {
                    Some(e) => self.eval(att, e)?.to_text(&s),
                    None => {
                        let mut v = vec![];
                        for u in using {
                            let t = self.eval(att, u)?;
                            v.push(if t.is_null() { "*** null ***".to_string() } else { t.to_text(&s) });
                        }
                        subst(&x.msg, &v)
                    }
                };
                let mut e = gds("except").n(x.id as i32).gds("random").s(n);
                if !m.is_empty() {
                    e = e.gds(code).s(m);
                }
                e.0.exception = Some(n.clone());
                return Err(e);
            }
            Op::Event(e) => {
                let v = self.eval(att, e)?;
                if !v.is_null() {
                    att.events.borrow_mut().push((self.f.ctx.tx.id, v.to_text(&att.sess()).trim_end().to_string()));
                }
            }
            Op::Guard(h) => self.guards.push(Guard::Handler(*h)),
            Op::Unguard => {
                self.guards.pop();
            }
            Op::EndHandler(n) => self.set_errs(*n),
            Op::BeginAuto => {
                let old = self.f.ctx.clone();
                let tx = Arc::new(att.db.begin(att.id, TxMode { ..old.tx.mode }));
                self.f.ctx = Ctx::new(&tx);
                self.guards.push(Guard::Auto(old));
                att.enter(&tx);
            }
            Op::EndAuto => {
                let n = self.guards.len() - 1;
                self.unwind(att, n)?;
            }
            Op::Stmt(s) => {
                let ctx = self.f.ctx.clone();
                self.atomic(|_| att.run_simple(s, &ctx))?;
            }
        }
        Ok(None)
    }
    fn set_errs(&mut self, n: usize) {
        if self.errs.len() > n {
            self.errs.truncate(n);
            self.f.err = self.errs.last().cloned();
        }
    }
    fn eval(&mut self, att: &Att, e: &Expr) -> Res<Value> {
        // Só chamadas e consultas podem deixar efeitos a desfazer.
        if e.volatile() { self.atomic(|s| att.eval(e, &mut s.f)) } else { att.eval(e, &mut self.f) }
    }

    fn next_row(&mut self, att: &Att, c: &mut CurRt, into: &[Dest]) -> Res<Option<Vec<Value>>> {
        match c {
            CurRt::For { cur, q, slot } => {
                if !cur.next(att, &mut self.f)? {
                    return Ok(None);
                }
                let mut v = Vec::with_capacity(q.outs.len());
                for e in &q.outs {
                    v.push(att.eval(e, &mut self.f)?);
                }
                if let Some(s) = slot {
                    self.f.slots[*s] = Some(Rec::of(v.clone()));
                }
                Ok(Some(v))
            }
            CurRt::Dyn(c) => {
                let descs = c.descs();
                let r = c.next(att);
                att.enter(&self.f.ctx.tx);
                match r? {
                    Some(v) => Ok(Some(self.cast_all(att, into, v, &descs)?)),
                    None => Ok(None),
                }
            }
            _ => Ok(None),
        }
    }

    fn fetch(&mut self, att: &Att, c: &mut CurRt, dir: &FetchDirC, slot: Slot, n: &str) -> Res<Option<Vec<Value>>> {
        let CurRt::Explicit { cur, q, scroll, rows, pos, done } = c else { return Err(gds("cursor_not_open").s(n)) };
        let target = q.target.as_ref().map(|t| t.0);
        // Destino pedido; `None` = última linha.
        let want: Option<i64> = match dir {
            FetchDirC::Next => Some(*pos as i64 + 1),
            FetchDirC::Prior => Some(*pos as i64 - 1),
            FetchDirC::First => Some(1),
            FetchDirC::Last => None,
            FetchDirC::Absolute(e) | FetchDirC::Relative(e) => {
                let k = match att.eval(e, &mut self.f)? {
                    Value::Null => 0,
                    v => v.to_i64()?,
                };
                match dir {
                    FetchDirC::Relative(_) => Some(*pos as i64 + k),
                    _ if k == -1 => None,
                    _ if k < 0 => {
                        while !*done {
                            read_more(att, &mut self.f, cur, q, rows, done, target)?;
                        }
                        Some(rows.len() as i64 + 1 + k)
                    }
                    _ => Some(k),
                }
            }
        };
        let base = if *scroll { 0 } else { *pos };
        let k = match want {
            Some(k) if k < 1 => {
                *pos = 0;
                self.f.slots[slot] = None;
                return Ok(None);
            }
            Some(k) => {
                while !*done && rows.len() + base < k as usize {
                    read_more(att, &mut self.f, cur, q, rows, done, target)?;
                }
                k as usize - base
            }
            None => {
                while !*done {
                    read_more(att, &mut self.f, cur, q, rows, done, target)?;
                }
                rows.len()
            }
        };
        if k == 0 || k > rows.len() {
            *pos = base + rows.len() + 1;
            self.f.slots[slot] = None;
            return Ok(None);
        }
        *pos = base + k;
        let r = rows[k - 1].clone();
        if !*scroll {
            rows.clear();
        }
        self.f.slots[slot] = Some(Rec::of(r.0.clone()));
        if let Some(t) = target {
            self.f.slots[t] = r.1;
        }
        Ok(Some(r.0))
    }
    /// Prepara e executa SQL dinâmico.
    fn dynamic(&mut self, att: &Att, d: &Dyn) -> Res<Option<DynCur>> {
        let mut to = [const { String::new() }; 4];
        if let Some(t) = &d.target {
            for (s, e) in to.iter_mut().zip(t) {
                if let Some(e) = e {
                    let v = att.eval(e, &mut self.f)?;
                    if !v.is_null() {
                        *s = v.to_text(&att.sess()).trim_end().to_string();
                    }
                }
            }
        }
        let to = crate::external::Target { source: &to[0], user: &to[1], password: &to[2], role: &to[3] };
        let sql = att.eval(&d.sql, &mut self.f)?;
        let here = d.target.is_none() || att.is_here(&to)?;
        if here && sql.is_null() {
            return Err(gds("exec_sql_invalid_arg"));
        }
        let mut v = vec![];
        for (e, t) in &d.params {
            v.push((att.eval(e, &mut self.f)?, *t));
        }
        let sql = if sql.is_null() { String::new() } else { sql.to_text(&att.sess()) };
        if !here {
            let v = v.into_iter().map(|(v, t)| if t.cs == 0 && t.is_text() { recode(v, 0, crate::charset::UTF8) } else { Ok(v) }).collect::<Res<_>>()?;
            let tx = self.f.ctx.tx.clone();
            return Ok(att.external(&to, &sql, d.named.as_deref(), &d.excess, v, (tx.id, &tx.mode), d.autonomous)?.map(|c| DynCur::There(Box::new(c))));
        }
        let ctx = if d.autonomous { Ctx::new(&Arc::new(att.db.begin(att.id, self.f.ctx.tx.mode))) } else { self.f.ctx.clone() };
        let r = att.dynamic(&sql, d.named.as_deref(), v, &ctx, d.autonomous);
        att.enter(&self.f.ctx.tx);
        Ok(r?.map(|c| DynCur::Here(Box::new(c))))
    }
}

fn read_more(att: &Att, f: &mut Frame, cur: &mut Cur, q: &SelectC, rows: &mut Vec<(Vec<Value>, Option<Rec>)>, done: &mut bool, target: Option<Slot>) -> Res<()> {
    if !cur.next(att, f)? {
        *done = true;
        return Ok(());
    }
    let mut v = Vec::with_capacity(q.outs.len());
    for e in &q.outs {
        v.push(att.eval(e, f)?);
    }
    rows.push((v, target.and_then(|t| f.slots[t].clone())));
    Ok(())
}

/// Substitui `@1`..`@9` na mensagem de uma exceção.
fn subst(m: &str, v: &[String]) -> String {
    let mut o = String::new();
    let mut it = m.chars().peekable();
    while let Some(c) = it.next() {
        if c == '@' {
            if let Some(k) = it.peek().and_then(|c| c.to_digit(10)).filter(|k| *k > 0) {
                if let Some(x) = v.get(k as usize - 1) {
                    it.next();
                    o.push_str(x);
                    continue;
                }
            }
        }
        o.push(c);
    }
    o
}

fn matches_when(w: &When, e: &Error) -> bool {
    match w {
        When::Any => true,
        When::Exception(n) => e.0.exception.as_ref() == Some(n),
        When::Gds(n) => code_of(&n.to_lowercase()).is_some_and(|c| e.has(c)),
        When::SqlCode(c) => e.sqlcode() == *c,
        When::SqlState(s) => e.sqlstate() == s,
    }
}

// ---------------------------------------------------------------- chamadas

fn resolve(att: &Att, f: &Frame, r: &RoutineRef, func: bool) -> Res<(Arc<Unit>, usize)> {
    match r {
        RoutineRef::Stored(n) => Ok((att.unit(if func { ObjKind::Function } else { ObjKind::Procedure }, n)?, usize::MAX)),
        RoutineRef::Local(n) => {
            for (i, u) in f.units.iter().enumerate() {
                if let Some(x) = u.locals.get(n) {
                    return Ok((x.clone(), i));
                }
            }
            Err(gds("subproc_not_impl").s(n))
        }
    }
}
fn start(att: &Att, f: &Frame, r: &RoutineRef, args: Vec<Value>, func: bool) -> Res<Run> {
    let (u, level) = resolve(att, f, r, func)?;
    let outer = (level != usize::MAX).then_some(f);
    Run::new(att, u, f.ctx.clone(), args, outer, level.min(f.vars.len()))
}

pub fn call_function(att: &Att, f: &Frame, r: &RoutineRef, args: Vec<Value>) -> Res<Value> {
    let mut run = start(att, f, r, args, true)?;
    run.resume(att)?;
    let v = run.ret.take().unwrap_or_default();
    if let (true, Some((p, _))) = (v.is_null(), &run.unit.ret) {
        if p.not_null {
            return Err(gds("not_valid").s("RETURN").s("*** null ***"));
        }
    }
    Ok(v)
}
/// EXECUTE PROCEDURE: roda até o primeiro SUSPEND ou o fim.
pub fn call_procedure(att: &Att, f: &Frame, r: &RoutineRef, args: Vec<Value>) -> Res<(Vec<Value>, Vec<Desc>)> {
    let mut run = start(att, f, r, args, false)?;
    run.resume(att)?;
    let d = run.unit.out_params.iter().map(|p| p.desc).collect();
    Ok((run.outputs(), d))
}
pub fn open_procedure(att: &Att, f: &Frame, r: &RoutineRef, args: Vec<Value>) -> Res<ProcRun> {
    Ok(ProcRun(start(att, f, r, args, false)?))
}

/// Procedimento selecionável em leitura.
pub struct ProcRun(pub Run);
impl ProcRun {
    pub fn next(&mut self, att: &Att) -> Res<Option<Vec<Value>>> {
        let cur = att.cur_tx.get();
        let r = self.0.resume(att);
        att.cur_tx.set(cur);
        Ok(match r? {
            Signal::Suspend => Some(self.0.outputs()),
            Signal::End => None,
        })
    }
}

pub fn fire_trigger(att: &Att, c: &Ctx, t: &Trigger, ev: char, old: Option<&Rec>, new: &mut Option<Rec>) -> Res<()> {
    let u = att.unit(ObjKind::Trigger, &t.name)?;
    let mut run = Run::new(att, u, c.clone(), vec![], None, 0)?;
    run.f.action = ev;
    if t.table.is_some() {
        run.f.slots[0] = old.cloned();
        run.f.slots[1] = new.take();
    }
    run.resume(att)?;
    if t.table.is_some() {
        *new = run.f.slots[1].take();
    }
    Ok(())
}
