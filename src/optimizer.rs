//! Ordem das junções e escolha de índices.

use crate::catalog::*;
use crate::compile::{field_expr, Compiler};
use crate::error::*;
use crate::plan::*;
use crate::value::*;
use std::collections::BTreeSet;
use std::sync::Arc;

type Slots = BTreeSet<Slot>;

#[derive(Clone)]
pub struct Leaf {
    pub slot: Slot,
    /// Fonte já compilada; `None` = tabela em `rel`.
    pub plan: Option<Arc<Plan>>,
    pub rel: Option<Arc<Relation>>,
    pub alias: String,
    /// Fluxos externos de que a fonte depende.
    pub lateral: Slots,
}

#[derive(Clone)]
pub enum Join {
    Leaf(Leaf),
    Inner(Vec<Join>, Vec<Expr>),
    Left(Box<Join>, Box<Join>, Vec<Expr>),
    Full(Box<Join>, Box<Join>, Vec<Expr>),
}

impl Join {
    pub fn slots(&self, o: &mut Slots) {
        match self {
            Join::Leaf(l) => {
                o.insert(l.slot);
            }
            Join::Inner(v, _) => v.iter().for_each(|j| j.slots(o)),
            Join::Left(a, b, _) | Join::Full(a, b, _) => {
                a.slots(o);
                b.slots(o);
            }
        }
    }
    fn lateral(&self, o: &mut Slots) {
        match self {
            Join::Leaf(l) => o.extend(&l.lateral),
            Join::Inner(v, _) => v.iter().for_each(|j| j.lateral(o)),
            Join::Left(a, b, _) | Join::Full(a, b, _) => {
                a.lateral(o);
                b.lateral(o);
            }
        }
    }
    fn own(&self) -> Slots {
        let mut s = Slots::new();
        self.slots(&mut s);
        s
    }
}

struct Est {
    plan: Plan,
    rows: f64,
    cost: f64,
}

fn slots_of(e: &Expr) -> Slots {
    let mut s = Slots::new();
    e.slots(&mut s);
    s
}
fn filter(p: Plan, c: Vec<Expr>) -> Plan {
    match c.into_iter().reduce(|a, b| Expr::And(Box::new(a), Box::new(b))) {
        Some(c) => Plan::Filter(Arc::new(p), c),
        None => p,
    }
}
fn selectivity(e: &Expr) -> f64 {
    match e {
        Expr::Cmp(Cmp::Eq | Cmp::Same, ..) | Expr::IsNull(_) => 0.1,
        Expr::Cmp(Cmp::Ne, ..) | Expr::Not(_) => 0.9,
        _ => 0.3,
    }
}
/// A condição rejeita registros nulos de algum destes fluxos?
fn rejects_null(e: &Expr, s: &Slots) -> bool {
    let field = |e: &Expr| matches!(e, Expr::Field(x, _) if s.contains(x));
    match e {
        Expr::Cmp(op, a, b, _) => *op != Cmp::Same && (field(a) || field(b)),
        Expr::Match(_, a, ..) | Expr::In(a, ..) | Expr::InSet(a, ..) => field(a),
        Expr::Not(a) => matches!(&**a, Expr::IsNull(a) if field(a)),
        _ => false,
    }
}

/// O que se pode dizer de uma coluna de índice a partir das condições.
enum Probe {
    Eq(Expr),
    Last(Last),
}

impl Compiler<'_> {
    pub fn optimize(&mut self, j: Join) -> Res<Plan> {
        Ok(self.build(j, vec![], &Slots::new())?.plan)
    }

    /// `conds` só dependem de `j`, de `avail` e de fluxos externos à consulta.
    fn build(&mut self, j: Join, conds: Vec<Expr>, avail: &Slots) -> Res<Est> {
        match j {
            Join::Leaf(l) => self.leaf(&l, conds),
            Join::Inner(items, on) => {
                let mut all = conds;
                all.extend(on);
                let mut flat = vec![];
                flatten(items, &mut flat, &mut all);
                self.inner(flat, all, avail)
            }
            Join::Left(l, r, on) => {
                let (ls, rs) = (l.own(), r.own());
                if conds.iter().any(|c| rejects_null(c, &rs)) {
                    return self.build(Join::Inner(vec![*l, *r], on), conds, avail);
                }
                let (down, above): (Vec<_>, Vec<_>) = conds.into_iter().partition(|c| slots_of(c).is_disjoint(&rs));
                let left = self.build(*l, down, avail)?;
                let mut av = avail.clone();
                av.extend(&ls);
                let e = self.outer(left, *r, on, &ls, &av)?;
                let f: f64 = above.iter().map(selectivity).product();
                Ok(Est { plan: filter(e.plan, above), rows: (e.rows * f).max(1.0), cost: e.cost })
            }
            Join::Full(l, r, on) => {
                let (ls, rs) = (l.own(), r.own());
                let a = self.build(*l, vec![], avail)?;
                let b = self.build(*r, vec![], avail)?;
                let on = on.into_iter().reduce(|a, b| Expr::And(Box::new(a), Box::new(b))).unwrap_or(Expr::Const(Value::Bool(true)));
                let v = |s: Slots| s.into_iter().collect();
                Ok(Est {
                    rows: a.rows + b.rows,
                    cost: a.cost + a.rows * b.cost,
                    plan: filter(Plan::Full(Arc::new(a.plan), Arc::new(b.plan), on, v(ls), v(rs)), conds),
                })
            }
        }
    }

    /// Junção externa à esquerda, por laço com índice ou por hash.
    fn outer(&mut self, l: Est, r: Join, on: Vec<Expr>, ls: &Slots, av: &Slots) -> Res<Est> {
        let rs = r.own();
        let nl = self.build(r.clone(), on.clone(), av)?;
        let nl_cost = l.cost + l.rows * nl.cost;
        let mut lat = Slots::new();
        r.lateral(&mut lat);
        if lat.is_disjoint(ls) {
            if let Some((lk, rk, colls)) = hash_keys(&on, &rs, ls) {
                let alone: Vec<Expr> = on.iter().filter(|c| slots_of(c).is_subset(&rs)).cloned().collect();
                let h = self.build(r, alone, &av.difference(ls).copied().collect())?;
                let cost = l.cost + l.rows + h.cost * 1.5;
                if cost < nl_cost {
                    let rows = l.rows.max(l.rows * h.rows * 0.01);
                    let plan = Plan::Hash { left: Arc::new(l.plan), right: Arc::new(h.plan), lk, rk, colls, slots: rs.into_iter().collect(), on, outer: true };
                    return Ok(Est { plan, rows, cost });
                }
            }
        }
        Ok(Est { rows: l.rows * nl.rows.max(1.0), cost: nl_cost, plan: Plan::Left(Arc::new(l.plan), Arc::new(nl.plan), rs.into_iter().collect()) })
    }

    fn inner(&mut self, mut items: Vec<Join>, conds: Vec<Expr>, avail: &Slots) -> Res<Est> {
        let mut local = Slots::new();
        items.iter().for_each(|i| i.slots(&mut local));
        // Condições sem colunas locais são testadas uma vez, antes de tudo.
        let (mut conds, first): (Vec<_>, Vec<_>) = conds.into_iter().partition(|c| !slots_of(c).is_disjoint(&local));
        let mut bound = Slots::new();
        let mut cur: Option<Est> = if first.is_empty() { None } else { Some(Est { plan: filter(Plan::Dual, first), rows: 1.0, cost: 0.0 }) };
        while !items.is_empty() {
            let mut best: Option<(usize, Est, Vec<Expr>)> = None;
            let mut av = avail.clone();
            av.extend(&bound);
            for i in 0..items.len() {
                let own = items[i].own();
                let mut lat = Slots::new();
                items[i].lateral(&mut lat);
                if lat.iter().any(|s| local.contains(s) && !bound.contains(s) && !own.contains(s)) {
                    continue;
                }
                let (now, rest): (Vec<Expr>, Vec<Expr>) =
                    conds.iter().cloned().partition(|c| slots_of(c).iter().all(|s| !local.contains(s) || bound.contains(s) || own.contains(s)));
                let linked = bound.is_empty() || now.iter().any(|c| !slots_of(c).is_disjoint(&bound));
                let nl = self.build(items[i].clone(), now.clone(), &av)?;
                let (lr, lc) = cur.as_ref().map_or((1.0, 0.0), |c| (c.rows, c.cost));
                let mut e = Est { rows: lr * nl.rows, cost: lc + lr * nl.cost, plan: nl.plan };
                let mut hash = None;
                if !bound.is_empty() && lat.is_disjoint(&bound) {
                    if let Some(k) = hash_keys(&now, &own, &bound) {
                        let alone: Vec<Expr> = now.iter().filter(|c| slots_of(c).is_disjoint(&bound)).cloned().collect();
                        let h = self.build(items[i].clone(), alone, avail)?;
                        let cost = lc + lr + h.cost * 1.5;
                        if cost < e.cost {
                            e = Est { rows: (lr * h.rows * 0.1).max(lr.min(h.rows)), cost, plan: h.plan };
                            hash = Some((k, now));
                        }
                    }
                }
                // Produtos cartesianos ficam para o fim.
                let score = |e: &Est, linked: bool| e.cost + e.rows + if linked { 0.0 } else { 1e12 };
                let s = score(&e, linked);
                if best.as_ref().is_none_or(|b| s < b.1.cost) {
                    let left = cur.is_some();
                    let plan = match (hash, left) {
                        (Some(((lk, rk, colls), on)), _) => {
                            Plan::Hash { left: Arc::new(Plan::Empty), right: Arc::new(e.plan), lk, rk, colls, slots: own.into_iter().collect(), on, outer: false }
                        }
                        (None, true) => Plan::Loop(Arc::new(Plan::Empty), Arc::new(e.plan)),
                        _ => e.plan,
                    };
                    best = Some((i, Est { plan, rows: e.rows, cost: s }, rest));
                }
            }
            let Some((i, mut e, rest)) = best else {
                return Err(dsql(-104).gds("dsql_command_err"));
            };
            if e.cost >= 1e12 {
                e.cost -= 1e12;
            }
            e.cost -= e.rows;
            if let Some(c) = cur.take() {
                match &mut e.plan {
                    Plan::Hash { left, .. } | Plan::Loop(left, _) => *left = Arc::new(c.plan),
                    _ => {}
                }
            }
            bound.extend(items.remove(i).own());
            conds = rest;
            cur = Some(e);
        }
        Ok(cur.unwrap_or(Est { plan: Plan::Dual, rows: 1.0, cost: 0.0 }))
    }

    fn leaf(&mut self, l: &Leaf, conds: Vec<Expr>) -> Res<Est> {
        let sel: f64 = conds.iter().map(selectivity).product();
        if let Some(p) = &l.plan {
            let n = 1000.0;
            return Ok(Est { plan: if conds.is_empty() { share(p) } else { filter(share(p), conds) }, rows: (n * sel).max(1.0), cost: n });
        }
        let Some(rel) = &l.rel else { return Ok(Est { plan: Plan::Empty, rows: 0.0, cost: 0.0 }) };
        if rel.kind == RelKind::System {
            let plan = Plan::Sys { slot: l.slot, rel: rel.clone(), alias: l.alias.clone() };
            return Ok(Est { plan: filter(plan, conds), rows: (200.0 * sel).max(1.0), cost: 400.0 });
        }
        let n = self.att.table_len(rel) as f64;
        let (mut access, mut rows, mut cost) = (Access::Full, (n * sel).max(1.0), n.max(1.0));
        for c in &conds {
            if let Expr::Cmp(Cmp::Eq, a, b, _) = c {
                for (a, b) in [(a, b), (b, a)] {
                    if **a == Expr::DbKey(l.slot) && !slots_of(b).contains(&l.slot) {
                        access = Access::DbKey((**b).clone());
                        (rows, cost) = (1.0, 0.5);
                    }
                }
            }
        }
        if !matches!(access, Access::DbKey(_)) {
            let fetch = self.att.fetch_cost(rel);
            for ix in self.cat.clone().table_indexes(&rel.name).filter(|i| i.active) {
                if let Some((a, r)) = self.match_index(ix, rel, l.slot, &conds, n)? {
                    let c = 1.0 + r * fetch;
                    if matches!(access, Access::Full) || c < cost {
                        (access, cost) = (a, c);
                        rows = r.min(rows.max(1.0)).max(if r < 1.0 { r } else { 1.0 });
                    }
                }
            }
        }
        let plan = Plan::Scan { slot: l.slot, rel: rel.clone(), access, alias: l.alias.clone() };
        Ok(Est { plan: filter(plan, conds), rows, cost })
    }

    /// Expressões indexadas, com seus tipos.
    pub fn index_exprs(&mut self, ix: &Index, rel: &Arc<Relation>, slot: Slot) -> Res<Vec<(Expr, Desc)>> {
        let Some(t) = &ix.expr else {
            let mut v = vec![];
            for c in &ix.cols {
                let f = rel.field(c).ok_or_else(|| gds("fldnotdef").s(c).s(&rel.name))?;
                v.push((field_expr(f, slot), f.desc));
            }
            return Ok(v);
        };
        let ast = crate::parser::parse_expr(t)?;
        Ok(vec![self.isolated(rel, slot, |c| c.scalar(&ast))?])
    }
    /// Condição de um índice parcial.
    pub fn index_cond(&mut self, ix: &Index, rel: &Arc<Relation>, slot: Slot) -> Res<Option<Expr>> {
        let Some(t) = &ix.cond else { return Ok(None) };
        let ast = crate::parser::parse_expr(t)?;
        self.isolated(rel, slot, |c| c.cond(&ast)).map(Some)
    }

    fn match_index(&mut self, ix: &Index, rel: &Arc<Relation>, slot: Slot, conds: &[Expr], n: f64) -> Res<Option<(Access, f64)>> {
        if let Some(c) = self.index_cond(ix, rel, slot)? {
            let mut need = vec![];
            conjuncts(c, &mut need);
            let implied = |n: &Expr| {
                conds.contains(n)
                    || matches!(n, Expr::Not(x) if matches!(&**x, Expr::IsNull(f) if conds.iter().any(|c| matches!(c, Expr::Cmp(op, a, b, _) if *op != Cmp::Same && (a == f || b == f)))))
            };
            if !need.iter().all(implied) {
                return Ok(None);
            }
        }
        let cols = self.index_exprs(ix, rel, slot)?;
        let mut eq = vec![];
        let mut last = Last::None;
        for (e, d) in &cols {
            match probe(e, d, slot, conds) {
                Some(Probe::Eq(x)) => eq.push(x),
                Some(Probe::Last(l)) => {
                    last = l;
                    break;
                }
                None => break,
            }
        }
        if eq.is_empty() && matches!(last, Last::None) {
            return Ok(None);
        }
        let hint = self.att.index_distinct(rel, ix.id) as f64;
        let distinct = if ix.unique { n } else { hint.max(n.sqrt()) }.max(1.0);
        let mut rows = n / distinct.powf(eq.len() as f64 / cols.len() as f64);
        rows *= match &last {
            Last::None => 1.0,
            Last::Range(Some(_), Some(_)) => 0.1,
            Last::Range(..) => 0.33,
            Last::Starting(_) => 0.05,
            Last::In(v) => (v.len() as f64 / distinct.powf(1.0 / cols.len() as f64)).min(1.0),
        };
        let descs = cols.iter().map(|c| c.1).collect();
        Ok(Some((Access::Index { id: ix.id, name: ix.name.clone(), eq, last, descs, order: None }, rows)))
    }

    /// Tenta obter a ordenação pedida diretamente de um índice.
    pub fn index_order(&mut self, p: &mut Plan, keys: &[SortKey]) -> bool {
        match p {
            Plan::Filter(c, _) | Plan::Lock { child: c, .. } => Arc::get_mut(c).is_some_and(|c| self.index_order(c, keys)),
            Plan::Loop(a, b) if matches!(&**a, Plan::Filter(d, _) if matches!(**d, Plan::Dual)) => Arc::get_mut(b).is_some_and(|c| self.index_order(c, keys)),
            Plan::Loop(a, _) | Plan::Left(a, ..) | Plan::Hash { left: a, .. } => Arc::get_mut(a).is_some_and(|c| self.index_order(c, keys)),
            Plan::Scan { slot, rel, access, .. } => {
                let rev = keys[0].desc;
                if keys.iter().any(|k| k.desc != rev || k.nulls_first == rev) {
                    return false;
                }
                let (slot, rel) = (*slot, rel.clone());
                let fits = |cols: &[(Expr, Desc)], skip: usize| {
                    cols.len() >= skip + keys.len() && cols[skip..].iter().zip(keys).all(|(c, k)| c.0 == k.expr && KeyClass::of(&c.1) == k.class)
                };
                match access {
                    Access::Index { id, eq, last, order, .. } => {
                        if matches!(last, Last::In(_)) {
                            return false;
                        }
                        let Some(ix) = self.cat.clone().indexes.values().find(|i| i.id == *id).cloned() else { return false };
                        let Ok(cols) = self.index_exprs(&ix, &rel, slot) else { return false };
                        if fits(&cols, eq.len()) || fits(&cols, 0) {
                            *order = Some(rev);
                            return true;
                        }
                        false
                    }
                    Access::Full => {
                        for ix in self.cat.clone().table_indexes(&rel.name).filter(|i| i.active && i.cond.is_none()) {
                            let Ok(cols) = self.index_exprs(ix, &rel, slot) else { continue };
                            if fits(&cols, 0) {
                                *access = Access::Index { id: ix.id, name: ix.name.clone(), eq: vec![], last: Last::None, descs: cols.iter().map(|c| c.1).collect(), order: Some(rev) };
                                return true;
                            }
                        }
                        false
                    }
                    Access::DbKey(_) => true,
                }
            }
            _ => false,
        }
    }
}

/// Uma subárvore compilada é movida quando possível, ou envolvida sem custo.
fn share(p: &Arc<Plan>) -> Plan {
    Plan::Concat(vec![p.clone()])
}

fn flatten(items: Vec<Join>, out: &mut Vec<Join>, conds: &mut Vec<Expr>) {
    for i in items {
        match i {
            Join::Inner(v, c) => {
                conds.extend(c);
                flatten(v, out, conds);
            }
            j => out.push(j),
        }
    }
}

/// Pares de igualdade entre os dois lados de uma junção.
#[allow(clippy::type_complexity)]
fn hash_keys(conds: &[Expr], right: &Slots, left: &Slots) -> Option<(Vec<Expr>, Vec<Expr>, Vec<crate::charset::Coll>)> {
    let (mut l, mut r, mut k) = (vec![], vec![], vec![]);
    for c in conds {
        if let Expr::Cmp(Cmp::Eq, a, b, coll) = c {
            let (sa, sb) = (slots_of(a), slots_of(b));
            // Um lado só da direita, o outro com algo da esquerda e nada da direita.
            let ok = |x: &Slots, y: &Slots| !x.is_empty() && x.is_subset(right) && !y.is_disjoint(left) && y.is_disjoint(right);
            let (x, y) = if ok(&sa, &sb) {
                (b, a)
            } else if ok(&sb, &sa) {
                (a, b)
            } else {
                continue;
            };
            if x.volatile() || y.volatile() {
                continue;
            }
            l.push((**x).clone());
            r.push((**y).clone());
            k.push(*coll);
        }
    }
    (!l.is_empty()).then_some((l, r, k))
}

fn probe(target: &Expr, d: &Desc, slot: Slot, conds: &[Expr]) -> Option<Probe> {
    let usable = |e: &Expr| !slots_of(e).contains(&slot) && !e.volatile();
    let coll_ok = |c: &crate::charset::Coll| !d.is_text() || *c == d.coll;
    let mut lo = None;
    let mut hi = None;
    let mut other = None;
    for c in conds {
        match c {
            Expr::Cmp(op, a, b, coll) if coll_ok(coll) => {
                let (op, x) = if **a == *target && usable(b) {
                    (*op, b)
                } else if **b == *target && usable(a) {
                    (op.flip(), a)
                } else {
                    continue;
                };
                match op {
                    Cmp::Eq | Cmp::Same => return Some(Probe::Eq((**x).clone())),
                    Cmp::Gt | Cmp::Ge => lo = lo.or(Some((**x).clone())),
                    Cmp::Lt | Cmp::Le => hi = hi.or(Some((**x).clone())),
                    Cmp::Ne => {}
                }
            }
            Expr::IsNull(a) if **a == *target => return Some(Probe::Eq(Expr::Const(Value::Null))),
            Expr::In(a, v, coll) if **a == *target && coll_ok(coll) && v.iter().all(usable) => other = Some(Last::In(v.clone())),
            Expr::Match(m @ (Match::Starting | Match::Like), a, p, esc, coll) if **a == *target && d.is_text() && !d.coll.ling && coll_ok(coll) => match (m, &**p) {
                (Match::Starting, p) if usable(p) => other = other.or(Some(Last::Starting(p.clone()))),
                (Match::Like, Expr::Const(Value::Str(s))) if esc.is_none() => {
                    let n = s.find(['%', '_']).unwrap_or(s.len());
                    if n > 0 {
                        other = other.or(Some(Last::Starting(Expr::Const(str_val(&s[..n])))));
                    }
                }
                _ => {}
            },
            Expr::Not(a) if **a == *target && d.ty == Ty::Bool => return Some(Probe::Eq(Expr::Const(Value::Bool(false)))),
            c if c == target && d.ty == Ty::Bool => return Some(Probe::Eq(Expr::Const(Value::Bool(true)))),
            c => {
                // a = 1 OR a = 2
                let mut v = vec![];
                if or_list(c, target, &coll_ok, &usable, &mut v) {
                    other = other.or(Some(Last::In(v)));
                }
            }
        }
    }
    match (other, lo, hi) {
        (Some(l), ..) => Some(Probe::Last(l)),
        (_, None, None) => None,
        (_, l, h) => Some(Probe::Last(Last::Range(l, h))),
    }
}
fn or_list(e: &Expr, t: &Expr, coll: &dyn Fn(&crate::charset::Coll) -> bool, usable: &dyn Fn(&Expr) -> bool, out: &mut Vec<Expr>) -> bool {
    match e {
        Expr::Or(a, b) => or_list(a, t, coll, usable, out) && or_list(b, t, coll, usable, out),
        Expr::Cmp(Cmp::Eq, a, b, c) if coll(c) => {
            let x = if **a == *t { b } else if **b == *t { a } else { return false };
            out.push((**x).clone());
            usable(x)
        }
        _ => false,
    }
}
