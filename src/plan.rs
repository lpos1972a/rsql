//! Formas compiladas: expressões ligadas a posições e árvore de acesso.

use crate::ast::Exclude;
use crate::catalog::{RelKind, Relation};
use crate::charset::Coll;
use crate::funcs::FuncDef;
use crate::value::*;
use std::collections::BTreeSet;
use std::sync::Arc;

/// Posição do registro corrente de um fluxo no quadro de execução.
pub type Slot = usize;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cmp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Same,
}
impl Cmp {
    pub fn flip(self) -> Cmp {
        match self {
            Cmp::Lt => Cmp::Gt,
            Cmp::Le => Cmp::Ge,
            Cmp::Gt => Cmp::Lt,
            Cmp::Ge => Cmp::Le,
            c => c,
        }
    }
    pub fn test(self, o: std::cmp::Ordering) -> bool {
        match self {
            Cmp::Eq | Cmp::Same => o.is_eq(),
            Cmp::Ne => o.is_ne(),
            Cmp::Lt => o.is_lt(),
            Cmp::Le => o.is_le(),
            Cmp::Gt => o.is_gt(),
            Cmp::Ge => o.is_ge(),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Match {
    Like,
    Similar,
    Containing,
    Starting,
}

/// Variáveis de contexto.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CtxVar {
    Date,
    Time(u8),
    Timestamp(u8),
    LocalTime(u8),
    LocalTimestamp(u8),
    User,
    Role,
    Connection,
    Transaction,
    RowCount,
    SqlCode,
    GdsCode,
    SqlState,
    ErrException,
    ErrMessage,
    Inserting,
    Updating,
    Deleting,
    Resetting,
}

/// Chamada a rotina armazenada ou local.
#[derive(Clone, Debug, PartialEq)]
pub enum RoutineRef {
    /// `NOME` ou `PACOTE.NOME`
    Stored(String),
    Local(String),
}

#[derive(Clone, Debug)]
pub enum Expr {
    Const(Value),
    Param(usize),
    /// Profundidade (0 = rotina corrente) e índice.
    Var(usize, usize),
    Field(Slot, usize),
    /// Elemento de um array.
    Elem(Box<Expr>, Vec<Expr>),
    DbKey(Slot),
    RecVersion(Slot),
    /// Nulo quando todos os fluxos estão sem registro (lado opcional de junção externa).
    Guard(Vec<Slot>, Box<Expr>),
    Cast(Box<Expr>, Desc),
    /// FLOAT para texto usa 8 dígitos.
    FloatText(Box<Expr>, Desc),
    /// Forma final do valor (preenchimento de CHAR, escala) que some quando o valor é usado em outra expressão.
    Pad(Box<Expr>, Desc),
    Recode(Box<Expr>, u8, u8),
    /// Valida NOT NULL e CHECK de domínio em um CAST.
    DomainCheck(Box<Expr>, Arc<DomainCheck>),
    Neg(Box<Expr>),
    Arith(Op, Box<Expr>, Box<Expr>, Desc),
    ArithDt(Op, Box<Expr>, Box<Expr>, Desc),
    Concat(Box<Expr>, Box<Expr>, Desc),
    Cmp(Cmp, Box<Expr>, Box<Expr>, Coll),
    And(Box<Expr>, Box<Expr>),
    Or(Box<Expr>, Box<Expr>),
    Not(Box<Expr>),
    IsNull(Box<Expr>),
    Match(Match, Box<Expr>, Box<Expr>, Option<Box<Expr>>, Coll),
    In(Box<Expr>, Vec<Expr>, Coll),
    Case(Vec<(Expr, Expr)>, Box<Expr>),
    Coalesce(Vec<Expr>),
    /// Função interna, argumentos, tipo do resultado e tipos dos argumentos.
    Func(&'static FuncDef, Vec<Expr>, Arc<(Desc, Vec<Desc>)>),
    Ctx(CtxVar),
    GenId(u32, i64, Option<Box<Expr>>),
    Call(RoutineRef, Vec<Expr>, Desc),
    Sub(Arc<SelectC>),
    Exists(Arc<SelectC>),
    Singular(Arc<SelectC>),
    /// `lhs IN (subconsulta sem correlação)`, com o conjunto em cache.
    InSet(Box<Expr>, Arc<SelectC>, KeyClass),
    /// Comparação quantificada; `true` = ALL.
    Quant(Cmp, bool, Box<Expr>, Arc<SelectC>, Coll),
}

#[derive(Debug)]
pub struct DomainCheck {
    pub name: String,
    pub not_null: bool,
    /// Expressão sobre o valor em `Field(slot, 0)`.
    pub check: Option<(Slot, Expr)>,
}

impl PartialEq for Expr {
    fn eq(&self, o: &Expr) -> bool {
        use Expr::*;
        match (self, o) {
            (Const(a), Const(b)) => std::mem::discriminant(a) == std::mem::discriminant(b) && a == b,
            (Param(a), Param(b)) => a == b,
            (Var(a, b), Var(c, d)) | (Field(a, b), Field(c, d)) => a == c && b == d,
            (DbKey(a), DbKey(b)) | (RecVersion(a), RecVersion(b)) => a == b,
            (Guard(_, a), Guard(_, b)) | (Neg(a), Neg(b)) | (Not(a), Not(b)) | (IsNull(a), IsNull(b)) => a == b,
            (Cast(a, x), Cast(b, y)) | (FloatText(a, x), FloatText(b, y)) | (Pad(a, x), Pad(b, y)) => x == y && a == b,
            (Recode(a, p, q), Recode(b, r, s)) => p == r && q == s && a == b,
            (Arith(p, a, b, _), Arith(q, c, d, _)) | (ArithDt(p, a, b, _), ArithDt(q, c, d, _)) => p == q && a == c && b == d,
            (Concat(a, b, _), Concat(c, d, _)) | (And(a, b), And(c, d)) | (Or(a, b), Or(c, d)) => a == c && b == d,
            (Cmp(p, a, b, x), Cmp(q, c, d, y)) => p == q && a == c && b == d && x == y,
            (Match(p, a, b, e, x), Match(q, c, d, g, y)) => p == q && a == c && b == d && e == g && x == y,
            (In(a, b, x), In(c, d, y)) => a == c && b == d && x == y,
            (Case(a, b), Case(c, d)) => a == c && b == d,
            (Coalesce(a), Coalesce(b)) => a == b,
            (Elem(a, b), Elem(c, d)) => a == c && b == d,
            (Func(f, a, _), Func(g, b, _)) => f.name == g.name && f.det && a == b,
            (Ctx(a), Ctx(b)) => a == b,
            (Call(a, b, _), Call(c, d, _)) => a == c && b == d,
            (Sub(a), Sub(b)) | (Exists(a), Exists(b)) | (Singular(a), Singular(b)) => Arc::ptr_eq(a, b),
            _ => false,
        }
    }
}

impl Expr {
    /// Visita as subexpressões diretas e as subconsultas.
    pub fn walk(&self, f: &mut dyn FnMut(&Expr), s: &mut dyn FnMut(&Arc<SelectC>)) {
        use Expr::*;
        match self {
            Const(_) | Param(_) | Var(..) | Field(..) | DbKey(_) | RecVersion(_) | Ctx(_) => {}
            Guard(_, a) | Cast(a, _) | FloatText(a, _) | Pad(a, _) | Recode(a, ..) | DomainCheck(a, _) | Neg(a) | Not(a) | IsNull(a) => f(a),
            Arith(_, a, b, _) | ArithDt(_, a, b, _) | Concat(a, b, _) | Cmp(_, a, b, _) | And(a, b) | Or(a, b) => {
                f(a);
                f(b);
            }
            Match(_, a, b, c, _) => {
                f(a);
                f(b);
                if let Some(c) = c {
                    f(c);
                }
            }
            In(a, v, _) | Elem(a, v) => {
                f(a);
                v.iter().for_each(f);
            }
            Case(w, e) => {
                for (a, b) in w {
                    f(a);
                    f(b);
                }
                f(e);
            }
            Coalesce(v) | Func(_, v, _) | Call(_, v, _) => v.iter().for_each(f),
            GenId(_, _, e) => {
                if let Some(e) = e {
                    f(e);
                }
            }
            Sub(q) | Exists(q) | Singular(q) => s(q),
            InSet(a, q, _) => {
                f(a);
                s(q);
            }
            Quant(_, _, a, q, _) => {
                f(a);
                s(q);
            }
        }
    }
    /// Fluxos de que a expressão depende (inclui os externos usados em subconsultas).
    pub fn slots(&self, out: &mut BTreeSet<Slot>) {
        match self {
            Expr::Field(s, _) | Expr::DbKey(s) | Expr::RecVersion(s) => {
                out.insert(*s);
                return;
            }
            Expr::DomainCheck(a, _) => return a.slots(out),
            Expr::Guard(v, _) => out.extend(v),
            _ => {}
        }
        let mut subs = vec![];
        self.walk(&mut |e| e.slots(out), &mut |q| subs.push(q.clone()));
        for q in subs {
            out.extend(q.free.iter().copied());
        }
    }
    /// Pode dar resultado diferente a cada avaliação na mesma instrução?
    pub fn volatile(&self) -> bool {
        match self {
            Expr::Call(..) | Expr::GenId(..) => return true,
            Expr::Func(f, ..) if !f.det => return true,
            _ => {}
        }
        let (mut v, mut sv) = (false, false);
        self.walk(&mut |e| v |= e.volatile(), &mut |q| sv |= q.volatile);
        v || sv
    }
}

pub fn conjuncts(e: Expr, out: &mut Vec<Expr>) {
    match e {
        Expr::And(a, b) => {
            conjuncts(*a, out);
            conjuncts(*b, out);
        }
        e => out.push(e),
    }
}

/// Metadados de uma coluna de saída.
#[derive(Clone, Debug)]
pub struct OutCol {
    pub desc: Desc,
    pub name: String,
    pub alias: String,
    pub relation: String,
    pub rel_alias: String,
    pub owner: String,
}

#[derive(Debug)]
pub struct SelectC {
    pub plan: Arc<Plan>,
    pub outs: Vec<Expr>,
    pub cols: Vec<OutCol>,
    /// Fluxos externos referenciados.
    pub free: Vec<Slot>,
    /// Sem correlação nem funções voláteis: o resultado pode ser reaproveitado.
    pub cacheable: bool,
    pub volatile: bool,
    /// Fluxo da tabela, quando a consulta é atualizável por cursor.
    pub target: Option<(Slot, Arc<Relation>)>,
    pub lock: bool,
}

#[derive(Clone, Debug)]
pub enum Last {
    None,
    Range(Option<Expr>, Option<Expr>),
    Starting(Expr),
    In(Vec<Expr>),
}

#[derive(Clone, Debug)]
pub enum Access {
    Full,
    /// `order`: varredura usada para ORDER BY; `Some(true)` = de trás para frente.
    Index { id: u32, name: String, eq: Vec<Expr>, last: Last, descs: Vec<Desc>, order: Option<bool> },
    DbKey(Expr),
}

#[derive(Debug, Clone)]
pub struct SortKey {
    pub expr: Expr,
    pub class: KeyClass,
    pub desc: bool,
    pub nulls_first: bool,
}

#[derive(Debug)]
pub struct AggC {
    pub name: String,
    pub args: Vec<Expr>,
    pub arg_desc: Vec<Desc>,
    pub distinct: bool,
    pub filter: Option<Expr>,
    pub desc: Desc,
}

#[derive(Debug)]
pub enum BoundC {
    UnboundedPreceding,
    Preceding(Expr),
    Current,
    Following(Expr),
    UnboundedFollowing,
}

#[derive(Debug)]
pub struct WinC {
    pub agg: AggC,
    pub partition: Vec<(Expr, KeyClass)>,
    pub order: Vec<SortKey>,
    pub rows: bool,
    pub start: BoundC,
    pub end: BoundC,
    pub exclude: Exclude,
    pub from_last: bool,
}

#[derive(Debug)]
pub enum Plan {
    /// Um registro vazio.
    Dual,
    Empty,
    Scan { slot: Slot, rel: Arc<Relation>, access: Access, alias: String },
    Sys { slot: Slot, rel: Arc<Relation>, alias: String },
    Proc { slot: Slot, call: RoutineRef, args: Vec<Expr>, alias: String },
    /// Registro corrente da CTE recursiva.
    RecRef { slot: Slot, alias: String },
    Filter(Arc<Plan>, Expr),
    Loop(Arc<Plan>, Arc<Plan>),
    Left(Arc<Plan>, Arc<Plan>, Vec<Slot>),
    /// Junção completa: condição, fluxos da esquerda e da direita.
    Full(Arc<Plan>, Arc<Plan>, Expr, Vec<Slot>, Vec<Slot>),
    Hash { left: Arc<Plan>, right: Arc<Plan>, lk: Vec<Expr>, rk: Vec<Expr>, colls: Vec<Coll>, slots: Vec<Slot>, on: Vec<Expr>, outer: bool },
    Agg { child: Arc<Plan>, keys: Vec<(Expr, KeyClass)>, aggs: Vec<AggC>, slot: Slot, grouped: bool },
    Window { child: Arc<Plan>, wins: Vec<WinC>, slot: Slot, slots: Vec<Slot> },
    Project { child: Arc<Plan>, exprs: Vec<Expr>, slot: Slot },
    Distinct { child: Arc<Plan>, slot: Slot, classes: Vec<KeyClass> },
    Concat(Vec<Arc<Plan>>),
    Sort { child: Arc<Plan>, keys: Vec<SortKey>, slots: Vec<Slot> },
    Limit { child: Arc<Plan>, skip: Option<Expr>, first: Option<Expr>, to: bool },
    /// CTE recursiva em profundidade: âncora, membros, saída, registro pai, fluxos internos.
    Recursive { anchor: Arc<Plan>, member: Arc<Plan>, out: Slot, parent: Slot, inner: Vec<Slot> },
    Lock { child: Arc<Plan>, slot: Slot, rel: Arc<Relation>, skip_locked: bool },
}

impl Plan {
    /// Fluxos preenchidos por esta árvore.
    pub fn slots(&self, o: &mut BTreeSet<Slot>) {
        match self {
            Plan::Dual | Plan::Empty | Plan::RecRef { .. } => {}
            Plan::Scan { slot, .. } | Plan::Sys { slot, .. } | Plan::Proc { slot, .. } => {
                o.insert(*slot);
            }
            Plan::Filter(c, _) | Plan::Sort { child: c, .. } | Plan::Limit { child: c, .. } | Plan::Lock { child: c, .. } => c.slots(o),
            Plan::Loop(a, b) | Plan::Left(a, b, _) | Plan::Full(a, b, ..) => {
                a.slots(o);
                b.slots(o);
            }
            Plan::Hash { left, right, .. } => {
                left.slots(o);
                right.slots(o);
            }
            // Só a saída é visível acima destes nós.
            Plan::Agg { slot, .. } | Plan::Project { slot, .. } | Plan::Distinct { slot, .. } => {
                o.insert(*slot);
            }
            Plan::Window { child, slot, .. } => {
                child.slots(o);
                o.insert(*slot);
            }
            Plan::Concat(v) => v.iter().for_each(|c| c.slots(o)),
            Plan::Recursive { out, .. } => {
                o.insert(*out);
            }
        }
    }
    /// Todos os fluxos tocados, inclusive os internos.
    pub fn all_slots(&self, o: &mut BTreeSet<Slot>) {
        self.slots(o);
        for c in self.children() {
            c.all_slots(o);
        }
    }
    pub fn children(&self) -> Vec<&Arc<Plan>> {
        match self {
            Plan::Dual | Plan::Empty | Plan::RecRef { .. } | Plan::Scan { .. } | Plan::Sys { .. } | Plan::Proc { .. } => vec![],
            Plan::Filter(c, _) | Plan::Sort { child: c, .. } | Plan::Limit { child: c, .. } | Plan::Lock { child: c, .. }
            | Plan::Agg { child: c, .. } | Plan::Project { child: c, .. } | Plan::Distinct { child: c, .. } | Plan::Window { child: c, .. } => vec![c],
            Plan::Loop(a, b) | Plan::Left(a, b, _) | Plan::Full(a, b, ..) => vec![a, b],
            Plan::Hash { left, right, .. } => vec![left, right],
            Plan::Concat(v) => v.iter().collect(),
            Plan::Recursive { anchor, member, .. } => vec![anchor, member],
        }
    }
    pub fn exprs(&self) -> Vec<&Expr> {
        match self {
            Plan::Scan { access: Access::DbKey(e), .. } => vec![e],
            Plan::Scan { access: Access::Index { eq, last, .. }, .. } => {
                let mut v: Vec<&Expr> = eq.iter().collect();
                match last {
                    Last::Range(a, b) => v.extend(a.iter().chain(b)),
                    Last::Starting(e) => v.push(e),
                    Last::In(l) => v.extend(l),
                    Last::None => {}
                }
                v
            }
            Plan::Proc { args, .. } => args.iter().collect(),
            Plan::Filter(_, e) | Plan::Full(_, _, e, ..) => vec![e],
            Plan::Hash { lk, rk, on, .. } => lk.iter().chain(rk).chain(on).collect(),
            Plan::Agg { keys, aggs, .. } => {
                keys.iter().map(|k| &k.0).chain(aggs.iter().flat_map(|a| a.args.iter().chain(&a.filter))).collect()
            }
            Plan::Window { wins, .. } => wins
                .iter()
                .flat_map(|w| {
                    w.agg.args.iter().chain(&w.agg.filter).chain(w.partition.iter().map(|p| &p.0)).chain(w.order.iter().map(|o| &o.expr)).chain(
                        [&w.start, &w.end].into_iter().filter_map(|b| match b {
                            BoundC::Preceding(e) | BoundC::Following(e) => Some(e),
                            _ => None,
                        }),
                    )
                })
                .collect(),
            Plan::Project { exprs, .. } => exprs.iter().collect(),
            Plan::Sort { keys, .. } => keys.iter().map(|k| &k.expr).collect(),
            Plan::Limit { skip, first, .. } => skip.iter().chain(first).collect(),
            _ => vec![],
        }
    }
    pub fn visit(&self, f: &mut dyn FnMut(&Plan)) {
        f(self);
        for c in self.children() {
            c.visit(f);
        }
    }

    /// Texto no formato `PLAN (...)` do Firebird.
    pub fn text(&self) -> String {
        let mut out = String::new();
        fn go(p: &Plan) -> Option<String> {
            Some(match p {
                Plan::Dual | Plan::Empty => return None,
                Plan::Scan { rel, access, alias, .. } => match access {
                    Access::Full => format!("{alias} NATURAL"),
                    Access::DbKey(_) if rel.kind == RelKind::External => format!("{alias} NATURAL"),
                    Access::DbKey(_) => format!("{alias} INDEX ()"),
                    Access::Index { name, order: Some(_), eq, last: Last::None, .. } if eq.is_empty() => format!("{alias} ORDER {name}"),
                    Access::Index { name, .. } => format!("{alias} INDEX ({name})"),
                },
                Plan::Sys { alias, .. } | Plan::Proc { alias, .. } | Plan::RecRef { alias, .. } => format!("{alias} NATURAL"),
                Plan::Loop(a, b) | Plan::Left(a, b, _) => {
                    let mut v = vec![];
                    for x in [a, b] {
                        if let Some(t) = go(x) {
                            // Achata junções à esquerda: JOIN (A, B, C).
                            match t.strip_prefix("JOIN (").and_then(|t| t.strip_suffix(')')) {
                                Some(i) if v.is_empty() => v.push(i.to_string()),
                                _ => v.push(t),
                            }
                        }
                    }
                    if v.len() < 2 {
                        return v.pop();
                    }
                    format!("JOIN ({})", v.join(", "))
                }
                Plan::Full(a, b, ..) => format!("JOIN ({}, {})", go(a)?, go(b)?),
                Plan::Hash { left, right, .. } => format!("HASH ({}, {})", go(left)?, go(right)?),
                Plan::Sort { child, .. } | Plan::Distinct { child, .. } | Plan::Agg { child, grouped: true, .. } => {
                    let t = go(child)?;
                    if t.starts_with("SORT (") { t } else { format!("SORT ({t})") }
                }
                Plan::Concat(v) => v.iter().filter_map(|c| go(c)).collect::<Vec<_>>().join(", "),
                p => p.children().iter().filter_map(|c| go(c)).collect::<Vec<_>>().join(", "),
            })
        }
        if let Some(t) = go(self) {
            out = if t.contains(" (") && !t.contains(" INDEX (") && !t.contains(" ORDER ") || t.starts_with("JOIN") || t.starts_with("SORT") || t.starts_with("HASH") {
                format!("PLAN {t}")
            } else {
                format!("PLAN ({t})")
            };
        }
        out
    }
    /// Plano detalhado, um passo por linha.
    pub fn explain(&self, depth: usize) -> String {
        let line = match self {
            Plan::Dual | Plan::Empty => return String::new(),
            Plan::Scan { access, rel, alias, .. } => {
                let n = if rel.name == *alias { format!("\"{alias}\"") } else { format!("\"{}\" as \"{alias}\"", rel.name) };
                match access {
                    Access::Full => format!("Table {n} Full Scan"),
                    Access::DbKey(_) => format!("Table {n} Access By ID\n{}-> DBKEY", "    ".repeat(depth + 1)),
                    Access::Index { name, order: Some(_), .. } => format!("Table {n} Access By ID\n{}-> Index \"{name}\" Range Scan", "    ".repeat(depth + 1)),
                    Access::Index { name, .. } => {
                        let p = "    ".repeat(depth + 1);
                        format!("Table {n} Access By ID\n{p}-> Bitmap\n{p}    -> Index \"{name}\" Range Scan")
                    }
                }
            }
            Plan::Sys { alias, .. } => format!("Table \"{alias}\" Full Scan"),
            Plan::Proc { alias, .. } => format!("Procedure \"{alias}\" Scan"),
            Plan::Loop(..) => "Nested Loop Join (inner)".into(),
            Plan::Left(..) => "Nested Loop Join (outer)".into(),
            Plan::Full(..) => "Full Outer Join".into(),
            Plan::Hash { .. } => "Hash Join (inner)".into(),
            Plan::Sort { .. } => "Sort".into(),
            Plan::Distinct { .. } => "Unique Sort".into(),
            Plan::Agg { .. } => "Aggregate".into(),
            Plan::Concat(..) => "Union".into(),
            Plan::Limit { .. } => "First N Records".into(),
            Plan::Recursive { .. } => "Recursion".into(),
            Plan::RecRef { alias, .. } => format!("Recursive Reference \"{alias}\""),
            Plan::Filter { .. } => "Filter".into(),
            _ => return self.children().iter().map(|c| c.explain(depth)).collect(),
        };
        let mut o = format!("{}-> {line}\n", "    ".repeat(depth));
        for c in self.children() {
            o.push_str(&c.explain(depth + 1));
        }
        o
    }
}
