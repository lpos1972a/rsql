//! Geração do código intermediário (BLR) do Firebird a partir da árvore sintática do RSQL.
//!
//! Serve às cópias `.fbk`: o Firebird guarda procedures, gatilhos, visões e expressões também
//! compilados, e o `gbak` os restaura como estão. O código segue o que o DSQL do Firebird 5
//! gera para o mesmo texto. O que não tem tradução devolve erro, e o objeto vai no script.

use crate::ast::*;
use crate::catalog::*;
use crate::charset;
use crate::compile::{Sig, has_agg, has_window, number, ordinal, refers_to, unify, Col, Compiler, ItemC};
use crate::error::*;
use crate::exec::Att;
use crate::extfile;
use crate::plan::Expr;
use crate::psql::{param_of, sig_of};
use crate::value::*;
use std::collections::HashMap;
use std::sync::Arc;

type Bytes = Vec<u8>;

const VERSION5: u8 = 5;
const EOC: u8 = 76;
const END: u8 = 255;
const ASSIGNMENT: u8 = 1;
const BEGIN: u8 = 2;
const DECLARE: u8 = 3;
const MESSAGE: u8 = 4;
const ERASE: u8 = 5;
const FOR: u8 = 7;
const IF: u8 = 8;
const LOOP: u8 = 9;
const MODIFY: u8 = 10;
const RECEIVE: u8 = 12;
const SEND: u8 = 14;
const STORE: u8 = 15;
const LABEL: u8 = 17;
const LEAVE: u8 = 18;
const STORE2: u8 = 19;
const POST: u8 = 20;
const LITERAL: u8 = 21;
const DBKEY: u8 = 22;
const FIELD: u8 = 23;
const FID: u8 = 24;
const PARAMETER: u8 = 25;
const VARIABLE: u8 = 26;
const ADD: u8 = 34;
const SUBTRACT: u8 = 35;
const MULTIPLY: u8 = 36;
const DIVIDE: u8 = 37;
const NEGATE: u8 = 38;
const CONCATENATE: u8 = 39;
const SUBSTRING: u8 = 40;
const PARAMETER2: u8 = 41;
const VIA: u8 = 43;
const USER_NAME: u8 = 44;
const NULL: u8 = 45;
const EQUIV: u8 = 46;
const EQL: u8 = 47;
const NEQ: u8 = 48;
const GTR: u8 = 49;
const GEQ: u8 = 50;
const LSS: u8 = 51;
const LEQ: u8 = 52;
const CONTAINING: u8 = 53;
const STARTING: u8 = 55;
const BETWEEN: u8 = 56;
const OR: u8 = 57;
const AND: u8 = 58;
const NOT: u8 = 59;
const ANY: u8 = 60;
const MISSING: u8 = 61;
const UNIQUE: u8 = 62;
const LIKE: u8 = 63;
const IN_LIST: u8 = 64;
const RSE: u8 = 67;
const FIRST: u8 = 68;
const PROJECT: u8 = 69;
const SORT: u8 = 70;
const BOOLEAN: u8 = 71;
const ASCENDING: u8 = 72;
const DESCENDING: u8 = 73;
const RELATION: u8 = 74;
const UNION: u8 = 76;
const MAP: u8 = 77;
const GROUP_BY: u8 = 78;
const AGGREGATE: u8 = 79;
const JOIN_TYPE: u8 = 80;
const AGG_COUNT: u8 = 83;
const AGG_MAX: u8 = 84;
const AGG_MIN: u8 = 85;
const AGG_TOTAL: u8 = 86;
const AGG_AVERAGE: u8 = 87;
const AGG_COUNT2: u8 = 93;
const AGG_COUNT_DISTINCT: u8 = 94;
const AGG_TOTAL_DISTINCT: u8 = 95;
const AGG_AVERAGE_DISTINCT: u8 = 96;
const FUNCTION: u8 = 100;
const GEN_ID: u8 = 101;
const UPCASE: u8 = 103;
const VALUE_IF: u8 = 105;
const ANSI_LIKE: u8 = 108;
const SCROLLABLE: u8 = 109;
const LATERAL_RSE: u8 = 110;
const RS_STREAM: u8 = 119;
const EXEC_PROC: u8 = 120;
const PROCEDURE: u8 = 124;
const SINGULAR: u8 = 127;
const ABORT: u8 = 128;
const BLOCK: u8 = 129;
const ERROR_HANDLER: u8 = 130;
const CAST: u8 = 131;
const PROCEDURE2: u8 = 133;
const START_SAVEPOINT: u8 = 134;
const END_SAVEPOINT: u8 = 135;
const RELATION2: u8 = 146;
const ANSI_ANY: u8 = 151;
const STALL: u8 = 155;
const ANSI_ALL: u8 = 158;
const EXTRACT: u8 = 159;
const CURRENT_DATE: u8 = 160;
const CURRENT_TIMESTAMP: u8 = 161;
const CURRENT_TIME: u8 = 162;
const POST_ARG: u8 = 163;
const EXEC_INTO: u8 = 164;
const DCL_CURSOR: u8 = 166;
const CURSOR_STMT: u8 = 167;
const CURRENT_TIMESTAMP2: u8 = 168;
const CURRENT_TIME2: u8 = 169;
const AGG_LIST: u8 = 170;
const AGG_LIST_DISTINCT: u8 = 171;
const MODIFY2: u8 = 172;
const CURRENT_ROLE: u8 = 174;
const SKIP: u8 = 175;
const EXEC_SQL: u8 = 176;
const INTERNAL_INFO: u8 = 177;
const NULLSFIRST: u8 = 178;
const WRITELOCK: u8 = 179;
const NULLSLAST: u8 = 180;
const LOWCASE: u8 = 181;
const STRLEN: u8 = 182;
const TRIM: u8 = 183;
const INIT_VARIABLE: u8 = 184;
const RECURSE: u8 = 185;
const SYS_FUNCTION: u8 = 186;
const AUTO_TRANS: u8 = 187;
const SIMILAR: u8 = 188;
const EXEC_STMT: u8 = 189;
const DERIVED_EXPR: u8 = 191;
const PROCEDURE3: u8 = 192;
const EXEC_PROC2: u8 = 193;
const FUNCTION2: u8 = 194;
const WINDOW: u8 = 195;
const PARTITION_BY: u8 = 196;
const CONTINUE_LOOP: u8 = 197;
const PROCEDURE4: u8 = 198;
const AGG_FUNCTION: u8 = 199;
const SUBSTRING_SIMILAR: u8 = 200;
const BOOL_AS_VALUE: u8 = 201;
const COALESCE: u8 = 202;
const DECODE: u8 = 203;
const EXEC_SUBPROC: u8 = 204;
const SUBPROC_DECL: u8 = 205;
const SUBPROC: u8 = 206;
const SUBFUNC_DECL: u8 = 207;
const SUBFUNC: u8 = 208;
const RECORD_VERSION2: u8 = 209;
const GEN_ID2: u8 = 210;
const WINDOW_WIN: u8 = 211;
const DEFAULT: u8 = 212;
const STORE3: u8 = 213;
const LOCAL_TIMESTAMP: u8 = 214;
const LOCAL_TIME: u8 = 215;
const AT: u8 = 216;
const MARKS: u8 = 217;
const OUTER_MAP: u8 = 221;
const SKIP_LOCKED: u8 = 223;

const T_SHORT: u8 = 7;
const T_LONG: u8 = 8;
const T_DOUBLE: u8 = 27;
const T_DEC128: u8 = 25;
const T_INT128: u8 = 26;
const T_TEXT2: u8 = 15;
const T_DOMAIN: u8 = 18;
const T_NOT_NULLABLE: u8 = 20;
const T_COLUMN: u8 = 21;
const T_BOOL: u8 = 23;

fn no(what: impl Into<String>) -> Error {
    gds("random").s(what.into())
}
fn w(n: usize) -> Res<[u8; 2]> {
    u16::try_from(n).map(u16::to_le_bytes).map_err(|_| no("object too large for compiled code"))
}
fn b1(n: usize) -> Res<u8> {
    u8::try_from(n).map_err(|_| no("object too large for compiled code"))
}
fn put_name(o: &mut Bytes, n: &str) -> Res<()> {
    o.push(b1(n.len())?);
    o.extend(n.as_bytes());
    Ok(())
}
fn long(v: i32) -> Bytes {
    let mut o = vec![LITERAL, T_LONG, 0];
    o.extend(v.to_le_bytes());
    o
}
fn text(cs: u8, coll: u8, b: &[u8]) -> Res<Bytes> {
    let mut o = vec![LITERAL, T_TEXT2, cs, coll];
    o.extend(w(b.len())?);
    o.extend(b);
    Ok(o)
}
fn info(k: i32) -> Bytes {
    let mut o = vec![INTERNAL_INFO];
    o.extend(long(k));
    o
}
fn info_is(k: i32, v: i32) -> Bytes {
    [vec![EQL], info(k), long(v)].concat()
}
fn field(ctx: u8, n: &str) -> Res<Bytes> {
    let mut o = vec![FIELD, ctx];
    put_name(&mut o, n)?;
    Ok(o)
}
fn fid(ctx: u8, i: usize) -> Res<Bytes> {
    Ok([&[FID, ctx][..], &w(i)?].concat())
}
fn relation(n: &str, ctx: u8) -> Res<Bytes> {
    let mut o = vec![RELATION];
    put_name(&mut o, n)?;
    o.push(ctx);
    Ok(o)
}
fn assign(v: &[u8], to: &[u8]) -> Bytes {
    [&[ASSIGNMENT], v, to].concat()
}
/// Liga condições com `op`, da esquerda para a direita.
fn chain(op: u8, v: Vec<Bytes>) -> Bytes {
    v.into_iter().reduce(|a, b| [vec![op], a, b].concat()).unwrap_or_default()
}
/// Uma coluna sem cálculo dispensa a marca de expressão derivada.
fn plain(b: &[u8]) -> bool {
    matches!(b.first(), Some(&(FIELD | FID)))
}
fn derived(b: Bytes, ctxs: &[u8]) -> Res<Bytes> {
    if plain(&b) {
        return Ok(b);
    }
    Ok([&[DERIVED_EXPR, b1(ctxs.len())?], ctxs, &b].concat())
}
fn is_pred(e: &Ex) -> bool {
    match e {
        Ex::Not(_) | Ex::IsNull(_) | Ex::Between(..) | Ex::Like(..) | Ex::Similar(..) | Ex::Containing(..) | Ex::Starting(..) | Ex::In(..) | Ex::InSub(..) | Ex::Exists(_) | Ex::Singular(_) | Ex::Quant(..) => true,
        Ex::Bin(op, ..) => !matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Concat),
        Ex::Call(None, n, _) => matches!(n.as_str(), "INSERTING" | "UPDATING" | "DELETING" | "RESETTING"),
        _ => false,
    }
}
/// Pares de códigos de comparação opostos.
fn opposite(op: u8) -> u8 {
    match op {
        EQL => NEQ,
        NEQ => EQL,
        GTR => LEQ,
        LEQ => GTR,
        LSS => GEQ,
        _ => LSS,
    }
}
fn cmp(op: BinOp) -> u8 {
    match op {
        BinOp::Ne => NEQ,
        BinOp::Lt => LSS,
        BinOp::Le => LEQ,
        BinOp::Gt => GTR,
        BinOp::Ge => GEQ,
        BinOp::Same => EQUIV,
        _ => EQL,
    }
}

/// Número de uma parte de data, em EXTRACT e nas funções de data.
fn part(p: &str) -> Option<u8> {
    const P: [&str; 14] = ["YEAR", "MONTH", "DAY", "HOUR", "MINUTE", "SECOND", "WEEKDAY", "YEARDAY", "MILLISECOND", "WEEK", "TIMEZONE_HOUR", "TIMEZONE_MINUTE", "TIMEZONE_NAME", "QUARTER"];
    P.iter().position(|x| *x == p).map(|i| i as u8)
}

#[derive(Clone)]
struct SCol {
    name: String,
    val: Bytes,
    desc: Desc,
    hidden: bool,
}
#[derive(Clone)]
struct SItem {
    alias: String,
    /// Contexto, quando o item é uma tabela.
    ctx: Option<u8>,
    cols: Vec<SCol>,
    qualified: bool,
}
/// Coluna unida por USING ou NATURAL: os valores de cada lado.
struct Merged {
    name: String,
    parts: Vec<Bytes>,
    desc: Desc,
}
#[derive(Clone)]
struct Agged {
    ctx: u8,
    vals: Vec<Bytes>,
    active: bool,
}
impl Agged {
    fn map(&mut self, v: Bytes) -> Res<Bytes> {
        let i = self.vals.iter().position(|x| *x == v).unwrap_or_else(|| {
            self.vals.push(v);
            self.vals.len() - 1
        });
        fid(self.ctx, i)
    }
}
struct Part {
    win: Window,
    maps: Agged,
}
#[derive(Default)]
struct Scope {
    items: Vec<SItem>,
    merged: Vec<Merged>,
    agg: Option<Agged>,
    /// Partições de janela; `None` fora da lista de saída e de ORDER BY.
    win: Option<Vec<Part>>,
    named: Vec<(String, Window)>,
}

struct Tail<'q> {
    order: &'q [OrderItem],
    skip: Option<&'q Ex>,
    first: Option<&'q Ex>,
    rows_to: Option<&'q (Ex, Ex)>,
    lock: bool,
    skip_locked: bool,
}
const NONE: Tail = Tail { order: &[], skip: None, first: None, rows_to: None, lock: false, skip_locked: false };
impl Tail<'_> {
    fn is_empty(&self) -> bool {
        self.order.is_empty() && self.skip.is_none() && self.first.is_none() && self.rows_to.is_none()
    }
}

#[derive(Clone)]
struct Cte {
    def: crate::ast::Cte,
    recursive: bool,
    /// Durante a compilação dos membros recursivos: contexto e colunas.
    active: Option<(u8, Vec<(String, Desc)>)>,
}

/// Uma consulta compilada.
struct Sel {
    rse: Bytes,
    cols: Vec<SCol>,
    /// Contextos que ela oferece a quem a usa.
    ctxs: Vec<u8>,
    /// Tabela única, atualizável por cursor.
    target: Option<(u8, String)>,
    updatable: bool,
}

/// Tabela ou procedure citada por uma visão.
pub struct Source {
    pub name: String,
    pub ctx: u8,
    pub alias: String,
    /// 0 tabela, 1 visão, 2 procedure.
    pub kind: i64,
    pub package: Option<String>,
}
pub struct ViewField {
    /// Valor, quando a coluna não é só uma coluna de tabela.
    pub blr: Option<Bytes>,
    /// Contexto, tabela e coluna de origem.
    pub base: Option<(u8, String, String)>,
}
pub struct View {
    pub blr: Bytes,
    pub fields: Vec<ViewField>,
    pub sources: Vec<Source>,
    pub updatable: bool,
    /// Gatilhos de WITH CHECK OPTION: antes de UPDATE e antes de INSERT.
    pub check: Option<(Bytes, Bytes)>,
}
/// Código de uma rotina e a ligação dele com linhas e nomes de variáveis.
pub struct Routine5 {
    pub blr: Bytes,
    pub debug: Bytes,
}

#[derive(Clone, Copy)]
enum Slot {
    Var(usize),
    /// Mensagem e posição do valor; o indicador de nulo vem a seguir.
    Msg(u8, usize),
}
impl Slot {
    fn bytes(self) -> Res<Bytes> {
        Ok(match self {
            Slot::Var(n) => [&[VARIABLE][..], &w(n)?].concat(),
            Slot::Msg(m, i) => [&[PARAMETER2, m][..], &w(i)?, &w(i + 1)?].concat(),
        })
    }
}
#[derive(Clone)]
struct Cursor {
    num: Option<usize>,
    scroll: bool,
    item: SItem,
    target: Option<(u8, String)>,
}
/// Estado de uma rotina PSQL.
#[derive(Default)]
struct Psql {
    o: Bytes,
    vars: HashMap<String, (Slot, Desc)>,
    outer: HashMap<String, (Slot, Desc)>,
    /// Ligações com as variáveis da rotina externa.
    map: Bytes,
    outer_msg: bool,
    nvars: usize,
    outs: usize,
    func: bool,
    labels: Vec<Option<String>>,
    guards: usize,
    cursors: HashMap<String, Cursor>,
    ncursors: usize,
    lines: Vec<(u32, u32, usize)>,
    names: Vec<(usize, String)>,
}

pub struct Gen<'a> {
    c: Compiler<'a>,
    cat: Arc<Catalog>,
    /// Número no Firebird das collations criadas no banco.
    colls: &'a HashMap<u16, i64>,
    scopes: Vec<Scope>,
    ctes: Vec<Cte>,
    ctx: usize,
    prefix: Vec<String>,
    sources: Vec<Source>,
    p: Psql,
    /// Condições de junções com a parte recursiva, que passam ao WHERE.
    loose: Vec<Bytes>,
}

impl<'a> Gen<'a> {
    pub fn new(att: &'a Att, cat: &Arc<Catalog>, src: &'a str, colls: &'a HashMap<u16, i64>) -> Res<Self> {
        // O parser não guarda estas cláusulas, e perdê-las mudaria o plano sem aviso.
        if let Ok(t) = crate::lexer::lex(src) {
            if t.iter().any(|t| matches!(&t.tok, crate::lexer::Tok::Id(n, false) if n == "PLAN" || n == "OPTIMIZE")) {
                return Err(no("explicit plan"));
            }
        }
        let mut c = Compiler::new(att, cat.clone(), src).stored();
        c.check = false;
        Ok(Gen { c, cat: cat.clone(), colls, scopes: vec![], ctes: vec![], ctx: 0, prefix: vec![], sources: vec![], p: Psql::default(), loose: vec![] })
    }

    // ------------------------------------------------------------ tipos

    fn ttype(&self, d: &Desc) -> [u8; 2] {
        let coll = if d.is_text() { self.colls.get(&d.coll.id).copied().unwrap_or(d.coll.id as i64) as u8 } else { 0 };
        [d.cs, coll]
    }
    fn ty(&self, d: &Desc) -> Res<Bytes> {
        let s = d.scale as u8;
        Ok(match d.ty {
            Ty::Short => vec![T_SHORT, s],
            Ty::Long => vec![T_LONG, s],
            Ty::Int64 => vec![16, s],
            Ty::Int128 => vec![T_INT128, s],
            Ty::Float => vec![10],
            Ty::Double => vec![T_DOUBLE],
            Ty::Dec16 => vec![24],
            Ty::Dec34 => vec![T_DEC128],
            Ty::Bool => vec![T_BOOL],
            Ty::Date => vec![12],
            Ty::Time => vec![13],
            Ty::Timestamp => vec![35],
            Ty::TimeTz => vec![28],
            Ty::TimestampTz => vec![29],
            Ty::Text(_) => [&[T_TEXT2][..], &self.ttype(d), &w(d.byte_len() as usize)?].concat(),
            Ty::Varying(_) => [&[38][..], &self.ttype(d), &w(d.byte_len() as usize)?].concat(),
            Ty::Blob(sub) => [&[17][..], &sub.to_le_bytes(), &self.ttype(d)].concat(),
            Ty::Null => vec![T_TEXT2, 0, 0, 1, 0],
            Ty::Array(_) => return Err(no("array")),
        })
    }
    fn cast(&self, d: &Desc, v: &[u8]) -> Res<Bytes> {
        Ok([&[CAST][..], &self.ty(d)?, v].concat())
    }
    /// Tipo declarado, que pode citar um domínio ou uma coluna.
    fn param_ty(&self, p: &Param) -> Res<Bytes> {
        let mut o = vec![];
        let dom = p.domain.as_ref().and_then(|n| self.cat.domains.get(n));
        if p.not_null && !dom.is_some_and(|d| d.not_null) {
            o.push(T_NOT_NULLABLE);
        }
        let same = |d: &Desc| d.coll.id == p.desc.coll.id;
        match (&p.like, dom) {
            (Like::Column(t, n), _) => {
                let f = self.c.relation(t).and_then(|r| r.field(n).cloned()).ok_or_else(|| no(format!("column {t}.{n}")))?;
                if !same(&f.desc) {
                    return Err(no("COLLATE with TYPE OF COLUMN"));
                }
                o.extend([T_COLUMN, 0]);
                put_name(&mut o, t)?;
                put_name(&mut o, n)?;
            }
            (Like::Domain(n), _) => {
                if !self.cat.domains.get(n).is_some_and(|d| same(&d.desc)) {
                    return Err(no("COLLATE with a domain"));
                }
                o.extend([T_DOMAIN, 0]);
                put_name(&mut o, n)?;
            }
            (_, Some(d)) => {
                if !same(&d.desc) {
                    return Err(no("COLLATE with a domain"));
                }
                o.extend([T_DOMAIN, 1]);
                put_name(&mut o, &d.name)?;
            }
            _ => o.extend(self.ty(&p.desc)?),
        }
        Ok(o)
    }

    fn col(name: String, desc: Desc) -> Col {
        Col { name, expr: Expr::Const(Value::Null), desc, base: String::new(), hidden: false, origin: None }
    }
    fn holder(cols: Vec<(String, Desc)>) -> Vec<ItemC> {
        vec![ItemC { alias: String::new(), rel: String::new(), owner: String::new(), cols: cols.into_iter().map(|(n, d)| Self::col(n, d)).collect(), slot: None, qualified: false }]
    }
    /// Tipo de uma expressão. O que depende do escopo vira uma coluna fictícia, e o resto
    /// segue as regras do compilador.
    fn desc(&mut self, e: &Ex) -> Res<Desc> {
        if is_pred(e) {
            return Ok(Desc::new(Ty::Bool));
        }
        // Tipos de subconsultas passam pelo gerador; o que ele anotar é desfeito.
        let (ctx, nsrc) = (self.ctx, self.sources.len());
        let marks: Vec<_> = self.scopes.iter().map(|s| (s.agg.as_ref().map(|a| a.vals.len()), s.win.as_ref().map(|w| w.iter().map(|p| p.maps.vals.len()).collect::<Vec<_>>()))).collect();
        let mut cols = vec![];
        let r = self.hollow(e, &mut cols);
        self.ctx = ctx;
        self.sources.truncate(nsrc);
        for (s, (a, w)) in self.scopes.iter_mut().zip(marks) {
            if let (Some(x), Some(n)) = (&mut s.agg, a) {
                x.vals.truncate(n);
            }
            if let (Some(x), Some(v)) = (&mut s.win, w) {
                x.truncate(v.len());
                x.iter_mut().zip(v).for_each(|(p, n)| p.maps.vals.truncate(n));
            }
        }
        let e = r?;
        self.c.with_items(Self::holder(cols), |c| Ok(c.scalar(&e)?.1))
    }
    fn hollow(&mut self, e: &Ex, cols: &mut Vec<(String, Desc)>) -> Res<Ex> {
        let mut put = |d: Desc| {
            let n = format!("\u{1}{}", cols.len());
            cols.push((n.clone(), d));
            Ok(Ex::Name(vec![n]))
        };
        if is_pred(e) {
            return Ok(Ex::Bool(true));
        }
        Ok(match e {
            Ex::Name(n) => return put(self.lookup(n)?.2),
            Ex::Var(n) => return put(self.var(n)?.1),
            Ex::Sub(q) => {
                let d = self.query(q)?.cols.first().map_or(Desc::new(Ty::Null), |c| c.desc);
                return put(d);
            }
            Ex::Agg(a) => {
                let mut b = Agg { args: vec![], filter: None, over: None, ..(**a).clone() };
                let mut inner = vec![];
                for x in &a.args {
                    b.args.push(self.hollow(x, &mut inner)?);
                }
                let d = self.c.with_items(Self::holder(inner), |c| c.agg_desc(&b))?;
                return put(d);
            }
            Ex::Elem(..) | Ex::Param(_) => return Err(no("array element")),
            Ex::Neg(a) => Ex::Neg(Box::new(self.hollow(a, cols)?)),
            Ex::Bin(op, a, b) => Ex::Bin(*op, Box::new(self.hollow(a, cols)?), Box::new(self.hollow(b, cols)?)),
            Ex::Case(_, v, els) => {
                let mut o = vec![];
                for (_, x) in v {
                    o.push((Ex::Bool(true), self.hollow(x, cols)?));
                }
                let els = match els {
                    Some(x) => Some(Box::new(self.hollow(x, cols)?)),
                    None => None,
                };
                Ex::Case(None, o, els)
            }
            Ex::Cast(_, t) => Ex::Cast(Box::new(Ex::Null), t.clone()),
            Ex::Call(p, n, a) => {
                let mut o = vec![];
                for x in a {
                    o.push(self.hollow(x, cols)?);
                }
                Ex::Call(p.clone(), n.clone(), o)
            }
            Ex::Collate(a, n) => Ex::Collate(Box::new(self.hollow(a, cols)?), n.clone()),
            Ex::AtZone(a, _) => Ex::AtZone(Box::new(self.hollow(a, cols)?), None),
            Ex::GenId(g, _) => Ex::GenId(g.clone(), Box::new(Ex::Null)),
            e => e.clone(),
        })
    }

    // ------------------------------------------------------------ nomes

    fn new_ctx(&mut self) -> Res<u8> {
        self.ctx += 1;
        b1(self.ctx - 1)
    }
    /// Escopo, valor e tipo de um nome.
    fn lookup(&mut self, n: &[String]) -> Res<(Option<usize>, Bytes, Desc)> {
        let (name, qual) = match n {
            [a] => (a, None),
            [q, a] => (a, Some(q)),
            _ => return Err(no("name")),
        };
        for si in (0..self.scopes.len()).rev() {
            let s = &self.scopes[si];
            if qual.is_none() {
                if let Some(m) = s.merged.iter().find(|m| m.name == *name) {
                    let v = [vec![COALESCE, b1(m.parts.len())?], m.parts.concat()].concat();
                    let d = m.desc;
                    return Ok((Some(si), self.cast(&d, &v)?, d));
                }
            }
            for i in &s.items {
                if qual.map_or(i.qualified, |q| i.alias != *q) {
                    continue;
                }
                if let (Some(c), "RDB$DB_KEY") = (i.ctx, name.as_str()) {
                    return Ok((Some(si), vec![DBKEY, c], Desc::chars(8, charset::OCTETS)));
                }
                if let (Some(c), "RDB$RECORD_VERSION") = (i.ctx, name.as_str()) {
                    return Ok((Some(si), vec![RECORD_VERSION2, c], Desc::new(Ty::Int64)));
                }
                if let Some(c) = i.cols.iter().find(|c| c.name == *name && (qual.is_some() || !c.hidden)) {
                    return Ok((Some(si), c.val.clone(), c.desc));
                }
            }
        }
        if n.len() == 1 {
            let (v, d) = self.var(name)?;
            return Ok((None, v, d));
        }
        Err(no(format!("name {}", n.join("."))))
    }
    /// Nome já com a passagem pelos mapas de agregação e de janela do seu escopo.
    fn name(&mut self, n: &[String]) -> Res<Bytes> {
        let (si, v, _) = self.lookup(n)?;
        si.map_or(Ok(v.clone()), |i| self.through(i, v))
    }
    fn through(&mut self, si: usize, mut v: Bytes) -> Res<Bytes> {
        if let Some(a) = self.scopes[si].agg.as_mut().filter(|a| a.active) {
            v = a.map(v)?;
        }
        if self.scopes[si].win.is_some() {
            v = self.in_window(si, &Window::default(), v)?;
        }
        Ok(v)
    }
    fn in_window(&mut self, si: usize, win: &Window, v: Bytes) -> Res<Bytes> {
        let at = self.scopes[si].win.as_ref().and_then(|p| p.iter().position(|p| p.win == *win));
        let at = match at {
            Some(i) => i,
            None => {
                let ctx = self.new_ctx()?;
                let v = self.scopes[si].win.get_or_insert_with(Vec::new);
                v.push(Part { win: win.clone(), maps: Agged { ctx, vals: vec![], active: true } });
                v.len() - 1
            }
        };
        match &mut self.scopes[si].win {
            Some(p) => p[at].maps.map(v),
            None => Err(no("window")),
        }
    }
    fn var(&mut self, n: &str) -> Res<(Bytes, Desc)> {
        if let Some((s, d)) = self.p.vars.get(n) {
            return Ok((s.bytes()?, *d));
        }
        let Some((s, d)) = self.p.outer.get(n).copied() else { return Err(no(format!("name {n}"))) };
        let s = match s {
            Slot::Var(k) => {
                let mine = self.p.nvars;
                self.p.nvars += 1;
                self.p.map.push(2);
                self.p.map.extend([w(k)?, w(mine)?].concat());
                self.p.vars.insert(n.into(), (Slot::Var(mine), d));
                Slot::Var(mine)
            }
            Slot::Msg(m, i) => {
                if !self.p.outer_msg {
                    self.p.outer_msg = true;
                    self.p.map.push(1);
                    self.p.map.extend([w(m as usize)?, w(2)?].concat());
                }
                Slot::Msg(2, i)
            }
        };
        Ok((s.bytes()?, d))
    }

    // ------------------------------------------------------------ expressões

    fn literal(&self, v: &Value, d: &Desc) -> Res<Bytes> {
        let mut o = vec![LITERAL];
        match v {
            Value::Int(v, s) => {
                let s = *s as u8;
                if let Ok(v) = i32::try_from(*v) {
                    o.extend([T_LONG, s]);
                    o.extend(v.to_le_bytes());
                } else if let Ok(v) = i64::try_from(*v) {
                    o.extend([16, s]);
                    o.extend(v.to_le_bytes());
                } else {
                    return Err(no("literal"));
                }
            }
            v => {
                let t = self.ty(d)?;
                let n = match d.ty {
                    Ty::TimestampTz => 10,
                    Ty::TimeTz => 6,
                    _ => extfile::size(d).0,
                };
                let mut b = vec![0; extfile::size(d).0];
                extfile::put(&mut b, d, v)?;
                o.extend(t);
                o.extend(&b[..n]);
            }
        }
        Ok(o)
    }
    fn num(&self, s: &str) -> Res<Bytes> {
        let (e, d) = number(s)?;
        let Expr::Const(v) = e else { return Err(no("literal")) };
        let kind = match (&v, d.ty) {
            (Value::Int(n, sc), _) if i64::try_from(*n).is_err() => Some(vec![T_INT128, *sc as u8]),
            (_, Ty::Double) if s.parse::<f64>().is_ok_and(f64::is_finite) => Some(vec![T_DOUBLE]),
            (_, Ty::Double | Ty::Dec34) => Some(vec![T_DEC128]),
            _ => None,
        };
        // Os números grandes vão como foram escritos.
        match kind {
            Some(k) if !s.starts_with("0x") && !s.starts_with("0X") => Ok([&[LITERAL][..], &k, &w(s.len())?, s.as_bytes()].concat()),
            Some(_) => Err(no("literal")),
            None => self.literal(&v, &d),
        }
    }
    fn vals(&mut self, v: &[Ex]) -> Res<Bytes> {
        let mut o = vec![];
        for e in v {
            o.extend(self.val(e)?);
        }
        Ok(o)
    }
    fn sys(&mut self, n: &str, args: &[Bytes]) -> Res<Bytes> {
        let mut o = vec![SYS_FUNCTION];
        put_name(&mut o, n)?;
        o.push(b1(args.len())?);
        o.extend(args.concat());
        Ok(o)
    }

    fn val(&mut self, e: &Ex) -> Res<Bytes> {
        if is_pred(e) {
            return Ok([vec![BOOL_AS_VALUE], self.pred(e, false)?].concat());
        }
        Ok(match e {
            Ex::Null => vec![NULL],
            Ex::Num(s) => self.num(s)?,
            Ex::Str(s, cs) => {
                let cs = match cs {
                    Some(n) => charset::by_name(n).ok_or_else(|| no("character set"))?,
                    None => charset::UTF8,
                };
                text(cs, 0, s.as_bytes())?
            }
            Ex::Hex(b, cs) => {
                let cs = match cs {
                    Some(n) => charset::by_name(n).ok_or_else(|| no("character set"))?,
                    None => charset::OCTETS,
                };
                text(cs, 0, b)?
            }
            Ex::Bool(b) => vec![LITERAL, T_BOOL, *b as u8],
            Ex::Date(_) | Ex::Time(_) | Ex::Timestamp(_) => match self.c.scalar(e)? {
                (Expr::Const(v), d) => self.literal(&v, &d)?,
                _ => return Err(no("literal")),
            },
            Ex::Param(_) => return Err(no("parameter")),
            Ex::Name(n) => self.name(n)?,
            Ex::Var(n) => self.var(n)?.0,
            Ex::Elem(..) => return Err(no("array element")),
            Ex::Neg(a) => [vec![NEGATE], self.val(a)?].concat(),
            Ex::Bin(op, a, b) => {
                let k = match op {
                    BinOp::Add => ADD,
                    BinOp::Sub => SUBTRACT,
                    BinOp::Mul => MULTIPLY,
                    BinOp::Div => DIVIDE,
                    _ => CONCATENATE,
                };
                [vec![k], self.val(a)?, self.val(b)?].concat()
            }
            Ex::Sub(q) => {
                let s = self.query(q)?;
                let c = s.cols.first().ok_or_else(|| no("subquery"))?;
                [&[VIA, SINGULAR][..], &s.rse, &c.val, &[NULL]].concat()
            }
            Ex::Case(Some(x), whens, els) => {
                let mut o = [vec![DECODE], self.val(x)?, vec![b1(whens.len())?]].concat();
                for (c, _) in whens {
                    o.extend(self.val(c)?);
                }
                o.push(b1(whens.len() + els.is_some() as usize)?);
                for (_, v) in whens {
                    o.extend(self.val(v)?);
                }
                if let Some(x) = els {
                    o.extend(self.val(x)?);
                }
                o
            }
            Ex::Case(None, whens, els) => {
                let d = self.desc(e)?;
                let mut o = vec![];
                for (c, v) in whens {
                    o.extend(self.cast(&d, &[VALUE_IF])?);
                    o.extend(self.pred(c, false)?);
                    o.extend(self.val(v)?);
                }
                o.extend(match els {
                    Some(x) => self.val(x)?,
                    None => vec![NULL],
                });
                o
            }
            Ex::Cast(a, t) => {
                let v = self.val(a)?;
                let p = param_of(&self.c, &ParamDef { name: String::new(), ty: t.clone(), default: None, bind: None })?;
                let d = self.cat.domains.get(p.domain.as_deref().unwrap_or(""));
                if p.not_null && !d.is_some_and(|d| d.not_null) {
                    return Err(no("CAST to a NOT NULL type"));
                }
                [vec![CAST], self.param_ty(&p)?, v].concat()
            }
            Ex::Collate(a, _) => {
                let d = self.desc(e)?;
                let v = self.val(a)?;
                self.cast(&d, &v)?
            }
            Ex::AtZone(a, z) => {
                let v = self.val(a)?;
                match z {
                    Some(z) => [vec![AT], v, vec![1], self.val(z)?].concat(),
                    None => [vec![AT], v, vec![0]].concat(),
                }
            }
            Ex::NextVal(g) => {
                let mut o = vec![GEN_ID2];
                put_name(&mut o, g)?;
                o
            }
            Ex::GenId(g, n) => {
                let mut o = vec![GEN_ID];
                put_name(&mut o, g)?;
                o.extend(self.val(n)?);
                o
            }
            Ex::Agg(a) => self.agg(a)?,
            Ex::Call(p, n, a) => self.call(p.as_deref(), n, a, e)?,
            _ => return Err(no("expression")),
        })
    }

    fn call(&mut self, pkg: Option<&str>, n: &str, a: &[Ex], e: &Ex) -> Res<Bytes> {
        if pkg.is_none() {
            if let Some(v) = self.builtin(n, a, e)? {
                return Ok(v);
            }
        }
        let v = self.vals(a)?;
        let mut o = vec![];
        if pkg.is_none() && self.c.locals.get(n).is_some_and(|l| l.0) {
            o.push(SUBFUNC);
        } else {
            match self.owner(pkg, n, true) {
                Some(p) => {
                    o.push(FUNCTION2);
                    put_name(&mut o, &p)?;
                }
                None => o.push(FUNCTION),
            }
        }
        put_name(&mut o, n)?;
        o.push(b1(a.len())?);
        o.extend(v);
        Ok(o)
    }
    /// Pacote de uma rotina. Dentro de um pacote, os nomes simples valem primeiro nele.
    fn owner(&self, pkg: Option<&str>, n: &str, func: bool) -> Option<String> {
        if let Some(p) = pkg {
            return Some(p.into());
        }
        let Some((ObjKind::Package, p)) = &self.c.grantee else { return None };
        let m = if func { &self.cat.functions } else { &self.cat.procedures };
        m.contains_key(&format!("{p}.{n}")).then(|| p.clone())
    }

    fn builtin(&mut self, n: &str, a: &[Ex], e: &Ex) -> Res<Option<Bytes>> {
        let prec = |d: u8| match a.first() {
            Some(Ex::Num(s)) => s.parse().unwrap_or(d),
            _ => d,
        };
        let word = |e: &Ex| if let Ex::Str(s, _) = e { s.clone() } else { String::new() };
        let ascii = |s: &str| text(charset::ASCII, 0, s.as_bytes());
        let when = |s: &str| part(s).map(|p| long(p as i32)).ok_or_else(|| no(format!("date part {s}")));
        Ok(Some(match (n, a) {
            ("CURRENT_DATE", _) => vec![CURRENT_DATE],
            ("CURRENT_TIME", []) => vec![CURRENT_TIME],
            ("CURRENT_TIME", _) => vec![CURRENT_TIME2, prec(0)],
            ("CURRENT_TIMESTAMP", []) => vec![CURRENT_TIMESTAMP],
            ("CURRENT_TIMESTAMP", _) => vec![CURRENT_TIMESTAMP2, prec(3)],
            ("LOCALTIME", _) => vec![LOCAL_TIME, prec(0)],
            ("LOCALTIMESTAMP", _) => vec![LOCAL_TIMESTAMP, prec(3)],
            ("CURRENT_USER" | "USER", []) => vec![USER_NAME],
            ("CURRENT_ROLE", []) => vec![CURRENT_ROLE],
            ("CURRENT_CONNECTION", []) => info(1),
            ("CURRENT_TRANSACTION", []) => info(2),
            ("GDSCODE", []) => info(3),
            ("SQLCODE", []) => info(4),
            ("ROW_COUNT", []) => info(5),
            ("SQLSTATE", []) => info(7),
            ("RDB$ERROR", [x]) => info(match word(x).as_str() {
                "GDSCODE" => 3,
                "SQLCODE" => 4,
                "SQLSTATE" => 7,
                "EXCEPTION" => 8,
                "MESSAGE" => 9,
                _ => return Err(no("RDB$ERROR")),
            }),
            ("COALESCE", [_, _, ..]) => {
                let d = self.desc(e)?;
                let v = [vec![COALESCE, b1(a.len())?], self.vals(a)?].concat();
                self.cast(&d, &v)?
            }
            ("NULLIF", [x, y]) => {
                let d = self.desc(e)?;
                let (p, q) = (self.val(x)?, self.val(y)?);
                self.cast(&d, &[&[VALUE_IF, EQL][..], &p, &q, &[NULL], &p].concat())?
            }
            ("IIF", [c, x, y]) => self.val(&Ex::Case(None, vec![(c.clone(), x.clone())], Some(Box::new(y.clone()))))?,
            ("DECODE", [x, rest @ ..]) if rest.len() >= 2 => {
                let whens = rest.chunks_exact(2).map(|p| (p[0].clone(), p[1].clone())).collect();
                let els = if rest.len() % 2 == 1 { rest.last().map(|x| Box::new(x.clone())) } else { None };
                self.val(&Ex::Case(Some(Box::new(x.clone())), whens, els))?
            }
            _ if self.c.locals.get(n).is_some_and(|l| l.0) => return Ok(None),
            ("UPPER", [x]) => [vec![UPCASE], self.val(x)?].concat(),
            ("LOWER", [x]) => [vec![LOWCASE], self.val(x)?].concat(),
            ("BIT_LENGTH", [x]) => [vec![STRLEN, 0], self.val(x)?].concat(),
            ("CHAR_LENGTH" | "CHARACTER_LENGTH", [x]) => [vec![STRLEN, 1], self.val(x)?].concat(),
            ("OCTET_LENGTH", [x]) => [vec![STRLEN, 2], self.val(x)?].concat(),
            ("TRIM", [side, rest @ ..]) => {
                let side = match word(side).as_str() {
                    "LEADING" => 1,
                    "TRAILING" => 2,
                    _ => 0,
                };
                match rest {
                    [x] => [vec![TRIM, side, 0], self.val(x)?].concat(),
                    [x, what] => [vec![TRIM, side, 1], self.val(what)?, self.val(x)?].concat(),
                    _ => return Err(no("TRIM")),
                }
            }
            ("SUBSTRING", [x, from, rest @ ..]) => {
                let n = match rest.first() {
                    Some(n) => self.val(n)?,
                    None => long(i32::MAX),
                };
                [vec![SUBSTRING], self.val(x)?, vec![SUBTRACT], self.val(from)?, long(1), n].concat()
            }
            ("SUBSTRING_SIMILAR", _) => [vec![SUBSTRING_SIMILAR], self.vals(a)?].concat(),
            ("EXTRACT", [p, x]) => {
                let p = word(p);
                [vec![EXTRACT, part(&p).ok_or_else(|| no(format!("EXTRACT({p})")))?], self.val(x)?].concat()
            }
            ("DATEADD", [p, k, x]) => {
                let v = [self.val(k)?, when(&word(p))?, self.val(x)?];
                self.sys(n, &v)?
            }
            ("DATEDIFF" | "FIRST_DAY" | "LAST_DAY", [p, rest @ ..]) => {
                let mut v = vec![when(&word(p))?];
                for x in rest {
                    v.push(self.val(x)?);
                }
                self.sys(n, &v)?
            }
            ("HASH" | "CRYPT_HASH", [x, alg]) => {
                let v = [self.val(x)?, ascii(&word(alg))?];
                self.sys(n, &v)?
            }
            ("ENCRYPT" | "DECRYPT", [x, alg, mode, key, iv, order, ctr]) => {
                let v = [self.val(x)?, ascii(&word(alg))?, ascii(&word(mode))?, self.val(key)?, self.optional(iv)?, ascii(&word(order))?, self.optional(ctr)?];
                self.sys(n, &v)?
            }
            ("RSA_ENCRYPT" | "RSA_DECRYPT" | "RSA_SIGN_HASH" | "RSA_VERIFY_HASH", [x, key, extra, hash, pad, sig @ ..]) => {
                let hash = ascii(&word(hash))?;
                let pad = long(!word(pad).is_empty() as i32);
                let v = match sig {
                    [s] => vec![self.val(x)?, self.val(s)?, self.val(key)?, hash, self.optional(extra)?, pad],
                    _ if n == "RSA_SIGN_HASH" => vec![self.val(x)?, self.val(key)?, hash, self.optional(extra)?, pad],
                    _ => vec![self.val(x)?, self.val(key)?, self.optional(extra)?, hash, pad],
                };
                self.sys(n, &v)?
            }
            _ => {
                if crate::funcs::lookup(crate::funcs::canonical(n)).is_none() {
                    return Ok(None);
                }
                let mut v = vec![];
                for x in a {
                    v.push(self.val(x)?);
                }
                self.sys(n, &v)?
            }
        }))
    }
    /// Argumento de criptografia omitido: um texto vazio.
    fn optional(&mut self, e: &Ex) -> Res<Bytes> {
        if *e == Ex::Null { text(charset::ASCII, 0, b"") } else { self.val(e) }
    }

    /// Condição, negada se `neg`. As negações descem até as comparações, como no Firebird.
    fn pred(&mut self, e: &Ex, neg: bool) -> Res<Bytes> {
        let flip = |v: Bytes| if neg { [vec![NOT], v].concat() } else { v };
        Ok(match e {
            Ex::Not(a) => self.pred(a, !neg)?,
            Ex::Bin(op @ (BinOp::And | BinOp::Or), a, b) => {
                let k = if (*op == BinOp::And) != neg { AND } else { OR };
                [vec![k], self.pred(a, neg)?, self.pred(b, neg)?].concat()
            }
            Ex::Bin(BinOp::Same, a, b) => flip([vec![EQUIV], self.val(a)?, self.val(b)?].concat()),
            Ex::Bin(op, a, b) if is_pred(e) => {
                let k = cmp(*op);
                [vec![if neg { opposite(k) } else { k }], self.val(a)?, self.val(b)?].concat()
            }
            Ex::IsNull(a) => flip([vec![MISSING], self.val(a)?].concat()),
            Ex::Between(a, l, h) => {
                let v = self.val(a)?;
                let (l, h) = (self.val(l)?, self.val(h)?);
                if neg && matches!(**a, Ex::Name(_) | Ex::Var(_)) {
                    [vec![OR, LSS], v.clone(), l, vec![GTR], v, h].concat()
                } else {
                    flip([vec![BETWEEN], v, l, h].concat())
                }
            }
            Ex::Like(a, p, esc) => {
                let mut o = [vec![if esc.is_some() { ANSI_LIKE } else { LIKE }], self.val(a)?, self.val(p)?].concat();
                if let Some(x) = esc {
                    o.extend(self.val(x)?);
                }
                flip(o)
            }
            Ex::Similar(a, p, esc) => {
                let mut o = [vec![SIMILAR], self.val(a)?, self.val(p)?, vec![esc.is_some() as u8]].concat();
                if let Some(x) = esc {
                    o.extend(self.val(x)?);
                }
                flip(o)
            }
            Ex::Containing(a, p) => flip([vec![CONTAINING], self.val(a)?, self.val(p)?].concat()),
            Ex::Starting(a, p) => flip([vec![STARTING], self.val(a)?, self.val(p)?].concat()),
            Ex::In(a, v) => {
                let x = self.val(a)?;
                flip(if let [one] = v.as_slice() {
                    [vec![EQL], x, self.val(one)?].concat()
                } else {
                    [&[IN_LIST][..], &x, &w(v.len())?, &self.vals(v)?].concat()
                })
            }
            Ex::InSub(a, q) => self.quant(BinOp::Eq, false, a, q, neg)?,
            Ex::Quant(op, all, a, q) => self.quant(*op, *all, a, q, neg)?,
            Ex::Exists(q) => flip([vec![ANY], self.query(q)?.rse].concat()),
            Ex::Singular(q) => flip([vec![UNIQUE], self.query(q)?.rse].concat()),
            Ex::Call(None, n, _) if is_pred(e) => {
                let mut o = match n.as_str() {
                    "INSERTING" => info_is(6, 1),
                    "UPDATING" => info_is(6, 2),
                    "DELETING" => info_is(6, 3),
                    _ => info_is(10, 1),
                };
                if neg {
                    o[0] = NEQ;
                }
                o
            }
            // Um valor booleano usado como condição.
            _ => [vec![if neg { NEQ } else { EQL }], self.val(e)?, vec![LITERAL, T_BOOL, 1]].concat(),
        })
    }
    fn quant(&mut self, op: BinOp, all: bool, a: &Ex, q: &Query, neg: bool) -> Res<Bytes> {
        let x = self.val(a)?;
        let s = self.query(q)?;
        let c = s.cols.first().ok_or_else(|| no("subquery"))?;
        let k = if neg { opposite(cmp(op)) } else { cmp(op) };
        Ok([&[if all != neg { ANSI_ALL } else { ANSI_ANY }, RSE, 1][..], &s.rse, &[BOOLEAN, k], &x, &c.val, &[END]].concat())
    }

    // ------------------------------------------------------------ agregadas e janelas

    /// Nomes citados fora de subconsultas.
    fn names<'e>(e: &'e Ex, o: &mut Vec<&'e [String]>) {
        if let Ex::Name(n) = e {
            o.push(n);
        }
        crate::compile::ex_children(e).into_iter().for_each(|x| Self::names(x, o));
    }
    fn agg(&mut self, a: &Agg) -> Res<Bytes> {
        if let Some(win) = &a.over {
            let si = self.scopes.len().checked_sub(1).ok_or_else(|| no("window function"))?;
            let win = self.window(si, win, &a.name)?;
            let hold = self.scopes[si].win.take().ok_or_else(|| no("window function"))?;
            let r = self.agg_call(a);
            self.scopes[si].win = Some(hold);
            let v = r?;
            return self.in_window(si, &win, v);
        }
        // Pertence ao escopo mais interno entre os das colunas que usa.
        let mut names = vec![];
        a.args.iter().for_each(|x| Self::names(x, &mut names));
        let mut at = None;
        for n in names {
            at = at.max(self.lookup(n).ok().and_then(|x| x.0));
        }
        let on = |s: &Self, i: usize| s.scopes[i].agg.as_ref().is_some_and(|a| a.active);
        let si = match at {
            Some(i) if on(self, i) => Some(i),
            _ => (0..self.scopes.len()).rev().find(|i| on(self, *i)),
        };
        let si = si.ok_or_else(|| no("aggregate function"))?;
        let set = |s: &mut Self, v: bool| s.scopes[si].agg.iter_mut().for_each(|a| a.active = v);
        set(self, false);
        let hold = self.scopes[si].win.take();
        let r = self.agg_call(a);
        self.scopes[si].win = hold;
        set(self, true);
        let v = r?;
        self.through(si, v)
    }
    fn agg_call(&mut self, a: &Agg) -> Res<Bytes> {
        let mut args = vec![];
        for x in &a.args {
            args.push(self.val(x)?);
        }
        let mut count_all = a.args.is_empty() && a.name == "COUNT";
        if let Some(f) = &a.filter {
            let (d, v) = match (a.args.first(), args.first()) {
                (Some(e), Some(v)) => (self.desc(e)?, v.clone()),
                _ => (Desc::new(Ty::Long), long(1)),
            };
            let c = self.pred(f, false)?;
            let v = self.cast(&d, &[&[VALUE_IF][..], &c, &v, &[NULL]].concat())?;
            if args.is_empty() { args.push(v) } else { args[0] = v }
            count_all = false;
        }
        let one = |k: u8, d: u8| [vec![if a.distinct { d } else { k }], args.concat()].concat();
        Ok(match a.name.as_str() {
            "COUNT" if count_all => vec![AGG_COUNT],
            "COUNT" => one(AGG_COUNT2, AGG_COUNT_DISTINCT),
            "SUM" => one(AGG_TOTAL, AGG_TOTAL_DISTINCT),
            "AVG" => one(AGG_AVERAGE, AGG_AVERAGE_DISTINCT),
            "MAX" => one(AGG_MAX, AGG_MAX),
            "MIN" => one(AGG_MIN, AGG_MIN),
            "LIST" => {
                if args.len() == 1 {
                    args.push(text(charset::UTF8, 0, b",")?);
                }
                [vec![if a.distinct { AGG_LIST_DISTINCT } else { AGG_LIST }], args.concat()].concat()
            }
            n => {
                match n {
                    "LAG" | "LEAD" => {
                        if args.len() == 1 {
                            args.push(long(1));
                        }
                        if args.len() == 2 {
                            args.push(vec![NULL]);
                        }
                    }
                    "NTH_VALUE" => args.push(long(a.from_last as i32)),
                    _ => {}
                }
                if a.distinct {
                    return Err(no(format!("{n}(DISTINCT)")));
                }
                let mut o = vec![AGG_FUNCTION];
                put_name(&mut o, n)?;
                o.push(b1(args.len())?);
                o.extend(args.concat());
                o
            }
        })
    }
    /// Janela com o que herda das nomeadas.
    fn window(&self, si: usize, win: &Window, func: &str) -> Res<Window> {
        let mut x = win.clone();
        for _ in 0..100 {
            let Some(b) = x.base.take() else { break };
            let n = self.scopes[si].named.iter().find(|n| n.0 == b).map(|n| &n.1).ok_or_else(|| no("window"))?;
            if x.partition.is_empty() {
                x.partition = n.partition.clone();
            }
            if x.order.is_empty() {
                x.order = n.order.clone();
            }
            x.frame = x.frame.or(n.frame.clone());
            x.base = n.base.clone();
        }
        if matches!(func, "ROW_NUMBER" | "RANK" | "DENSE_RANK" | "PERCENT_RANK" | "CUME_DIST" | "NTILE" | "LAG" | "LEAD") {
            x.frame = None;
        }
        if x.frame.as_ref().is_some_and(|f| f.exclude != Exclude::None) {
            return Err(no("window EXCLUDE clause"));
        }
        Ok(x)
    }
    /// Uma partição, com as colunas que ela calcula.
    fn part(&mut self, p: Part) -> Res<Bytes> {
        let mut maps = p.maps;
        let mut keys = vec![];
        let mut ids = vec![];
        for e in &p.win.partition {
            let v = self.val(e)?;
            ids.push(maps.map(v.clone())?);
            keys.push(v);
        }
        let order = self.order(&p.win.order, None)?;
        let mut map = w(maps.vals.len())?.to_vec();
        for (i, v) in maps.vals.iter().enumerate() {
            map.extend(w(i)?);
            map.extend(v);
        }
        let n = b1(keys.len())?;
        let Some(f) = &p.win.frame else {
            return Ok([&[PARTITION_BY, maps.ctx, n][..], &keys.concat(), &ids.concat(), &[SORT], if order.is_empty() { &[0] } else { &order[1..] }, &[MAP], &map].concat());
        };
        let mut o = vec![WINDOW_WIN, maps.ctx];
        if n > 0 {
            o.extend([1, n]);
            o.extend(keys.concat());
            o.extend(ids.concat());
        }
        if !order.is_empty() {
            o.push(2);
            o.extend(&order[1..]);
        }
        o.push(3);
        o.extend(map);
        o.extend([4, f.rows as u8]);
        for (i, b) in [(1, &f.start), (2, &f.end)] {
            let (k, e) = match b {
                Bound::UnboundedPreceding => (0, None),
                Bound::Preceding(e) => (0, Some(e)),
                Bound::UnboundedFollowing => (1, None),
                Bound::Following(e) => (1, Some(e)),
                Bound::Current => (2, None),
            };
            o.extend([5, i, k]);
            if let Some(e) = e {
                o.extend([6, i]);
                o.extend(self.val(e)?);
            }
        }
        o.push(END);
        Ok(o)
    }

    // ------------------------------------------------------------ consultas

    fn order(&mut self, v: &[OrderItem], outs: Option<(&Select, &[SCol])>) -> Res<Bytes> {
        if v.is_empty() {
            return Ok(vec![]);
        }
        let mut o = vec![SORT, b1(v.len())?];
        for i in v {
            match i.nulls_first {
                Some(true) => o.push(NULLSFIRST),
                Some(false) => o.push(NULLSLAST),
                None => {}
            }
            o.push(if i.desc { DESCENDING } else { ASCENDING });
            let mut ready = None;
            if let Some((s, cols)) = outs {
                ready = match (&i.ex, ordinal(&i.ex)) {
                    (_, Some(n)) => Some(n.wrapping_sub(1)),
                    (Ex::Name(n), _) if n.len() == 1 && s.items.iter().any(|i| matches!(i, Item::Ex(_, Some(a)) if *a == n[0])) => cols.iter().position(|c| c.name == n[0]),
                    _ => None,
                };
            }
            let v = match (ready, outs) {
                (Some(k), Some((_, cols))) => cols.get(k).ok_or_else(|| no("ORDER BY"))?.val.clone(),
                _ => self.val(&i.ex)?,
            };
            o.extend(v);
        }
        Ok(o)
    }
    fn limit(&mut self, skip: Option<&Ex>, first: Option<&Ex>, to: Option<&(Ex, Ex)>) -> Res<Bytes> {
        let mut o = vec![];
        if let Some((a, b)) = to {
            let (a, b) = (self.val(a)?, self.val(b)?);
            return Ok([vec![FIRST, ADD, SUBTRACT], b, a.clone(), long(1), vec![SKIP, SUBTRACT], a, long(1)].concat());
        }
        if let Some(e) = first {
            o.push(FIRST);
            o.extend(self.val(e)?);
        }
        if let Some(e) = skip {
            o.push(SKIP);
            o.extend(self.val(e)?);
        }
        Ok(o)
    }

    fn query(&mut self, q: &Query) -> Res<Sel> {
        let n = self.ctes.len();
        for c in &q.with {
            self.ctes.push(Cte { def: c.clone(), recursive: q.recursive && refers_to(&c.query.body, &c.name), active: None });
        }
        let t = Tail { order: &q.order, skip: q.skip.as_ref(), first: q.first.as_ref(), rows_to: q.rows_to.as_ref(), lock: q.lock, skip_locked: q.skip_locked };
        let r = self.body(&q.body, &t);
        self.ctes.truncate(n);
        r
    }
    fn body(&mut self, b: &Body, t: &Tail) -> Res<Sel> {
        match b {
            Body::Select(s) => {
                self.scopes.push(Scope { named: s.windows.clone(), ..Default::default() });
                let r = self.select(s, t);
                self.scopes.pop();
                r
            }
            Body::Paren(q) if t.is_empty() => self.query(q),
            Body::Paren(q) => {
                let s = self.query(q)?;
                let mut cols = s.cols;
                for c in &mut cols {
                    c.val = derived(std::mem::take(&mut c.val), &s.ctxs)?;
                }
                let rse = [vec![RSE, 1], s.rse, self.tail(t, &cols)?, vec![END]].concat();
                Ok(Sel { rse, cols, ctxs: s.ctxs, target: None, updatable: false })
            }
            Body::Union(l, r, all) => self.union(l, r, *all, t),
        }
    }
    /// ORDER BY e limites sobre colunas prontas.
    fn tail(&mut self, t: &Tail, cols: &[SCol]) -> Res<Bytes> {
        let mut o = self.limit(t.skip, t.first, t.rows_to)?;
        if t.order.is_empty() {
            return Ok(o);
        }
        self.scopes.push(Scope { items: vec![SItem { alias: String::new(), ctx: None, cols: cols.to_vec(), qualified: false }], ..Default::default() });
        let mut v = t.order.to_vec();
        for i in &mut v {
            if let Some(c) = ordinal(&i.ex).and_then(|n| cols.get(n.wrapping_sub(1))) {
                i.ex = Ex::Name(vec![c.name.clone()]);
                // Nomes repetidos ou vazios não identificam a coluna.
                if cols.iter().filter(|x| x.name == c.name).count() != 1 {
                    self.scopes.pop();
                    return Err(no("ORDER BY of an unnamed column"));
                }
            }
        }
        let r = self.order(&v, None);
        self.scopes.pop();
        o.extend(r?);
        Ok(o)
    }
    fn flat<'q>(b: &'q Body, all: bool, o: &mut Vec<&'q Body>) {
        match b {
            Body::Union(l, r, a) if *a == all => {
                Self::flat(l, all, o);
                o.push(r);
            }
            _ => o.push(b),
        }
    }
    fn mapped(&self, s: &Sel, descs: &[Desc]) -> Res<Bytes> {
        let mut o = [&s.rse[..], &[MAP], &w(descs.len())?].concat();
        for (i, (c, d)) in s.cols.iter().zip(descs).enumerate() {
            o.extend(w(i)?);
            if self.ty(&c.desc)? == self.ty(d)? && c.desc.ty != Ty::Null && c.val != [NULL] {
                o.extend(&c.val);
            } else {
                o.extend(self.cast(d, &c.val)?);
            }
        }
        Ok(o)
    }
    fn common(sels: &[Sel]) -> Res<Vec<Desc>> {
        let n = sels.first().map_or(0, |s| s.cols.len());
        if sels.iter().any(|s| s.cols.len() != n) {
            return Err(no("UNION"));
        }
        let null = |c: &SCol| if c.val == [NULL] { Desc::new(Ty::Null) } else { c.desc };
        (0..n).map(|i| unify(&sels.iter().map(|s| null(&s.cols[i])).collect::<Vec<_>>(), "UNION")).collect()
    }
    fn union(&mut self, l: &Body, r: &Body, all: bool, t: &Tail) -> Res<Sel> {
        let mut parts = vec![];
        Self::flat(l, all, &mut parts);
        parts.push(r);
        let ctx = self.new_ctx()?;
        let mut sels = vec![];
        for p in parts {
            sels.push(self.body(p, &NONE)?);
        }
        let descs = Self::common(&sels)?;
        let mut o = vec![RSE, 1, UNION, ctx, b1(sels.len())?];
        for s in &sels {
            o.extend(self.mapped(s, &descs)?);
        }
        let mut cols = vec![];
        for (i, (c, d)) in sels[0].cols.iter().zip(&descs).enumerate() {
            cols.push(SCol { name: c.name.clone(), val: fid(ctx, i)?, desc: *d, hidden: false });
        }
        o.extend(self.tail(t, &cols)?);
        if !all {
            o.extend([PROJECT, b1(cols.len())?]);
            cols.iter().for_each(|c| o.extend(&c.val));
        }
        o.push(END);
        Ok(Sel { rse: o, cols, ctxs: vec![ctx], target: None, updatable: false })
    }

    /// `*` ou `tabela.*` no escopo corrente.
    fn star(&mut self, only: Option<&str>) -> Res<Vec<SCol>> {
        let si = self.scopes.len() - 1;
        let mut v = vec![];
        if only.is_none() {
            for i in 0..self.scopes[si].merged.len() {
                let n = self.scopes[si].merged[i].name.clone();
                let (_, val, desc) = self.lookup(std::slice::from_ref(&n))?;
                v.push(SCol { name: n, val, desc, hidden: false });
            }
        }
        let s = &self.scopes[si];
        for i in s.items.iter().filter(|i| only.map_or(!i.qualified, |a| i.alias == a)) {
            v.extend(i.cols.iter().filter(|c| only.is_some() || !c.hidden).cloned());
        }
        for c in &mut v {
            c.val = self.through(si, std::mem::take(&mut c.val))?;
        }
        Ok(v)
    }
    fn items(&mut self, items: &[Item]) -> Res<Vec<SCol>> {
        let mut cols = vec![];
        for i in items {
            match i {
                Item::Star => cols.extend(self.star(None)?),
                Item::TableStar(a) => cols.extend(self.star(Some(a))?),
                Item::Ex(e, alias) => {
                    let desc = self.desc(e)?;
                    let name = alias.clone().unwrap_or_else(|| match e {
                        Ex::Name(n) => n.last().cloned().unwrap_or_default(),
                        Ex::Var(n) => n.clone(),
                        _ => String::new(),
                    });
                    cols.push(SCol { name, val: self.val(e)?, desc, hidden: false });
                }
            }
        }
        Ok(cols)
    }

    fn select(&mut self, s: &Select, t: &Tail) -> Res<Sel> {
        let si = self.scopes.len() - 1;
        let mut streams = vec![];
        let mut ctxs = vec![];
        let outer = std::mem::take(&mut self.loose);
        for f in &s.from {
            let (b, c) = self.from(f)?;
            if !b.is_empty() {
                streams.push(b);
            }
            ctxs.extend(c);
        }
        let target = match (s.from.as_slice(), ctxs.as_slice()) {
            ([From::Table { pkg: None, name, args: None, .. }], [c]) if self.scopes[si].items[0].ctx.is_some() => Some((*c, name.clone())),
            _ => None,
        };
        let mut conds = std::mem::replace(&mut self.loose, outer);
        if let Some(e) = &s.filter {
            conds.insert(0, self.pred(e, false)?);
        }
        let wher = if conds.is_empty() { vec![] } else { [vec![BOOLEAN], chain(AND, conds)].concat() };
        let exprs = || s.items.iter().filter_map(|i| if let Item::Ex(e, _) = i { Some(e) } else { None });
        let grouped = !s.group.is_empty() || s.having.is_some() || exprs().any(has_agg) || t.order.iter().any(|o| has_agg(&o.ex));
        let windowed = exprs().any(has_window) || t.order.iter().any(|o| has_window(&o.ex));
        let by_alias = |n: &str| s.items.iter().find_map(|i| match i {
            Item::Ex(e, Some(a)) if a == n => Some(e),
            _ => None,
        });
        let mut group = vec![];
        for g in &s.group {
            group.push(match (ordinal(g), g) {
                (Some(n), _) => match s.items.get(n.wrapping_sub(1)) {
                    Some(Item::Ex(e, _)) if !s.items.iter().take(n).any(|i| !matches!(i, Item::Ex(..))) => self.val(e)?,
                    _ => return Err(no("GROUP BY position")),
                },
                (_, Ex::Name(n)) if n.len() == 1 && self.lookup(n).is_err() => match by_alias(&n[0]) {
                    Some(e) => self.val(e)?,
                    None => return Err(no("GROUP BY")),
                },
                _ => self.val(g)?,
            });
        }
        if grouped {
            let ctx = self.new_ctx()?;
            self.scopes[si].agg = Some(Agged { ctx, vals: vec![], active: true });
        }
        if windowed {
            self.scopes[si].win = Some(vec![]);
        }
        let cols = self.items(&s.items)?;
        let distinct = if s.distinct {
            let mut o = vec![PROJECT, b1(cols.len())?];
            cols.iter().for_each(|c| o.extend(&c.val));
            o
        } else {
            vec![]
        };
        let sort = self.order(t.order, Some((s, &cols)))?;
        let parts = self.scopes[si].win.take();
        let mut windows = vec![];
        if let Some(v) = parts {
            ctxs = v.iter().map(|p| p.maps.ctx).collect();
            windows.push(b1(v.len())?);
            for p in v {
                windows.extend(self.part(p)?);
            }
        }
        let having = match &s.having {
            Some(e) => [vec![BOOLEAN], self.pred(e, false)?].concat(),
            None => vec![],
        };
        let limit = if s.first.is_some() || s.skip.is_some() { self.limit(s.skip.as_ref(), s.first.as_ref(), None)? } else { self.limit(t.skip, t.first, t.rows_to)? };

        let mut head = [vec![RSE, b1(streams.len())?], streams.concat()].concat();
        let mut cond = wher;
        if let Some(a) = self.scopes[si].agg.take() {
            head.extend(cond);
            head.push(END);
            let mut o = [&[RSE, 1, AGGREGATE, a.ctx][..], &head, &[GROUP_BY, b1(group.len())?], &group.concat(), &[MAP], &w(a.vals.len())?].concat();
            for (i, v) in a.vals.iter().enumerate() {
                o.extend(w(i)?);
                o.extend(v);
            }
            head = o;
            cond = having;
            if !windowed {
                ctxs = vec![a.ctx];
            }
        }
        if windowed {
            head.extend(cond);
            head.push(END);
            head = [vec![RSE, 1, WINDOW], head, windows].concat();
            cond = vec![];
        }
        let simple = !grouped && !windowed && !s.distinct;
        if t.lock && !simple {
            return Err(no("WITH LOCK"));
        }
        let mut o = [head, limit].concat();
        if t.lock && t.skip_locked {
            o.push(SKIP_LOCKED);
        }
        o.extend([cond, sort, distinct].concat());
        if t.lock {
            o.push(WRITELOCK);
        }
        o.push(END);
        let updatable = !grouped && !windowed && target.is_some();
        Ok(Sel { rse: o, cols, ctxs, target: target.filter(|_| simple), updatable })
    }

    // ------------------------------------------------------------ FROM

    fn alias(&self, a: &str) -> String {
        let mut v: Vec<&str> = self.prefix.iter().map(String::as_str).collect();
        v.push(a);
        v.join(" ")
    }
    fn push_item(&mut self, i: SItem) {
        if let Some(s) = self.scopes.last_mut() {
            s.items.push(i);
        }
    }
    fn table_item(rel: &Relation, ctx: u8, alias: &str) -> Res<SItem> {
        let mut cols = vec![];
        for f in &rel.fields {
            cols.push(SCol { name: f.name.clone(), val: field(ctx, &f.name)?, desc: f.desc.null_if(true), hidden: false });
        }
        Ok(SItem { alias: alias.into(), ctx: Some(ctx), cols, qualified: false })
    }
    fn table(&mut self, rel: &Relation, alias: Option<&str>) -> Res<(Bytes, u8)> {
        let ctx = self.new_ctx()?;
        let a = alias.unwrap_or(&rel.name);
        let full = self.alias(a);
        let mut o = vec![if alias.is_some() || !self.prefix.is_empty() { RELATION2 } else { RELATION }];
        put_name(&mut o, &rel.name)?;
        if o[0] == RELATION2 {
            put_name(&mut o, &full)?;
        }
        o.push(ctx);
        self.sources.push(Source { name: rel.name.clone(), ctx, alias: full, kind: rel.is_view() as i64, package: None });
        let i = Self::table_item(rel, ctx, a)?;
        self.push_item(i);
        Ok((o, ctx))
    }
    fn proc(&mut self, pkg: Option<&str>, n: &str, args: &[Ex], alias: Option<&str>) -> Res<(Bytes, u8)> {
        let v = self.vals(args)?;
        let local = pkg.is_none() && self.c.locals.get(n).is_some_and(|l| !l.0);
        let owner = if local { None } else { self.owner(pkg, n, false) };
        let outs = if local {
            self.c.locals[n].1.outs.clone()
        } else {
            let key = owner.as_ref().map_or(n.to_string(), |p| format!("{p}.{n}"));
            self.cat.procedures.get(&key).ok_or_else(|| no(format!("procedure {key}")))?.outs.clone()
        };
        let ctx = self.new_ctx()?;
        let a = alias.unwrap_or(n);
        let full = self.alias(a);
        let named = alias.is_some() || !self.prefix.is_empty();
        let mut o = vec![match (local, &owner) {
            (true, _) => SUBPROC,
            (_, Some(_)) => if named { PROCEDURE4 } else { PROCEDURE3 },
            _ => if named { PROCEDURE2 } else { PROCEDURE },
        }];
        if let Some(p) = &owner {
            put_name(&mut o, p)?;
        }
        put_name(&mut o, n)?;
        if local {
            put_name(&mut o, if named { &full } else { "" })?;
        } else if named {
            put_name(&mut o, &full)?;
        }
        o.push(ctx);
        o.extend(w(args.len())?);
        o.extend(v);
        let mut cols = vec![];
        for p in &outs {
            cols.push(SCol { name: p.name.clone(), val: field(ctx, &p.name)?, desc: p.desc.null_if(true), hidden: false });
        }
        self.sources.push(Source { name: n.into(), ctx, alias: full, kind: 2, package: owner });
        self.push_item(SItem { alias: a.into(), ctx: None, cols, qualified: false });
        Ok((o, ctx))
    }
    /// Uma fonte e os contextos que ela oferece.
    fn from(&mut self, f: &From) -> Res<(Bytes, Vec<u8>)> {
        match f {
            From::Table { pkg: None, name, args: None, alias } => {
                if let Some(i) = self.ctes.iter().rposition(|c| c.def.name == *name) {
                    return self.cte(i, alias.as_deref().unwrap_or(name));
                }
                let rel = self.c.relation(name);
                if rel.is_none() || self.c.locals.get(name).is_some_and(|l| !l.0) {
                    return self.proc(None, name, &[], alias.as_deref()).map(|(b, c)| (b, vec![c]));
                }
                let rel = rel.ok_or_else(|| no(format!("table {name}")))?;
                self.table(&rel, alias.as_deref()).map(|(b, c)| (b, vec![c]))
            }
            From::Table { pkg, name, args, alias } => self.proc(pkg.as_deref(), name, args.as_deref().unwrap_or(&[]), alias.as_deref()).map(|(b, c)| (b, vec![c])),
            From::Derived { query, alias, cols, lateral } => {
                let hidden = if *lateral { None } else { self.scopes.pop() };
                self.prefix.extend(alias.clone());
                let r = self.query(query);
                if alias.is_some() {
                    self.prefix.pop();
                }
                self.scopes.extend(hidden);
                let mut s = r?;
                if *lateral {
                    s.rse[0] = LATERAL_RSE;
                }
                self.derived_item(s, alias.as_deref().unwrap_or(""), cols)
            }
            From::Join { left, right, kind, cond } => self.join(left, right, *kind, cond),
        }
    }
    fn derived_item(&mut self, s: Sel, alias: &str, names: &[String]) -> Res<(Bytes, Vec<u8>)> {
        let mut cols = s.cols;
        for (i, c) in cols.iter_mut().enumerate() {
            c.hidden = false;
            c.desc.nullable = true;
            if let Some(n) = names.get(i) {
                c.name.clone_from(n);
            }
            c.val = derived(std::mem::take(&mut c.val), &s.ctxs)?;
        }
        self.push_item(SItem { alias: alias.into(), ctx: None, cols, qualified: false });
        Ok((s.rse, s.ctxs))
    }
    fn join(&mut self, left: &From, right: &From, kind: JoinKind, cond: &JoinCond) -> Res<(Bytes, Vec<u8>)> {
        let me = self.scopes.len() - 1;
        let base = self.scopes[me].items.len();
        let (l, mut ctxs) = self.from(left)?;
        let mid = self.scopes[me].items.len();
        let (r, more) = self.from(right)?;
        ctxs.extend(more);
        let on = match cond {
            JoinCond::None => vec![],
            JoinCond::On(e) => {
                // ON só enxerga os itens desta junção.
                let outer: Vec<_> = self.scopes[me].items.drain(..base).collect();
                let c = self.pred(e, false);
                self.scopes[me].items.splice(0..0, outer);
                [vec![BOOLEAN], c?].concat()
            }
            JoinCond::Natural | JoinCond::Using(_) => {
                let s = &self.scopes[me];
                let find = |r: std::ops::Range<usize>| -> Vec<(String, Vec<Bytes>, Desc)> { s.items[r].iter().flat_map(|i| i.cols.iter().filter(|c| !c.hidden).map(|c| (c.name.clone(), vec![c.val.clone()], c.desc))).collect() };
                let (mut lc, rc) = (find(base..mid), find(mid..s.items.len()));
                lc.extend(s.merged.iter().map(|m| (m.name.clone(), m.parts.clone(), m.desc)));
                let names: Vec<String> = match cond {
                    JoinCond::Using(n) => n.clone(),
                    _ => lc.iter().map(|c| c.0.clone()).filter(|n| rc.iter().any(|c| c.0 == *n)).collect(),
                };
                let mut eq = vec![];
                for n in names {
                    let (Some(a), Some(b)) = (lc.iter().find(|c| c.0 == n), rc.iter().find(|c| c.0 == n)) else { return Err(no("USING")) };
                    let side = |c: &(String, Vec<Bytes>, Desc)| match c.1.as_slice() {
                        [x] => Ok(x.clone()),
                        v => self.cast(&c.2, &[vec![COALESCE, b1(v.len())?], v.concat()].concat()),
                    };
                    eq.push([vec![EQL], side(a)?, side(b)?].concat());
                    let m = Merged { name: n.clone(), parts: a.1.iter().chain(&b.1).cloned().collect(), desc: unify(&[a.2, b.2], "JOIN")? };
                    let s = &mut self.scopes[me];
                    s.merged.retain(|x| x.name != n);
                    s.merged.push(m);
                    for i in &mut s.items[base..] {
                        i.cols.iter_mut().filter(|c| c.name == n).for_each(|c| c.hidden = true);
                    }
                }
                if eq.is_empty() { vec![] } else { [vec![BOOLEAN], chain(AND, eq)].concat() }
            }
        };
        // A referência recursiva de uma CTE não é um fluxo.
        let parts: Vec<Bytes> = [l, r].into_iter().filter(|x| !x.is_empty()).collect();
        if parts.is_empty() {
            return Err(no("join of recursive members"));
        }
        if let ([one], true) = (parts.as_slice(), kind == JoinKind::Inner) {
            self.loose.extend((!on.is_empty()).then(|| on[1..].to_vec()));
            return Ok((one.clone(), ctxs));
        }
        if parts.len() == 1 {
            return Err(no("outer join with a recursive member"));
        }
        let k = match kind {
            JoinKind::Inner => vec![],
            JoinKind::Left => vec![JOIN_TYPE, 1],
            JoinKind::Right => vec![JOIN_TYPE, 2],
            JoinKind::Full => vec![JOIN_TYPE, 3],
        };
        Ok(([vec![RS_STREAM, parts.len() as u8], parts.concat(), k, on, vec![END]].concat(), ctxs))
    }

    /// Cada uso de uma CTE é uma cópia da consulta dela.
    fn cte(&mut self, i: usize, alias: &str) -> Res<(Bytes, Vec<u8>)> {
        let c = self.ctes[i].clone();
        if let Some((ctx, cols)) = &c.active {
            let mut v = vec![];
            for (k, (n, d)) in cols.iter().enumerate() {
                v.push(SCol { name: n.clone(), val: fid(*ctx, k)?, desc: *d, hidden: false });
            }
            self.push_item(SItem { alias: alias.into(), ctx: None, cols: v, qualified: false });
            return Ok((vec![], vec![]));
        }
        // Ela só enxerga as anteriores.
        let later = self.ctes.split_off(if c.recursive { i + 1 } else { i });
        let scopes = std::mem::take(&mut self.scopes);
        self.prefix.push(alias.into());
        let r = if c.recursive { self.recursive(i, &c) } else { self.query(&c.def.query) };
        self.prefix.pop();
        self.scopes = scopes;
        self.ctes.extend(later);
        self.derived_item(r?, alias, &c.def.cols)
    }
    fn recursive(&mut self, i: usize, c: &Cte) -> Res<Sel> {
        let mut parts = vec![];
        Self::flat(&c.def.query.body, true, &mut parts);
        let q = &c.def.query;
        if !q.with.is_empty() || !q.order.is_empty() || q.first.is_some() || q.skip.is_some() || q.rows_to.is_some() || parts.len() < 2 {
            return Err(no("recursive query"));
        }
        let (rec, base): (Vec<&Body>, Vec<&Body>) = parts.into_iter().partition(|b| refers_to(b, &c.def.name));
        let map = self.new_ctx()?;
        let ctx = self.new_ctx()?;
        let mut sels = vec![];
        for b in base {
            sels.push(self.body(b, &NONE)?);
        }
        let nb = sels.len();
        let names: Vec<String> = sels.first().ok_or_else(|| no("recursive query"))?.cols.iter().enumerate().map(|(k, x)| c.def.cols.get(k).cloned().unwrap_or_else(|| x.name.clone())).collect();
        let mut descs = Self::common(&sels)?;
        // O tipo final também depende dos membros recursivos.
        for _ in 0..3 {
            let (at, nsrc) = (self.ctx, self.sources.len());
            sels.truncate(nb);
            self.ctes[i].active = Some((ctx, names.iter().cloned().zip(descs.iter().copied()).collect()));
            for b in &rec {
                let r = self.body(b, &NONE);
                match r {
                    Ok(s) => sels.push(s),
                    Err(e) => {
                        self.ctes[i].active = None;
                        return Err(e);
                    }
                }
            }
            let now = Self::common(&sels)?;
            let same = now.iter().zip(&descs).all(|(a, b)| a.ty == b.ty && a.scale == b.scale && a.cs == b.cs);
            descs = now;
            if same {
                break;
            }
            self.ctx = at;
            self.sources.truncate(nsrc);
        }
        self.ctes[i].active = None;
        if sels.len() == nb || sels.iter().any(|s| s.rse.get(1) == Some(&0)) && nb == 0 {
            return Err(no("recursive query"));
        }
        let mut o = vec![RSE, 1, RECURSE, ctx, map, b1(sels.len())?];
        for s in &sels {
            o.extend(self.mapped(s, &descs)?);
        }
        o.push(END);
        let mut cols = vec![];
        for (k, (n, d)) in names.into_iter().zip(descs).enumerate() {
            cols.push(SCol { name: n, val: fid(ctx, k)?, desc: d, hidden: false });
        }
        Ok(Sel { rse: o, cols, ctxs: vec![ctx], target: None, updatable: false })
    }

    // ------------------------------------------------------------ expressões do catálogo

    fn wrap(v: Bytes) -> Bytes {
        [vec![VERSION5], v, vec![EOC]].concat()
    }
    /// Escopo com as colunas de uma tabela no contexto `ctx`.
    fn on_table(&mut self, rel: &Relation, ctx: u8, next: usize) -> Res<()> {
        self.scopes = vec![Scope { items: vec![Self::table_item(rel, ctx, &rel.name)?], ..Default::default() }];
        self.ctx = next;
        Ok(())
    }
    /// Valor sem escopo: padrão de coluna, domínio ou parâmetro.
    pub fn default(mut self, src: &str) -> Res<Bytes> {
        let e = crate::parser::parse_expr(src)?;
        Ok(Self::wrap(self.val(&e)?))
    }
    pub fn domain_check(mut self, src: &str, d: &Desc) -> Res<Bytes> {
        let e = crate::parser::parse_expr(src)?;
        let c = SCol { name: "VALUE".into(), val: vec![FID, 0, 0, 0], desc: *d, hidden: false };
        self.scopes = vec![Scope { items: vec![SItem { alias: String::new(), ctx: None, cols: vec![c], qualified: false }], ..Default::default() }];
        self.ctx = 1;
        Ok(Self::wrap(self.pred(&e, false)?))
    }
    /// Coluna calculada ou chave de índice por expressão.
    pub fn on_row(mut self, src: &str, rel: &Relation) -> Res<Bytes> {
        let e = crate::parser::parse_expr(src)?;
        self.on_table(rel, 0, 1)?;
        Ok(Self::wrap(self.val(&e)?))
    }
    pub fn index_cond(mut self, src: &str, rel: &Relation) -> Res<Bytes> {
        let e = crate::parser::parse_expr(src)?;
        self.on_table(rel, 0, 1)?;
        Ok(Self::wrap(self.pred(&e, false)?))
    }
    /// Gatilho de um CHECK de tabela.
    pub fn check(mut self, src: &str, rel: &Relation) -> Res<Bytes> {
        let e = crate::parser::parse_expr(src)?;
        self.on_table(rel, 1, 2)?;
        let c = self.pred(&e, true)?;
        Ok(Self::wrap([vec![BEGIN, IF], c, vec![BEGIN], violation(), vec![END, END, END]].concat()))
    }

    // ------------------------------------------------------------ visões

    pub fn view(mut self, v: &ViewDef, rel: &Relation) -> Res<View> {
        let q = crate::parser::parse_query(&v.text)?;
        self.ctx = 1;
        let s = self.query(&q)?;
        if s.cols.len() != rel.fields.len() {
            return Err(no("number of columns"));
        }
        let mut fields = vec![];
        for (c, f) in s.cols.iter().zip(&rel.fields) {
            let base = self.sources.iter().find(|x| x.kind < 2 && self.cat.relations.contains_key(&x.name) && x.alias.split(' ').count() == 1 && c.val.starts_with(&[FIELD, x.ctx])).map(|x| (x.ctx, x.name.clone(), String::from_utf8_lossy(&c.val[3..]).into_owned()));
            // A coluna da visão tem o tipo que o RSQL guardou, que pode ter mudado na tabela.
            let base = base.filter(|(_, t, n)| self.c.relation(t).and_then(|r| r.field(n).map(|b| b.desc.ty == f.desc.ty && b.desc.scale == f.desc.scale && b.desc.cs == f.desc.cs)).unwrap_or(false));
            fields.push(ViewField { blr: base.is_none().then(|| Self::wrap(c.val.clone())), base });
        }
        let check = if v.check { Some(self.view_check(&q, &s, rel)?) } else { None };
        self.sources.sort_by_key(|x| x.ctx);
        Ok(View { blr: Self::wrap(s.rse), fields, sources: self.sources, updatable: s.updatable, check })
    }
    /// WITH CHECK OPTION: a condição da visão, com as colunas dela no lugar das da tabela.
    fn view_check(&mut self, q: &Query, s: &Sel, rel: &Relation) -> Res<(Bytes, Bytes)> {
        let (Body::Select(sel), Some((_, table))) = (&q.body, &s.target) else { return Err(no("WITH CHECK OPTION")) };
        let Some(cond) = &sel.filter else { return Err(no("WITH CHECK OPTION")) };
        let base = self.c.relation(table).ok_or_else(|| no("WITH CHECK OPTION"))?;
        let alias = match &sel.from[..] {
            [From::Table { alias: Some(a), .. }] => a.clone(),
            _ => table.clone(),
        };
        let keep = std::mem::take(&mut self.sources);
        let mut done = vec![];
        for update in [true, false] {
            let row = Self::table_item(&base, 2, &alias)?;
            let mut new = row.clone();
            let mut same = vec![];
            for c in &mut new.cols {
                let at = s.cols.iter().position(|x| plain(&x.val) && x.val[0] == FIELD && x.val[3..] == *c.name.as_bytes());
                match at {
                    Some(k) => {
                        let n = &rel.fields[k].name;
                        same.push([vec![EQUIV], field(0, n)?, c.val.clone()].concat());
                        c.val = field(1, n)?;
                    }
                    None if !update => c.val = vec![NULL],
                    None => {}
                }
            }
            let mut o = vec![BEGIN];
            self.ctx = 3;
            if update {
                self.scopes = vec![Scope { items: vec![row], ..Default::default() }];
                let c = self.pred(cond, false)?;
                same.insert(0, c);
                o.extend([FOR, RSE, 1]);
                o.extend(relation(table, 2)?);
                o.push(BOOLEAN);
                o.extend(chain(AND, same));
                o.push(END);
            }
            self.scopes = vec![Scope { items: vec![new], ..Default::default() }];
            let c = self.pred(cond, false)?;
            o.push(IF);
            o.extend(c);
            o.extend([BEGIN, END]);
            o.extend(violation());
            o.push(END);
            done.push(Self::wrap(o));
        }
        self.scopes.clear();
        self.sources = keep;
        let ins = done.pop().unwrap_or_default();
        Ok((done.pop().unwrap_or_default(), ins))
    }
}

/// Falha com a mensagem de CHECK violado.
fn violation() -> Bytes {
    [&[ABORT, 0, 16][..], b"check_constraint"].concat()
}

/// Gatilho do sistema que cumpre a ação de uma chave estrangeira. `cols` são os pares de
/// colunas filha e mãe.
pub fn foreign_action(child: &str, cols: &[(String, String)], action: RefAction, update: bool) -> Res<Option<Bytes>> {
    if action == RefAction::NoAction {
        return Ok(None);
    }
    let mut o = vec![];
    if action == RefAction::SetDefault {
        o.push(BEGIN);
        for (i, (c, _)) in cols.iter().enumerate() {
            let (v, d) = (w(2 * i)?, w(2 * i + 1)?);
            for (n, full) in [(v, 0), (d, 1)] {
                o.push(DECLARE);
                o.extend(n);
                o.extend([T_COLUMN, full]);
                put_name(&mut o, child)?;
                put_name(&mut o, c)?;
            }
            let (v, d) = ([&[VARIABLE][..], &v].concat(), [&[VARIABLE][..], &d].concat());
            o.extend(assign(&[NULL], &v));
            o.extend([BLOCK, BEGIN, INIT_VARIABLE]);
            o.extend(&d[1..]);
            o.extend(assign(&d, &v));
            o.extend([END, ERROR_HANDLER, 1, 0, 4, BEGIN, END, END]);
        }
    }
    if update {
        let mut v = vec![];
        for (_, p) in cols {
            v.push([vec![NEQ], field(0, p)?, field(1, p)?].concat());
        }
        o.push(IF);
        o.extend(chain(OR, v));
        o.extend([BEGIN, BEGIN]);
    }
    let mut v = vec![];
    for (c, p) in cols {
        v.push([vec![EQL], field(2, c)?, field(0, p)?].concat());
    }
    o.extend([FOR, RSE, 1]);
    o.extend(relation(child, 2)?);
    o.push(BOOLEAN);
    o.extend(chain(AND, v));
    o.push(END);
    if action == RefAction::Cascade && !update {
        o.extend([ERASE, 2]);
    } else {
        o.extend([MODIFY, 2, 2, BEGIN]);
        for (i, (c, p)) in cols.iter().enumerate() {
            let v = match action {
                RefAction::Cascade => field(1, p)?,
                RefAction::SetDefault => [&[VARIABLE][..], &w(2 * i)?].concat(),
                _ => vec![NULL],
            };
            o.extend(assign(&v, &field(2, c)?));
        }
        o.push(END);
    }
    if update {
        o.extend([END, END, END]);
    }
    if action == RefAction::SetDefault {
        o.push(END);
    }
    Ok(Some(Gen::wrap(o)))
}

mod psql;
