//! Ligação de nomes, derivação de tipos e montagem do plano de consulta.

use crate::ast::*;
use crate::catalog::*;
use crate::charset;
use crate::error::*;
use crate::exec::Att;
use crate::funcs;
use crate::optimizer::{Join, Leaf};
use crate::plan::*;
use crate::value::*;
use std::collections::{BTreeSet, HashMap};
use std::sync::Arc;

pub type Typed = (Expr, Desc);

#[derive(Clone, Debug)]
pub struct Col {
    pub name: String,
    pub expr: Expr,
    pub desc: Desc,
    pub base: String,
    /// Oculta para `*` e nomes sem qualificação (USING/NATURAL).
    pub hidden: bool,
    /// Coluna de onde veio, em tabelas derivadas e CTEs; é o que os clientes recebem.
    pub origin: Option<Arc<OutCol>>,
}

#[derive(Clone, Debug)]
pub struct ItemC {
    pub alias: String,
    pub rel: String,
    pub owner: String,
    pub cols: Vec<Col>,
    pub slot: Option<Slot>,
    /// Só acessível com qualificador (NEW, OLD, cursores).
    pub qualified: bool,
}

struct AggCtx {
    keys: Vec<(Ex, Expr, Desc)>,
    slot: Slot,
    aggs: Vec<AggC>,
    active: bool,
    clause: &'static str,
}

struct WinCtx {
    slot: Slot,
    wins: Vec<WinC>,
    named: Vec<(String, Window)>,
    allowed: bool,
}

#[derive(Default)]
pub struct Scope {
    pub items: Vec<ItemC>,
    merged: Vec<(String, Expr, Desc)>,
    agg: Option<AggCtx>,
    win: Option<WinCtx>,
}

impl Scope {
    pub fn of(items: Vec<ItemC>) -> Scope {
        Scope { items, ..Default::default() }
    }
}

#[derive(Clone)]
struct CteEntry {
    name: String,
    cols: Vec<String>,
    query: Arc<Query>,
    recursive: bool,
    /// Preenchido enquanto se compila o membro recursivo.
    active: Option<(Slot, Vec<(String, Desc)>)>,
}

/// Assinatura de sub-rotina local.
#[derive(Clone, Debug)]
pub struct Sig {
    pub ins: Vec<Param>,
    pub outs: Vec<Param>,
    pub ret: Option<Param>,
}

#[derive(Default)]
struct Tail<'q> {
    order: &'q [OrderItem],
    skip: Option<&'q Ex>,
    first: Option<&'q Ex>,
    rows_to: Option<&'q (Ex, Ex)>,
    lock: bool,
    skip_locked: bool,
}
impl Tail<'_> {
    fn is_empty(&self) -> bool {
        self.order.is_empty() && self.skip.is_none() && self.first.is_none() && self.rows_to.is_none()
    }
}

pub struct Compiler<'a> {
    pub att: &'a Att,
    pub cat: Arc<Catalog>,
    pub src: &'a str,
    pub nslots: usize,
    pub params: Vec<Option<Desc>>,
    /// Coluna de destino dos `?` do tipo array: os clientes precisam dela para montar a fatia.
    pub array_params: HashMap<usize, (String, String)>,
    /// Parâmetros nomeados de EXECUTE STATEMENT.
    pub named: Option<Vec<String>>,
    pub scopes: Vec<Scope>,
    /// Variáveis PSQL por nível de rotina (0 = corrente).
    pub vars: Vec<HashMap<String, (usize, Desc)>>,
    pub locals: HashMap<String, (bool, Sig)>,
    ctes: Vec<CteEntry>,
    /// Cursores PSQL atualizáveis: fluxo e tabela.
    pub cursors: HashMap<String, (Slot, String)>,
    /// Verifica privilégios de acesso às tabelas citadas.
    pub check: bool,
    /// Rotina em nome da qual os privilégios são verificados.
    pub grantee: Option<(ObjKind, String)>,
    pub literal_cs: u8,
    /// Charset dos tipos de texto declarados sem um: o do banco no que fica guardado, o da
    /// conexão nos comandos avulsos.
    default_cs: u8,
    /// Linha e coluna de `src` no comando original.
    pub base: (u32, u32),
}

const fn d(ty: Ty) -> Desc {
    Desc::new(ty)
}

pub fn ex_children(e: &Ex) -> Vec<&Ex> {
    use Ex::*;
    match e {
        Null | Num(_) | Str(..) | Hex(..) | Bool(_) | Date(_) | Time(_) | Timestamp(_) | Param(_) | Name(_) | Var(_) | NextVal(_)
        | Exists(_) | Singular(_) | Sub(_) => vec![],
        Elem(a, v) => std::iter::once(&**a).chain(v).collect(),
        Neg(a) | Not(a) | IsNull(a) | InSub(a, _) | Quant(_, _, a, _) | Cast(a, ..) | Collate(a, _) | GenId(_, a) => vec![a],
        Bin(_, a, b) | Containing(a, b) | Starting(a, b) => vec![a, b],
        Between(a, b, c) => vec![a, b, c],
        Like(a, b, c) | Similar(a, b, c) => {
            let mut v: Vec<&Ex> = vec![a, b];
            v.extend(c.iter().map(|c| &**c));
            v
        }
        AtZone(a, b) => {
            let mut v: Vec<&Ex> = vec![a];
            v.extend(b.iter().map(|c| &**c));
            v
        }
        In(a, l) => std::iter::once(&**a).chain(l).collect(),
        Case(o, w, e) => {
            let mut v: Vec<&Ex> = o.iter().map(|c| &**c).collect();
            for (a, b) in w {
                v.push(a);
                v.push(b);
            }
            v.extend(e.iter().map(|c| &**c));
            v
        }
        Call(_, _, a) => a.iter().collect(),
        Agg(a) => {
            let mut v: Vec<&Ex> = a.args.iter().chain(&a.filter).collect();
            if let Some(w) = &a.over {
                v.extend(w.partition.iter().chain(w.order.iter().map(|o| &o.ex)));
            }
            v
        }
    }
}

pub fn has_agg(e: &Ex) -> bool {
    matches!(e, Ex::Agg(a) if a.over.is_none()) || ex_children(e).into_iter().any(has_agg)
}

/// Remove qualificadores, para reconhecer a mesma expressão escrita de formas diferentes.
fn same_shape(a: &Ex, b: &Ex) -> bool {
    match (a, b) {
        (Ex::Name(x), Ex::Name(y)) => x.last() == y.last(),
        _ => {
            let (x, y) = (ex_children(a), ex_children(b));
            std::mem::discriminant(a) == std::mem::discriminant(b)
                && x.len() == y.len()
                && x.iter().zip(&y).all(|(p, q)| same_shape(p, q))
                && match (a, b) {
                    (Ex::Bin(p, ..), Ex::Bin(q, ..)) => p == q,
                    (Ex::Call(p, n, _), Ex::Call(q, m, _)) => p == q && n == m,
                    (Ex::Cast(_, p), Ex::Cast(_, q)) => p == q,
                    _ if x.is_empty() => a == b,
                    _ => true,
                }
        }
    }
}

pub fn numeric_type(p: u8, dec: bool) -> Ty {
    match p {
        0..=4 if !dec => Ty::Short,
        0..=9 => Ty::Long,
        10..=18 => Ty::Int64,
        _ => Ty::Int128,
    }
}

/// Expressão só de parâmetros ainda sem tipo.
fn untyped(x: &Typed) -> bool {
    x.1.ty == Ty::Null && !matches!(x.0, Expr::Const(_))
}

/// DECODE vira um CASE com comparações "é igual ou ambos nulos".
fn decode(whens: &[(Ex, Ex)]) -> bool {
    matches!(whens.first(), Some((Ex::Bin(BinOp::Same, ..), _)))
}
/// Valor como o Firebird o passa a outra expressão de texto: o CASE simples sem o
/// preenchimento de CHAR e o ROUND na escala pedida.
fn unpadded((e, t): Typed) -> Typed {
    match (e, t.ty) {
        (Expr::Pad(a, _), Ty::Text(n)) => (*a, Desc { ty: Ty::Varying(n), ..t }),
        (Expr::Pad(a, _), _) => (*a, t),
        (e, _) => (e, t),
    }
}

/// Tipo comum de um conjunto de expressões.
pub fn unify(v: &[Desc], what: &str) -> Res<Desc> {
    let nullable = v.iter().any(|d| d.nullable);
    let v: Vec<Desc> = v.iter().copied().filter(|d| d.ty != Ty::Null).collect();
    let bad = || gds("sqlerr").n(-104).gds("dsql_datatypes_not_comparable").s("").s(what);
    let Some(&first) = v.first() else { return Ok(d(Ty::Text(1))) };
    if v.iter().any(Desc::is_array) {
        return Err(gds("sqlerr").n(-804).gds("dsql_datatype_err"));
    }
    if v.iter().all(|x| x.ty == first.ty && x.scale == first.scale && x.cs == first.cs) {
        let sub = v.iter().map(|x| x.sub).max().unwrap_or(0);
        return Ok(Desc { nullable, sub, ..first });
    }
    if let Some(b) = v.iter().find(|x| x.is_blob()) {
        let text = v.iter().any(|x| x.is_text() || x.ty == Ty::Blob(1));
        return Ok(Desc { nullable, ..if text { Desc { ty: Ty::Blob(1), ..*b } } else { *b } });
    }
    let texts: Vec<_> = v.iter().filter(|x| x.is_text()).collect();
    if !texts.is_empty() {
        let n = v.iter().map(Desc::text_len).max().unwrap_or(1);
        let cs = pick_cs(v.iter().filter(|x| x.is_text()));
        let all_char = v.iter().all(|x| matches!(x.ty, Ty::Text(_)));
        let coll = texts.iter().find(|x| x.cs == cs).map(|x| x.coll).unwrap_or_default();
        return Ok(Desc { nullable, coll, cs, ..d(if all_char { Ty::Text(n) } else { Ty::Varying(n) }) });
    }
    if v.iter().all(Desc::is_num) {
        if v.iter().any(Desc::is_dec) {
            let all16 = v.iter().all(|x| x.ty == Ty::Dec16);
            return Ok(d(if all16 { Ty::Dec16 } else { Ty::Dec34 }).null_if(nullable));
        }
        if v.iter().any(|x| !x.is_exact()) {
            return Ok(d(Ty::Double).null_if(nullable));
        }
        let rank = |t: Ty| match t {
            Ty::Short => 0,
            Ty::Long => 1,
            Ty::Int64 => 2,
            _ => 3,
        };
        let ty = v.iter().map(|x| x.ty).max_by_key(|t| rank(*t)).unwrap_or(Ty::Int64);
        let scale = v.iter().map(|x| x.scale).min().unwrap_or(0);
        let sub = v.iter().map(|x| x.sub).max().unwrap_or(0);
        let precision = v.iter().map(|x| x.precision).max().unwrap_or(0);
        return Ok(Desc { scale, sub, nullable, precision, ..d(ty) });
    }
    if v.iter().all(Desc::is_dt) {
        let tz = v.iter().any(|x| matches!(x.ty, Ty::TimeTz | Ty::TimestampTz));
        let time = v.iter().all(|x| matches!(x.ty, Ty::Time | Ty::TimeTz));
        if !time && v.iter().any(|x| matches!(x.ty, Ty::Time | Ty::TimeTz)) && v.iter().any(|x| x.ty == Ty::Date) {
            return Err(bad());
        }
        return Ok(d(match (time, tz) {
            (true, true) => Ty::TimeTz,
            (true, false) => Ty::Time,
            (false, true) => Ty::TimestampTz,
            _ => Ty::Timestamp,
        })
        .null_if(nullable));
    }
    Err(bad())
}

fn pick_cs<'d>(mut v: impl Iterator<Item = &'d Desc> + Clone) -> u8 {
    v.clone().find(|x| x.cs > charset::ASCII).or_else(|| v.clone().find(|x| x.cs != 0)).or_else(|| v.next()).map_or(0, |x| x.cs)
}

impl<'a> Compiler<'a> {
    pub fn new(att: &'a Att, cat: Arc<Catalog>, src: &'a str) -> Self {
        Compiler {
            att, cat, src, nslots: 0, params: vec![], array_params: HashMap::new(), named: None, scopes: vec![], vars: vec![], locals: HashMap::new(),
            ctes: vec![], cursors: HashMap::new(), check: true, grantee: None, literal_cs: att.cs.get(), default_cs: att.cs.get(), base: (1, 1),
        }
    }
    /// Para textos guardados no catálogo, que são UTF-8 e não dependem da conexão.
    pub fn stored(mut self) -> Self {
        self.stored_text();
        self
    }
    fn stored_text(&mut self) -> (u8, u8) {
        (std::mem::replace(&mut self.literal_cs, charset::UTF8), std::mem::replace(&mut self.default_cs, self.cat.charset))
    }
    pub fn slot(&mut self) -> Slot {
        self.nslots += 1;
        self.nslots - 1
    }
    /// ` At line x, column y` do primeiro uso de um nome no texto.
    fn at(&self, e: Error, name: &str) -> Error {
        if let Ok(t) = crate::lexer::lex(self.src) {
            if let Some(t) = t.iter().find(|t| matches!(&t.tok, crate::lexer::Tok::Id(s, _) if s == name)) {
                let (l, c) = crate::lexer::line_col(self.src, t.start);
                let c = if l == 1 { c + self.base.1 as i32 - 1 } else { c };
                let l = l + self.base.0 as i32 - 1;
                return e.gds("dsql_line_col_error").n(l).n(c);
            }
        }
        e
    }
    pub fn unknown_column(&self, n: &str) -> Error {
        self.unknown_col(&[n.to_string()])
    }
    fn unknown_col(&self, n: &[String]) -> Error {
        let e = dsql(-206).gds("dsql_field_err").gds("random").s(n.join("."));
        self.at(e, &n[0])
    }
    pub fn unknown_table(&self, n: &str) -> Error {
        self.at(dsql(-204).gds("dsql_relation_err").gds("random").s(n), n)
    }

    // ------------------------------------------------------------ tipos

    pub fn type_desc(&self, t: &TypeRef) -> Res<(Desc, Option<String>, bool)> {
        crate::array::check_dims(&t.dims)?;
        let cs_of = |c: &Option<String>| -> Res<u8> {
            match c {
                Some(n) => charset::by_name(n).ok_or_else(|| dsql(-204).gds("dsql_datatype_err").gds("charset_not_found").s(n)),
                None => Ok(self.default_cs),
            }
        };
        let mut dom = None;
        let mut nn = t.not_null;
        let mut x = match &t.spec {
            TypeSpec::SmallInt => d(Ty::Short),
            TypeSpec::Integer => d(Ty::Long),
            TypeSpec::BigInt => d(Ty::Int64),
            TypeSpec::Int128 => d(Ty::Int128),
            TypeSpec::Float => d(Ty::Float),
            TypeSpec::Double => d(Ty::Double),
            TypeSpec::Dec16 => d(Ty::Dec16),
            TypeSpec::Dec34 => d(Ty::Dec34),
            TypeSpec::Bool => d(Ty::Bool),
            TypeSpec::Date => d(Ty::Date),
            TypeSpec::Time(z) => d(if *z { Ty::TimeTz } else { Ty::Time }),
            TypeSpec::Timestamp(z) => d(if *z { Ty::TimestampTz } else { Ty::Timestamp }),
            TypeSpec::Numeric(p, s, dec) => Desc { sub: 1 + *dec as i16, precision: *p, ..Desc::scaled(numeric_type(*p, *dec), -(*s as i8)) },
            TypeSpec::Text(n, var, cs) => {
                let cs = cs_of(cs)?;
                let n = n.unwrap_or(1);
                if n * charset::bpc(cs) > 32767 - 2 * *var as u32 {
                    return Err(dsql(-842).gds("imp_exc").gds("field_name").s(n.to_string()));
                }
                let mut x = if *var { Desc::text(n, cs) } else { Desc::chars(n, cs) };
                if let Some(c) = self.cat.default_colls.get(&cs) {
                    x.coll = self.collation(cs, c)?;
                }
                x
            }
            TypeSpec::Blob(sub, cs) => Desc { cs: if *sub == 1 { cs_of(cs)? } else { 0 }, ..d(Ty::Blob(*sub)) },
            TypeSpec::Domain(n) | TypeSpec::TypeOf(n) => {
                let dm = self.cat.domains.get(n).ok_or_else(|| gds("dsql_error").gds("sqlerr").n(-607).gds("dsql_command_err").gds("dsql_domain_not_found").s(n))?;
                if let TypeSpec::Domain(_) = t.spec {
                    dom = Some(n.clone());
                    nn |= dm.not_null;
                }
                dm.desc
            }
            TypeSpec::ColumnOf(tb, c) => {
                let r = self.cat.relations.get(tb).ok_or_else(|| self.unknown_table(tb))?;
                r.field(c).ok_or_else(|| self.unknown_col(&[c.clone()]))?.desc
            }
        };
        x.nullable = true;
        if let Some(c) = &t.collate {
            x.coll = self.collation(x.cs, c)?;
        }
        if !t.dims.is_empty() {
            x = d(Ty::Array(crate::array::ArrayTy::new(x, t.dims.clone())));
        }
        Ok((x, dom, nn))
    }
    pub fn collation(&self, cs: u8, n: &str) -> Res<charset::Coll> {
        if let Some(c) = self.cat.collations.get(n).filter(|c| c.cs == cs) {
            return Ok(c.coll);
        }
        charset::coll_by_name(cs, n)
            .or_else(|| (cs == 0).then(|| charset::collations().iter().find(|c| c.name == n).map(|c| charset::coll_by_id(c.cs, c.id)))?)
            .ok_or_else(|| dsql(-204).gds("collation_not_found").s(n).s(charset::by_id(cs).name))
    }

    // ------------------------------------------------------------ conversões

    fn fold(&self, e: Expr) -> Expr {
        match &e {
            Expr::Cast(a, t) => {
                let Expr::Const(v) = &**a else { return e };
                // 'NOW', 'TODAY' e afins dependem do momento da execução.
                let stable = match v {
                    Value::Str(s) => !t.is_dt() || s.trim_start().starts_with(|c: char| c.is_ascii_digit()),
                    _ => true,
                };
                match (stable, cast(v, t, &self.att.sess())) {
                    (true, Ok(v)) => Expr::Const(v),
                    _ => e,
                }
            }
            _ => e,
        }
    }
    /// Converte uma expressão para outro tipo, sem custo quando a representação é a mesma.
    pub fn conv(&self, x: Typed, to: &Desc) -> Expr {
        let (e, from) = if to.is_text() || to.is_blob() { unpadded(x) } else { x };
        if let Expr::Const(Value::Null) = e {
            return e;
        }
        let mut e = e;
        if (from.is_text() || from.ty == Ty::Blob(1)) && (to.is_text() || to.ty == Ty::Blob(1)) && from.cs != to.cs && !from.is_blob() {
            // Constantes ASCII têm a mesma forma em qualquer charset.
            let ascii = matches!(&e, Expr::Const(Value::Str(s)) if s.is_ascii());
            if !ascii {
                e = Expr::Recode(Box::new(e), from.cs, to.cs);
            }
        }
        let same = match (from.ty, to.ty) {
            (Ty::Short, Ty::Short | Ty::Long | Ty::Int64 | Ty::Int128)
            | (Ty::Long, Ty::Long | Ty::Int64 | Ty::Int128)
            | (Ty::Int64, Ty::Int64 | Ty::Int128)
            | (Ty::Int128, Ty::Int128) => from.scale == to.scale,
            (Ty::Varying(a), Ty::Varying(b)) | (Ty::Text(a), Ty::Varying(b)) => a <= b && (from.cs == 1) == (to.cs == 1),
            (Ty::Text(a), Ty::Text(b)) => a == b && (from.cs == 1) == (to.cs == 1),
            (Ty::Blob(a), Ty::Blob(b)) => a == b && from.cs == to.cs,
            (Ty::Float, Ty::Double) => true,
            (a, b) => a == b,
        };
        if same || to.ty == Ty::Null {
            return e;
        }
        if from.ty == Ty::Float && to.is_text() {
            return Expr::FloatText(Box::new(e), *to);
        }
        self.fold(Expr::Cast(Box::new(e), *to))
    }
    pub fn unify_all(&self, v: Vec<Typed>, what: &str) -> Res<(Vec<Expr>, Desc)> {
        let t = unify(&v.iter().map(|x| x.1).collect::<Vec<_>>(), what)?;
        Ok((v.into_iter().map(|x| self.conv(x, &t)).collect(), t))
    }

    // ------------------------------------------------------------ nomes

    fn field(&mut self, n: &[String]) -> Res<Option<Typed>> {
        let name = n.last().cloned().unwrap_or_default();
        let qual = if n.len() > 1 { Some(n[0].as_str()) } else { None };
        for si in (0..self.scopes.len()).rev() {
            let s = &self.scopes[si];
            let mut hit: Option<Typed> = None;
            if qual.is_none() {
                if let Some(m) = s.merged.iter().find(|m| m.0 == name) {
                    hit = Some((m.1.clone(), m.2));
                }
            }
            if hit.is_none() {
                let mut found: Vec<(&ItemC, Typed)> = vec![];
                let mut known = false;
                for it in &s.items {
                    match qual {
                        Some(q) if it.alias != q => continue,
                        None if it.qualified => continue,
                        _ => known = true,
                    }
                    if name == "RDB$DB_KEY" || name == "RDB$RECORD_VERSION" {
                        if let Some(sl) = it.slot {
                            let t = if name == "RDB$DB_KEY" {
                                (Expr::DbKey(sl), Desc::chars(8, charset::OCTETS))
                            } else {
                                (Expr::RecVersion(sl), d(Ty::Int64))
                            };
                            found.push((it, t));
                        }
                        continue;
                    }
                    if let Some(c) = it.cols.iter().find(|c| c.name == name && (qual.is_some() || !c.hidden)) {
                        found.push((it, (c.expr.clone(), c.desc)));
                    }
                }
                if found.len() > 1 {
                    let nm = |i: &ItemC| if i.rel.is_empty() || i.rel == i.alias { format!("table {} ", i.alias) } else { format!("table {} ", i.rel) };
                    return Err(dsql(-204).gds("dsql_ambiguous_field_name").s(nm(found[0].0).trim_end()).s(nm(found[1].0)).gds("random").s(name));
                }
                hit = found.pop().map(|f| f.1);
                if hit.is_none() && known && qual.is_some() {
                    return Err(self.unknown_col(n));
                }
            }
            let Some((e, t)) = hit else { continue };
            if let Some(a) = &s.agg {
                if a.active {
                    if let Some(i) = a.keys.iter().position(|k| k.1 == e) {
                        return Ok(Some((Expr::Field(a.slot, i), t)));
                    }
                    if !matches!(e, Expr::Const(_)) {
                        let c = if a.clause == "HAVING clause" { "dsql_agg_having_err" } else { "dsql_agg_column_err" };
                        return Err(dsql(-104).gds(c).s(a.clause));
                    }
                }
            }
            return Ok(Some((e, t)));
        }
        Ok(None)
    }
    fn var(&mut self, n: &str) -> Option<Typed> {
        if let Some(names) = &mut self.named {
            let i = names.iter().position(|x| x == n).unwrap_or_else(|| {
                names.push(n.into());
                names.len() - 1
            });
            if self.params.len() <= i {
                self.params.resize(i + 1, None);
            }
            return Some((Expr::Param(i), d(Ty::Null)));
        }
        self.vars.iter().enumerate().find_map(|(k, m)| m.get(n).map(|(i, t)| (Expr::Var(k, *i), *t)))
    }

    // ------------------------------------------------------------ expressões

    /// Compila uma expressão booleana.
    pub fn cond(&mut self, e: &Ex) -> Res<Expr> {
        let (x, t) = self.ex(e, Some(&d(Ty::Bool)))?;
        if !matches!(t.ty, Ty::Bool | Ty::Null) {
            return Err(dsql(-104).gds("invalid_boolean_usage"));
        }
        Ok(x)
    }
    pub fn scalar(&mut self, e: &Ex) -> Res<Typed> {
        self.ex(e, None)
    }
    /// Expressão convertida para `to`.
    pub fn to(&mut self, e: &Ex, to: &Desc) -> Res<Expr> {
        let t = self.ex(e, Some(to))?;
        Ok(self.conv(t, to))
    }

    /// `hint` é o tipo assumido por um `?` nesta posição.
    pub fn ex(&mut self, e: &Ex, hint: Option<&Desc>) -> Res<Typed> {
        // Expressão idêntica a uma do GROUP BY.
        if let Some(i) = (0..self.scopes.len()).rev().find(|&i| self.scopes[i].agg.as_ref().is_some_and(|a| a.active)) {
            if !matches!(e, Ex::Name(_)) {
                let cand: Vec<usize> = self.scopes[i].agg.iter().flat_map(|a| a.keys.iter().enumerate()).filter(|(_, k)| !matches!(k.0, Ex::Name(_)) && same_shape(&k.0, e)).map(|(j, _)| j).collect();
                if !cand.is_empty() {
                    self.agg_active(i, false);
                    let r = self.ex_inner(e, hint);
                    self.agg_active(i, true);
                    if let (Ok((x, t)), Some(a)) = (r, &self.scopes[i].agg) {
                        if let Some(j) = cand.into_iter().find(|&j| a.keys[j].1 == x) {
                            return Ok((Expr::Field(a.slot, j), t));
                        }
                    }
                }
            }
        }
        self.ex_inner(e, hint)
    }
    fn agg_active(&mut self, i: usize, v: bool) {
        if let Some(a) = &mut self.scopes[i].agg {
            a.active = v;
        }
    }

    fn ex_inner(&mut self, e: &Ex, hint: Option<&Desc>) -> Res<Typed> {
        Ok(match e {
            Ex::Null => (Expr::Const(Value::Null), d(Ty::Null)),
            Ex::Num(s) => number(s)?,
            Ex::Str(s, cs) => {
                let c = match cs {
                    Some(n) => charset::by_name(n).ok_or_else(|| dsql(-204).gds("charset_not_found").s(n))?,
                    None => self.literal_cs,
                };
                let s = if c != self.literal_cs {
                    let raw = charset::encode(self.literal_cs, s).unwrap_or_else(|| s.as_bytes().to_vec());
                    charset::decode(c, &raw).ok_or_else(|| gds("malformed_string"))?
                } else {
                    s.clone()
                };
                let n = s.chars().count() as u32;
                let v = if c == charset::OCTETS { Value::Bytes(s.chars().map(|c| c as u8).collect()) } else { str_val(s) };
                (Expr::Const(v), Desc::chars(n, c).not_null())
            }
            Ex::Hex(b, Some(n)) => {
                let c = charset::by_name(n).ok_or_else(|| dsql(-204).gds("charset_not_found").s(n))?;
                let v = if c == charset::OCTETS { Value::Bytes(b.clone().into()) } else { str_val(charset::decode(c, b).ok_or_else(|| gds("malformed_string"))?) };
                let n = if let Value::Str(s) = &v { s.chars().count() } else { b.len() };
                (Expr::Const(v), Desc::chars(n as u32, c).not_null())
            }
            Ex::Hex(b, None) => (Expr::Const(Value::Bytes(b.clone().into())), Desc::chars(b.len() as u32, charset::OCTETS).not_null()),
            Ex::Bool(b) => (Expr::Const(Value::Bool(*b)), d(Ty::Bool).not_null()),
            Ex::Date(s) => self.dt_literal(s, &[Ty::Date])?,
            Ex::Time(s) => self.dt_literal(s, &[Ty::Time, Ty::TimeTz])?,
            Ex::Timestamp(s) => self.dt_literal(s, &[Ty::Timestamp, Ty::TimestampTz])?,
            Ex::Param(i) => {
                if self.params.len() <= *i {
                    self.params.resize(*i + 1, None);
                }
                let t = match (hint, self.params[*i]) {
                    (Some(h), None) if h.ty != Ty::Null => {
                        let t = h.null_if(true);
                        self.params[*i] = Some(t);
                        t
                    }
                    (_, Some(t)) => t,
                    _ => d(Ty::Null),
                };
                (Expr::Param(*i), t)
            }
            Ex::Name(n) => {
                if let Some(t) = self.field(n)? {
                    return Ok(t);
                }
                if n.len() == 1 && self.named.is_none() {
                    if let Some(t) = self.var(&n[0]) {
                        return Ok(t);
                    }
                    if n[0] == "VALUE" {
                        return Err(dsql(-901).gds("dsql_domain_err"));
                    }
                }
                return Err(self.unknown_col(n));
            }
            Ex::Elem(a, at) => {
                let (x, t) = self.scalar(a)?;
                let Ty::Array(ty) = t.ty else {
                    let n = if let Ex::Name(n) = &**a { n.last().cloned().unwrap_or_default() } else { String::new() };
                    return Err(dsql(-607).gds("dsql_only_can_subscript_array").s(n));
                };
                let at = at.iter().map(|i| self.to(i, &d(Ty::Long))).collect::<Res<_>>()?;
                (Expr::Elem(Box::new(x), at), ty.elem.null_if(true))
            }
            Ex::Var(n) => {
                let t = self.var(n).ok_or_else(|| self.unknown_col(&[n.clone()]))?;
                if let (Expr::Param(i), Some(h)) = (&t.0, hint) {
                    if self.params[*i].is_none() && h.ty != Ty::Null {
                        self.params[*i] = Some(h.null_if(true));
                    }
                    return Ok((t.0.clone(), self.params[*i].unwrap_or(t.1)));
                }
                t
            }
            Ex::Neg(a) => {
                let (x, t) = self.ex(a, hint)?;
                if t.is_text() {
                    return Err(gds("expression_eval_err").gds("dsql_nostring_neg_dial3"));
                }
                if !t.is_num() && t.ty != Ty::Null {
                    return Err(gds("expression_eval_err").gds("dsql_invalid_type_neg"));
                }
                (Expr::Neg(Box::new(x)), t)
            }
            Ex::Not(a) => {
                let (x, t) = self.ex(a, Some(&d(Ty::Bool)))?;
                if !matches!(t.ty, Ty::Bool | Ty::Null) {
                    return Err(dsql(-104).gds("invalid_boolean_usage"));
                }
                (Expr::Not(Box::new(x)), d(Ty::Bool).null_if(t.nullable))
            }
            Ex::IsNull(a) => (Expr::IsNull(Box::new(self.scalar(a)?.0)), d(Ty::Bool).not_null()),
            Ex::Bin(op, a, b) => self.binary(*op, a, b, hint)?,
            Ex::Between(a, l, h) => {
                let lo = self.binary(BinOp::Ge, a, l, None)?;
                let hi = self.binary(BinOp::Le, a, h, None)?;
                (Expr::And(Box::new(lo.0), Box::new(hi.0)), d(Ty::Bool).null_if(lo.1.nullable || hi.1.nullable))
            }
            Ex::Like(a, p, esc) => self.matching(Match::Like, a, p, esc.as_deref())?,
            Ex::Similar(a, p, esc) => self.matching(Match::Similar, a, p, esc.as_deref())?,
            Ex::Containing(a, p) => self.matching(Match::Containing, a, p, None)?,
            Ex::Starting(a, p) => self.matching(Match::Starting, a, p, None)?,
            Ex::In(a, l) => {
                let x = self.ex(a, None)?;
                let mut items = vec![];
                for i in l {
                    items.push(self.ex(i, Some(&x.1))?);
                }
                let x = if untyped(&x) { self.ex(a, items.first().map(|i| &i.1))? } else { x };
                let nullable = x.1.nullable || items.iter().any(|i| i.1.nullable);
                // Todos os itens comparáveis diretamente: lista simples; senão, cadeia de ORs.
                let mut pairs = vec![];
                let mut simple = true;
                let mut coll = x.1.coll;
                for i in items {
                    let (l, r, c) = self.comparable(x.clone(), i)?;
                    simple &= l == x.0;
                    coll = c;
                    pairs.push((l, r));
                }
                let e = if simple {
                    Expr::In(Box::new(x.0), pairs.into_iter().map(|p| p.1).collect(), coll)
                } else {
                    let mut it = pairs.into_iter().map(|(l, r)| Expr::Cmp(Cmp::Eq, Box::new(l), Box::new(r), coll));
                    let f = it.next().unwrap_or(Expr::Const(Value::Bool(false)));
                    it.fold(f, |a, b| Expr::Or(Box::new(a), Box::new(b)))
                };
                (e, d(Ty::Bool).null_if(nullable))
            }
            Ex::InSub(a, q) => return self.quant(BinOp::Eq, false, a, q),
            Ex::Quant(op, all, a, q) => return self.quant(*op, *all, a, q),
            Ex::Exists(q) => (Expr::Exists(Arc::new(self.subquery(q)?)), d(Ty::Bool).not_null()),
            Ex::Singular(q) => (Expr::Singular(Arc::new(self.subquery(q)?)), d(Ty::Bool).not_null()),
            Ex::Sub(q) => {
                let s = self.subquery(q)?;
                if s.outs.len() != 1 {
                    return Err(dsql(-104).gds("dsql_count_mismatch"));
                }
                let t = s.cols[0].desc.null_if(true);
                (Expr::Sub(Arc::new(s)), t)
            }
            Ex::Case(op, whens, els) => {
                let mut vals = vec![];
                let mut conds = vec![];
                // O tipo dos `?` vem do primeiro resultado conhecido.
                let mut h: Option<Desc> = None;
                for v in whens.iter().map(|w| &w.1).chain(els.as_deref()) {
                    if h.is_none() && !matches!(v, Ex::Param(_) | Ex::Null) {
                        h = Some(self.scalar(v)?.1);
                    }
                }
                let h = h.or(hint.copied());
                for (c, v) in whens {
                    conds.push(match op {
                        Some(o) => self.binary(BinOp::Eq, o, c, None)?.0,
                        None => self.cond(c)?,
                    });
                    vals.push(self.ex(v, h.as_ref())?);
                }
                vals.push(match els {
                    Some(e) => self.ex(e, h.as_ref())?,
                    None => (Expr::Const(Value::Null), d(Ty::Null)),
                });
                // No CASE simples (e no DECODE) o Firebird só preenche o CHAR na saída.
                let simple = op.is_some() || decode(whens);
                let t = unify(&vals.iter().map(|x| x.1).collect::<Vec<_>>(), if decode(whens) { "DECODE" } else { "CASE" })?;
                let to = if let (true, Ty::Text(n)) = (simple, t.ty) { Desc { ty: Ty::Varying(n), ..t } } else { t };
                let mut v: Vec<Expr> = vals.into_iter().map(|x| self.conv(x, &to)).collect();
                let els = v.pop().unwrap_or(Expr::Const(Value::Null));
                let e = Expr::Case(conds.into_iter().zip(v).collect(), Box::new(els));
                (if to.ty == t.ty { e } else { Expr::Pad(Box::new(e), t) }, t)
            }
            Ex::Cast(a, t) => {
                let (to, dom, _) = self.type_desc(t)?;
                let x = self.ex(a, Some(&to))?;
                let nullable = x.1.nullable;
                // Conversão explícita sempre aplica o tipo, mesmo com representação igual.
                let mut r = self.conv(x, &to);
                if let Some(n) = dom {
                    r = Expr::DomainCheck(Box::new(r), self.domain_check(&n)?);
                }
                (r, to.null_if(nullable))
            }
            Ex::Collate(a, n) => {
                let (x, mut t) = self.ex(a, hint)?;
                t.coll = self.collation(t.cs, n)?;
                (x, t)
            }
            Ex::AtZone(a, z) => {
                let x = self.scalar(a)?;
                let ty = if matches!(x.1.ty, Ty::Time | Ty::TimeTz) { Ty::TimeTz } else { Ty::TimestampTz };
                let t = d(ty).null_if(x.1.nullable);
                let x = self.conv(x, &t);
                let z = match z {
                    Some(z) => self.to(z, &Desc::text(63, 0))?,
                    None => Expr::Const(Value::Null),
                };
                (Expr::Func(funcs::at_zone(), vec![x, z], Arc::new((t, vec![t, Desc::text(63, 0)]))), t)
            }
            Ex::NextVal(g) => {
                let g = self.generator(g)?;
                (Expr::GenId(g.id, g.increment, None), d(Ty::Int64).null_if(false))
            }
            Ex::GenId(g, n) => {
                let g = self.generator(g)?;
                let n = self.to(n, &d(Ty::Int64))?;
                (Expr::GenId(g.id, g.increment, Some(Box::new(n))), d(Ty::Int64))
            }
            Ex::Agg(a) => self.aggregate(a)?,
            Ex::Call(pkg, n, args) => self.call(pkg.as_deref(), n, args, hint)?,
        })
    }

    fn generator(&self, n: &str) -> Res<Arc<Generator>> {
        let g = self.cat.generators.get(n).cloned().or_else(|| {
            // Geradores de sistema existem apenas para consulta.
            n.starts_with("RDB$").then(|| Arc::new(Generator { id: 0, name: n.into(), initial: 0, increment: 1, owner: "SYSDBA".into(), system: true, comment: None }))
        });
        let g = g.ok_or_else(|| dsql(-204).gds("gennotdef").s(n))?;
        if self.check && !g.system {
            self.att.check_access(&self.cat, self.grantee.as_ref(), 'G', ObjKind::Generator, n, &g.owner, None)?;
        }
        Ok(g)
    }

    fn dt_literal(&self, s: &str, tys: &[Ty]) -> Res<Typed> {
        let mut err = None;
        for t in tys {
            let t = d(*t);
            match cast(&str_val(s), &t, &self.att.sess()) {
                Ok(v) => return Ok((Expr::Const(v), t.not_null())),
                Err(e) => err = Some(e),
            }
        }
        Err(err.unwrap_or_else(|| conv_err(s)))
    }

    pub fn domain_check(&mut self, n: &str) -> Res<Arc<DomainCheck>> {
        let dm = self.cat.domains.get(n).cloned().ok_or_else(|| gds("dsql_domain_not_found").s(n))?;
        let check = match &dm.check {
            Some(t) => {
                let s = self.slot();
                let e = self.check_expr(t, vec![ItemC {
                    alias: String::new(), rel: String::new(), owner: String::new(), slot: None, qualified: false,
                    cols: vec![Col { name: "VALUE".into(), expr: Expr::Field(s, 0), desc: dm.desc, base: String::new(), hidden: false, origin: None }],
                }])?;
                Some((s, e))
            }
            None => None,
        };
        Ok(Arc::new(DomainCheck { name: n.into(), not_null: dm.not_null, check }))
    }
    /// Compila uma condição de metadados com um escopo próprio.
    pub fn check_expr(&mut self, text: &str, items: Vec<ItemC>) -> Res<Expr> {
        let ast = crate::parser::parse_expr(text)?;
        self.with_items(items, |c| c.cond(&ast))
    }

    fn quant(&mut self, op: BinOp, all: bool, a: &Ex, q: &Query) -> Res<Typed> {
        let s = self.subquery(q)?;
        if s.outs.len() != 1 {
            return Err(dsql(-104).gds("dsql_count_mismatch"));
        }
        let x = self.ex(a, Some(&s.cols[0].desc))?;
        let nullable = x.1.nullable || s.cols[0].desc.nullable;
        let sd = s.cols[0].desc;
        // Tipos diferentes: converte ambos os lados para o comum.
        let marker = Expr::Const(Value::Null);
        let (l, r, coll) = self.comparable(x.clone(), (Expr::Field(usize::MAX, 0), sd))?;
        let mut s = s;
        let mut rd = sd;
        if r != Expr::Field(usize::MAX, 0) {
            let to = match (&r, &l) {
                (Expr::Cast(_, t), _) => *t,
                _ => x.1,
            };
            let old = std::mem::replace(&mut s.outs[0], marker);
            s.outs[0] = self.conv((old, sd), &to);
            rd = to;
        }
        let ld = if l == x.0 { x.1 } else { rd };
        if op == BinOp::Eq && !all && s.cacheable {
            if let Some(mut c) = KeyClass::common(&ld, &rd) {
                if let KeyClass::Text(_) = c {
                    c = KeyClass::Text(coll);
                }
                return Ok((Expr::InSet(Box::new(l), Arc::new(s), c), d(Ty::Bool).null_if(nullable)));
            }
        }
        Ok((Expr::Quant(cmp_of(op), all, Box::new(l), Arc::new(s), coll), d(Ty::Bool).null_if(nullable)))
    }

    fn matching(&mut self, m: Match, a: &Ex, p: &Ex, esc: Option<&Ex>) -> Res<Typed> {
        let x = self.ex(a, Some(&Desc::text(255, self.att.cs.get())))?;
        let len = x.1.text_len().max(1);
        let y = self.ex(p, Some(&Desc { nullable: true, ..Desc::text(len, x.1.cs) }))?;
        let nullable = x.1.nullable || y.1.nullable;
        let coll = pick_coll(&x.1, &y.1);
        let text = |s: &Self, t: Typed, cs: u8| {
            if t.1.is_blob() || t.1.cs == charset::OCTETS && t.1.is_text() { return t.0; }
            let to = Desc::text(t.1.text_len().max(1), cs);
            s.conv(t, &to)
        };
        let cs = pick_cs([&x.1, &y.1].into_iter());
        let esc = match esc {
            Some(e) => Some(Box::new(self.to(e, &Desc::text(1, cs))?)),
            None => None,
        };
        let e = Expr::Match(m, Box::new(text(self, x, cs)), Box::new(text(self, y, cs)), esc, coll);
        Ok((e, d(Ty::Bool).null_if(nullable)))
    }

    /// Converte dois lados de uma comparação para tipos diretamente comparáveis.
    pub fn comparable(&self, a: Typed, b: Typed) -> Res<(Expr, Expr, charset::Coll)> {
        let coll = pick_coll(&a.1, &b.1);
        let (x, y) = (a.1, b.1);
        if x.ty == Ty::Null || y.ty == Ty::Null {
            return Ok((a.0, b.0, coll));
        }
        if x.is_array() || y.is_array() {
            return Err(gds("wish_list").gds("blobnotsup").s("compare"));
        }
        let texty = |t: &Desc| t.is_text() || t.is_blob();
        if texty(&x) && texty(&y) {
            // Só NONE guarda bytes crus; os demais charsets já estão em Unicode.
            if (x.cs == 0) != (y.cs == 0) && x.is_text() && y.is_text() && x.cs != 1 && y.cs != 1 {
                let raw = if x.cs == 0 { &a } else { &b };
                // Uma coluna NONE fica intacta, para que seus índices sirvam.
                let cs = if matches!(raw.0, Expr::Field(..)) { 0 } else { x.cs.max(y.cs) };
                let r = |s: &Self, t: Typed| {
                    let to = Desc { cs, ..t.1 };
                    s.conv(t, &to)
                };
                return Ok((r(self, a), r(self, b), coll));
            }
            return Ok((a.0, b.0, coll));
        }
        let target = |t: &Desc| -> Desc {
            if t.is_num() { d(Ty::Dec34) } else { t.null_if(true) }
        };
        if texty(&x) {
            let t = target(&y);
            return Ok((self.conv(a, &t), b.0, coll));
        }
        if texty(&y) {
            let t = target(&x);
            return Ok((a.0, self.conv(b, &t), coll));
        }
        if x.is_num() && y.is_num() || x.ty == y.ty {
            return Ok((a.0, b.0, coll));
        }
        if x.is_dt() && y.is_dt() {
            if matches!((x.ty, y.ty), (Ty::Date, Ty::Timestamp) | (Ty::Timestamp, Ty::Date)) {
                return Ok((a.0, b.0, coll));
            }
            let t = unify(&[x, y], "comparison").map_err(|_| conv_err("DATE/TIME"))?;
            return Ok((self.conv(a, &t), self.conv(b, &t), coll));
        }
        Err(conv_err(if x.is_num() || x.ty == Ty::Bool { "BOOLEAN" } else { "DATE" }))
    }

    /// Compila um par em que qualquer lado pode ser `?`.
    fn pair(&mut self, a: &Ex, b: &Ex, hint: Option<&Desc>) -> Res<(Typed, Typed)> {
        let x = self.ex(a, None)?;
        let y = self.ex(b, Some(&x.1))?;
        if !untyped(&x) {
            return Ok((x, y));
        }
        // Os dois lados sem tipo, como em `coluna = ? + ?`, recebem o do contexto.
        match hint.filter(|_| untyped(&y)) {
            Some(h) => Ok((self.ex(a, Some(h))?, self.ex(b, Some(h))?)),
            None => Ok((self.ex(a, Some(&y.1))?, y)),
        }
    }

    fn binary(&mut self, op: BinOp, a: &Ex, b: &Ex, hint: Option<&Desc>) -> Res<Typed> {
        match op {
            BinOp::And | BinOp::Or => {
                let (x, y) = (self.ex(a, Some(&d(Ty::Bool)))?, self.ex(b, Some(&d(Ty::Bool)))?);
                for t in [&x.1, &y.1] {
                    if !matches!(t.ty, Ty::Bool | Ty::Null) {
                        return Err(dsql(-104).gds("invalid_boolean_usage"));
                    }
                }
                let t = d(Ty::Bool).null_if(x.1.nullable || y.1.nullable);
                let (x, y) = (Box::new(x.0), Box::new(y.0));
                return Ok((if op == BinOp::And { Expr::And(x, y) } else { Expr::Or(x, y) }, t));
            }
            _ => {}
        }
        let hint = hint.filter(|h| !h.is_array() && !h.is_blob() && matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Concat));
        let (x, y) = self.pair(a, b, hint)?;
        let nullable = x.1.nullable || y.1.nullable;
        match op {
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Same => {
                let (l, r, c) = self.comparable(x, y)?;
                Ok((Expr::Cmp(cmp_of(op), Box::new(l), Box::new(r), c), d(Ty::Bool).null_if(nullable && op != BinOp::Same)))
            }
            BinOp::Concat => self.concat(x, y),
            _ => arith_type(op, x, y),
        }
    }

    fn concat(&mut self, x: Typed, y: Typed) -> Res<Typed> {
        let nullable = x.1.nullable || y.1.nullable;
        if x.1.is_blob() || y.1.is_blob() {
            let b = if x.1.is_blob() { x.1 } else { y.1 };
            let t = Desc { nullable, ..b };
            return Ok((Expr::Concat(Box::new(self.conv(x, &t)), Box::new(self.conv(y, &t)), t), t));
        }
        let texts: Vec<Desc> = [x.1, y.1].into_iter().filter(Desc::is_text).collect();
        let cs = if texts.iter().any(|t| t.cs == charset::OCTETS) { charset::OCTETS } else if texts.is_empty() { charset::ASCII } else { pick_cs(texts.iter()) };
        let coll = texts.iter().find(|t| t.cs == cs).map(|t| t.coll).unwrap_or_default();
        let part = |t: &Desc| Desc::text(t.text_len(), cs);
        let (tx, ty) = (part(&x.1), part(&y.1));
        let n = (x.1.text_len() + y.1.text_len()).min(65533 / charset::bpc(cs));
        let t = Desc { nullable, coll, ..Desc::text(n, cs) };
        Ok((Expr::Concat(Box::new(self.conv(x, &tx)), Box::new(self.conv(y, &ty)), t), t))
    }

    /// Um array usado como valor simples: só o nulo se converte.
    fn no_array(&self, x: Typed) -> Typed {
        if !x.1.is_array() {
            return x;
        }
        let t = Desc::text(x.1.text_len(), charset::ASCII);
        (self.conv(x, &t), t)
    }

    // ------------------------------------------------------------ chamadas

    fn call(&mut self, pkg: Option<&str>, n: &str, args: &[Ex], hint: Option<&Desc>) -> Res<Typed> {
        if pkg.is_none() {
            if let Some(v) = self.ctx_var(n, args)? {
                return Ok(v);
            }
            if let Some(v) = self.special(n, args, hint)? {
                return Ok(v);
            }
            if !self.locals.contains_key(n) {
                if let Some(f) = funcs::lookup(funcs::canonical(n)) {
                    return self.builtin(f, args, hint);
                }
            }
        }
        let (r, ins, ret) = self.routine(pkg, n, true)?;
        let ret = ret.ok_or_else(|| dsql(-804).gds("dsql_function_err").gds("random").s(n))?;
        let args = self.args(&ins, args, n, true)?;
        Ok((Expr::Call(r, args, ret.desc), ret.desc.null_if(!ret.not_null)))
    }

    /// Localiza uma rotina armazenada ou local e confere o privilégio EXECUTE.
    #[allow(clippy::type_complexity)]
    pub fn routine(&self, pkg: Option<&str>, n: &str, func: bool) -> Res<(RoutineRef, Vec<Param>, Option<Param>)> {
        if pkg.is_none() {
            if let Some((_, s)) = self.locals.get(n).filter(|l| l.0 == func) {
                return Ok((RoutineRef::Local(n.into()), s.ins.clone(), s.ret.clone()));
            }
        }
        let m = if func { &self.cat.functions } else { &self.cat.procedures };
        // Dentro de um pacote, nomes simples resolvem primeiro no próprio pacote.
        let mut keys = vec![];
        match (pkg, &self.grantee) {
            (Some(p), _) => keys.push(format!("{p}.{n}")),
            (None, Some((ObjKind::Package, p))) => {
                keys.push(format!("{p}.{n}"));
                keys.push(n.to_string());
            }
            _ => keys.push(n.to_string()),
        }
        let r = keys.iter().find_map(|k| m.get(k).map(|r| (k.clone(), r)));
        let Some((key, r)) = r else {
            let full = pkg.map_or(n.to_string(), |p| format!("{p}.{n}"));
            let e = if func { dsql(-804).gds("dsql_function_err") } else { dsql(-204).gds("dsql_procedure_err") };
            let e = e.gds("random").s(&full);
            return Err(if func { e } else { self.at(e, pkg.unwrap_or(n)) });
        };
        let own = matches!(&self.grantee, Some((ObjKind::Package, p)) if r.package.as_ref() == Some(p));
        if r.private && !own {
            return Err(gds(if func { "private_function" } else { "private_procedure" }).s(&r.name).s(r.package.as_deref().unwrap_or("")));
        }
        if self.check && !own {
            let (k, o) = match &r.package {
                Some(p) => (ObjKind::Package, p.as_str()),
                None => (if func { ObjKind::Function } else { ObjKind::Procedure }, n),
            };
            self.att.check_access(&self.cat, self.grantee.as_ref(), 'X', k, o, &r.owner, None)?;
        }
        Ok((RoutineRef::Stored(key), r.ins.clone(), r.ret.clone()))
    }

    /// Argumentos convertidos para os tipos declarados, completados com os padrões.
    pub fn args(&mut self, ins: &[Param], args: &[Ex], n: &str, func: bool) -> Res<Vec<Expr>> {
        let need = ins.iter().filter(|p| p.default.is_none()).count();
        if args.len() > ins.len() || args.len() < need {
            return Err(if func {
                gds("dsql_error").gds("fun_param_mismatch").s(n)
            } else {
                gds("dsql_error").gds("prcmismat").s(n)
            });
        }
        let mut v = vec![];
        for (i, p) in ins.iter().enumerate() {
            v.push(match (args.get(i), &p.default) {
                (Some(a), _) => self.to(a, &p.desc)?,
                (None, Some(t)) => {
                    let a = crate::parser::parse_expr(t)?;
                    let cs = self.stored_text();
                    let r = self.to(&a, &p.desc);
                    (self.literal_cs, self.default_cs) = cs;
                    r?
                }
                _ => Expr::Const(Value::Null),
            });
        }
        Ok(v)
    }

    fn builtin(&mut self, f: &'static funcs::FuncDef, args: &[Ex], hint: Option<&Desc>) -> Res<Typed> {
        if args.len() < f.min || args.len() > f.max {
            return Err(gds("funmismat").s(f.name));
        }
        let crypt = matches!(f.name, "ENCRYPT" | "DECRYPT") || f.name.starts_with("RSA_");
        let mut v = vec![];
        for (i, a) in args.iter().enumerate() {
            let textual = matches!(f.hint, Ty::Varying(_)) || i == 0 && matches!(f.name, "SUBSTRING" | "LEFT" | "RIGHT" | "LPAD" | "RPAD") || i == 2 && matches!(f.name, "LPAD" | "RPAD");
            let h = if crypt && textual {
                Desc::text(64, charset::OCTETS).not_null()
            } else if textual {
                hint.filter(|h| h.is_text()).copied().unwrap_or(Desc::text(255, self.att.cs.get()))
            } else {
                d(f.hint)
            };
            let x = self.ex(a, Some(&h))?;
            let x = self.no_array(x);
            v.push(if x.1.is_text() { unpadded(x) } else { x });
        }
        if matches!(f.name, "BASE64_ENCODE" | "BASE64_DECODE" | "HEX_ENCODE" | "HEX_DECODE") && !(v[0].1.is_text() || v[0].1.is_blob()) {
            return Err(gds("tom_strblob"));
        }
        // Funções de texto com argumentos em charsets diferentes trabalham no do primeiro.
        if matches!(f.name, "POSITION" | "REPLACE" | "OVERLAY" | "LPAD" | "RPAD" | "TRIM") {
            let cs = pick_cs(v.iter().map(|x| &x.1).filter(|t| t.is_text()));
            for x in &mut v {
                if x.1.is_text() && x.1.cs != cs && x.1.cs != 1 && cs != 1 {
                    let to = Desc { cs, ..x.1 };
                    *x = (self.conv(x.clone(), &to), to);
                }
            }
        }
        if matches!(f.name, "MAXVALUE" | "MINVALUE") {
            let n = v.len();
            let (e, t) = self.unify_all(v, f.name)?;
            return Ok((Expr::Func(f, e, Arc::new((t, vec![t; n]))), t));
        }
        if matches!(f.name, "DATEADD" | "FIRST_DAY" | "LAST_DAY") {
            let i = v.len() - 1;
            if v[i].1.is_text() {
                v[i] = (self.conv(v[i].clone(), &d(Ty::Timestamp)), d(Ty::Timestamp));
            }
        }
        let mut descs: Vec<Desc> = v.iter().map(|x| x.1).collect();
        // Argumento `?` sem tipo ou NULL literal: assume o tipo sugerido.
        for t in &mut descs {
            if t.ty == Ty::Null {
                *t = if crypt { Desc::text(1, charset::OCTETS) } else { d(f.hint) };
            }
        }
        let mut t = (f.ty)(&descs);
        if matches!(f.name, "LPAD" | "RPAD") {
            if let Ty::Varying(_) = t.ty {
                let max = 32765 / charset::bpc(t.cs);
                let n = match &v[1].0 {
                    Expr::Const(x) => x.to_i64().unwrap_or(0).clamp(1, max as i64) as u32,
                    _ => max,
                };
                t.ty = Ty::Varying(n);
            }
        }
        if let ("SUBSTRING", Ty::Varying(n), Some(Expr::Const(x @ Value::Int(..)))) = (f.name, t.ty, v.get(2).map(|x| &x.0)) {
            t.ty = Ty::Varying(x.to_i64().unwrap_or(0).clamp(0, n as i64) as u32);
        }
        if f.name == "EXTRACT" {
            if let Expr::Const(Value::Str(p)) = &v[0].0 {
                t = funcs::extract_desc(p);
                if v[1].1.is_text() || v[1].1.is_num() || v[1].1.ty == Ty::Bool {
                    return Err(gds("expression_eval_err").gds("sysf_invalid_diff_dtime").s("EXTRACT"));
                }
            }
        }
        if f.name == "CRYPT_HASH" {
            if let Expr::Const(Value::Str(p)) = &v[1].0 {
                let n = match &**p {
                    "MD5" => 16,
                    "SHA1" => 20,
                    "SHA3_224" => 28,
                    "SHA256" | "SHA3_256" => 32,
                    "SHA3_384" => 48,
                    _ => 64,
                };
                t = Desc::text(n, charset::OCTETS);
            }
        }
        t.nullable = if f.max == 0 || !f.strict { t.nullable } else { v.iter().any(|x| x.1.nullable) || f.name.starts_with("RDB$") };
        let e = v.into_iter().map(|x| x.0).collect();
        let r = Expr::Func(f, e, Arc::new((t, descs)));
        // O resultado traz a escala pedida; a do tipo só aparece fora de textos.
        let scaled = matches!(f.name, "ROUND" | "TRUNC") && (t.scale < 0 && t.is_exact() || t.ty == Ty::Double);
        Ok((if scaled { Expr::Pad(Box::new(r), t) } else { r }, t))
    }

    fn ctx_var(&mut self, n: &str, args: &[Ex]) -> Res<Option<Typed>> {
        let prec = |dflt: u8| -> u8 {
            match args.first() {
                Some(Ex::Num(s)) => s.parse().unwrap_or(dflt),
                _ => dflt,
            }
        };
        let name = Desc::text(63, charset::UTF8).not_null();
        let (v, t) = match n {
            "CURRENT_DATE" => (CtxVar::Date, d(Ty::Date).not_null()),
            "CURRENT_TIME" => (CtxVar::Time(prec(0)), d(Ty::TimeTz).not_null()),
            "CURRENT_TIMESTAMP" => (CtxVar::Timestamp(prec(3)), d(Ty::TimestampTz).not_null()),
            "LOCALTIME" => (CtxVar::LocalTime(prec(0)), d(Ty::Time).not_null()),
            "LOCALTIMESTAMP" => (CtxVar::LocalTimestamp(prec(3)), d(Ty::Timestamp).not_null()),
            "CURRENT_USER" | "USER" => (CtxVar::User, name),
            "CURRENT_ROLE" => (CtxVar::Role, name),
            "CURRENT_CONNECTION" => (CtxVar::Connection, d(Ty::Int64).not_null()),
            "CURRENT_TRANSACTION" => (CtxVar::Transaction, d(Ty::Int64).not_null()),
            "ROW_COUNT" => (CtxVar::RowCount, d(Ty::Long).not_null()),
            "SQLCODE" => (CtxVar::SqlCode, d(Ty::Long).not_null()),
            "GDSCODE" => (CtxVar::GdsCode, d(Ty::Long).not_null()),
            "SQLSTATE" => (CtxVar::SqlState, Desc::chars(5, charset::ASCII).not_null()),
            "INSERTING" => (CtxVar::Inserting, d(Ty::Bool).not_null()),
            "UPDATING" => (CtxVar::Updating, d(Ty::Bool).not_null()),
            "DELETING" => (CtxVar::Deleting, d(Ty::Bool).not_null()),
            "RESETTING" => (CtxVar::Resetting, d(Ty::Bool).not_null()),
            "RDB$ERROR" => {
                let Some(Ex::Str(p, _)) = args.first() else { return Ok(None) };
                match p.as_str() {
                    "GDSCODE" => (CtxVar::GdsCode, d(Ty::Long)),
                    "SQLCODE" => (CtxVar::SqlCode, d(Ty::Long)),
                    "SQLSTATE" => (CtxVar::SqlState, Desc::chars(5, charset::ASCII)),
                    "EXCEPTION" => (CtxVar::ErrException, Desc::text(63, charset::UTF8)),
                    "MESSAGE" => (CtxVar::ErrMessage, Desc::text(1024, charset::UTF8)),
                    _ => return Err(self.unknown_col(&[p.clone()])),
                }
            }
            _ => return Ok(None),
        };
        Ok(Some((Expr::Ctx(v), t)))
    }

    fn special(&mut self, n: &str, args: &[Ex], hint: Option<&Desc>) -> Res<Option<Typed>> {
        let b = |e: &Ex| Box::new(e.clone());
        Ok(Some(match (n, args) {
            ("COALESCE", [_, _, ..]) => {
                let mut h: Option<Desc> = None;
                for a in args {
                    if h.is_none() && !matches!(a, Ex::Param(_) | Ex::Null) {
                        h = Some(self.scalar(a)?.1);
                    }
                }
                let h = h.or(hint.copied());
                let v = args.iter().map(|a| self.ex(a, h.as_ref())).collect::<Res<Vec<_>>>()?;
                let nullable = v.iter().all(|x| x.1.nullable);
                let (e, t) = self.unify_all(v, "COALESCE")?;
                (Expr::Coalesce(e), t.null_if(nullable))
            }
            ("NULLIF", [x, y]) => {
                let c = self.binary(BinOp::Eq, x, y, None)?.0;
                let v = self.scalar(x)?;
                (Expr::Case(vec![(c, Expr::Const(Value::Null))], Box::new(v.0)), v.1.null_if(true))
            }
            ("IIF", [c, x, y]) => self.ex(&Ex::Case(None, vec![(c.clone(), x.clone())], Some(b(y))), hint)?,
            ("DECODE", [x, rest @ ..]) if rest.len() >= 2 => {
                let whens = rest.chunks_exact(2).map(|p| (Ex::Bin(BinOp::Same, b(x), b(&p[0])), p[1].clone())).collect();
                let els = if rest.len() % 2 == 1 { rest.last().map(b) } else { None };
                self.ex(&Ex::Case(None, whens, els), hint)?
            }
            _ => return Ok(None),
        }))
    }

    // ------------------------------------------------------------ agregadas e janelas

    fn agg_c(&mut self, a: &Agg) -> Res<AggC> {
        let mut args = vec![];
        let mut ds = vec![];
        for (i, x) in a.args.iter().enumerate() {
            let h = if a.name == "NTILE" || i == 1 && matches!(a.name.as_str(), "LAG" | "LEAD" | "NTH_VALUE") { d(Ty::Int64) } else { ds.first().copied().unwrap_or(d(Ty::Double)) };
            let mut x = self.ex(x, Some(&h))?;
            if a.distinct {
                sortable(&x.1)?;
            }
            if a.name != "COUNT" {
                x = self.no_array(x);
            }
            let (e, t) = x;
            args.push(e);
            ds.push(t);
        }
        let want = match a.name.as_str() {
            "COUNT" => 0..=1,
            "ROW_NUMBER" | "RANK" | "DENSE_RANK" | "PERCENT_RANK" | "CUME_DIST" => 0..=0,
            "LAG" | "LEAD" => 1..=3,
            "LIST" => 1..=2,
            "NTH_VALUE" | "CORR" | "COVAR_POP" | "COVAR_SAMP" => 2..=2,
            n if n.starts_with("REGR_") => 2..=2,
            _ => 1..=1,
        };
        if !want.contains(&args.len()) {
            return Err(dsql(-804).gds("funmismat").s(&a.name));
        }
        let a0 = ds.first().copied().unwrap_or(d(Ty::Int64));
        let num = || -> Res<()> {
            if a0.is_num() || matches!(a0.ty, Ty::Null | Ty::Text(_) | Ty::Varying(_)) { Ok(()) } else { Err(gds("expression_eval_err").gds("dsql_agg2_wrongarg").s(&a.name)) }
        };
        let desc = match a.name.as_str() {
            "COUNT" | "ROW_NUMBER" | "RANK" | "DENSE_RANK" | "NTILE" => d(Ty::Int64).not_null(),
            "REGR_COUNT" => d(Ty::Int64).not_null(),
            "PERCENT_RANK" | "CUME_DIST" => d(Ty::Double).not_null(),
            "SUM" => {
                num()?;
                match a0.ty {
                    Ty::Short | Ty::Long => Desc { ty: Ty::Int64, ..a0 },
                    Ty::Int64 | Ty::Int128 => Desc { ty: Ty::Int128, ..a0 },
                    Ty::Dec16 | Ty::Dec34 => d(Ty::Dec34),
                    _ => d(Ty::Double),
                }
            }
            "AVG" => {
                num()?;
                match a0.ty {
                    Ty::Short | Ty::Long | Ty::Int64 => Desc { ty: Ty::Int64, ..a0 },
                    Ty::Int128 | Ty::Dec16 | Ty::Dec34 => a0,
                    _ => d(Ty::Double),
                }
            }
            "MIN" | "MAX" | "LAG" | "LEAD" | "FIRST_VALUE" | "LAST_VALUE" | "NTH_VALUE" => a0,
            "LIST" => Desc { cs: if a0.is_text() || a0.is_blob() { a0.cs } else { charset::ASCII }, ..d(if a0.ty == Ty::Blob(0) { Ty::Blob(0) } else { Ty::Blob(1) }) },
            _ => {
                num()?;
                if ds.iter().any(Desc::is_dec) { d(Ty::Dec34) } else { d(Ty::Double) }
            }
        };
        let nn = matches!(a.name.as_str(), "COUNT" | "ROW_NUMBER" | "RANK" | "DENSE_RANK" | "NTILE" | "PERCENT_RANK" | "CUME_DIST" | "REGR_COUNT");
        // LAG/LEAD: valor padrão no tipo do primeiro argumento.
        if args.len() == 3 {
            let e = args.remove(2);
            args.push(self.conv((e, ds[2]), &a0));
        }
        if a.name == "LIST" {
            if let (Some(_), true) = (args.get(1), args.len() == 2) {
                let e = args.remove(1);
                args.push(self.conv((e, ds[1]), &Desc::text(ds[1].text_len().max(1), desc.cs)));
            }
            let e = args.remove(0);
            args.insert(0, if a0.is_blob() { e } else { self.conv((e, a0), &Desc::text(a0.text_len(), desc.cs)) });
        }
        let filter = match &a.filter {
            Some(f) => Some(self.cond(f)?),
            None => None,
        };
        Ok(AggC { name: a.name.clone(), args, arg_desc: ds, distinct: a.distinct, filter, desc: desc.null_if(!nn) })
    }

    /// Tipo do resultado de uma função agregada cujos argumentos já estão em escopo.
    pub fn agg_desc(&mut self, a: &Agg) -> Res<Desc> {
        Ok(self.agg_c(a)?.desc)
    }

    fn aggregate(&mut self, a: &Agg) -> Res<Typed> {
        let where_err = || dsql(-104).gds("dsql_agg_where_err");
        if let Some(w) = &a.over {
            return self.window_fn(a, w);
        }
        // Escopo de agregação mais interno ativo.
        let i = (0..self.scopes.len()).rev().find(|&i| self.scopes[i].agg.as_ref().is_some_and(|x| x.active)).ok_or_else(where_err)?;
        if a.args.iter().any(has_agg) {
            return Err(dsql(-104).gds("dsql_agg_nested_err"));
        }
        self.agg_active(i, false);
        let c = self.agg_c(a);
        self.agg_active(i, true);
        let c = c?;
        let Some(x) = &mut self.scopes[i].agg else { return Err(where_err()) };
        let t = c.desc;
        x.aggs.push(c);
        // As chaves vêm antes das agregadas no registro de saída.
        Ok((Expr::Field(x.slot, x.keys.len() + x.aggs.len() - 1), t))
    }

    fn window_fn(&mut self, a: &Agg, w: &Window) -> Res<Typed> {
        let last = self.scopes.len().wrapping_sub(1);
        let allowed = self.scopes.last().and_then(|s| s.win.as_ref()).is_some_and(|w| w.allowed);
        if !allowed {
            return Err(dsql(-104).gds("dsql_agg_where_err"));
        }
        let mut w = w.clone();
        let mut guard = 0;
        while let Some(b) = w.base.take() {
            let named = self.scopes[last].win.as_ref().and_then(|x| x.named.iter().find(|n| n.0 == b)).map(|n| n.1.clone());
            let n = named.ok_or_else(|| dsql(-833).gds("dsql_window_not_found").s(&b))?;
            if !w.partition.is_empty() {
                return Err(dsql(-833).gds("dsql_window_cant_overr_part").s(&b));
            }
            if !w.order.is_empty() && !n.order.is_empty() {
                return Err(dsql(-833).gds("dsql_window_cant_overr_order").s(&b));
            }
            w.partition = n.partition;
            if w.order.is_empty() {
                w.order = n.order;
            }
            w.frame = w.frame.or(n.frame);
            w.base = n.base;
            guard += 1;
            if guard > 100 {
                return Err(dsql(-833).gds("dsql_window_not_found").s(&b));
            }
        }
        if let Some(x) = &mut self.scopes[last].win {
            x.allowed = false;
        }
        let r = (|| -> Res<WinC> {
            let agg = self.agg_c(a)?;
            let mut partition = vec![];
            for p in &w.partition {
                let (e, t) = self.scalar(p)?;
                sortable(&t)?;
                partition.push((e, KeyClass::of(&t)));
            }
            let mut order = vec![];
            for o in &w.order {
                let x = self.scalar(&o.ex)?;
                order.push(sort_key(x, o)?);
            }
            let rank = matches!(a.name.as_str(), "ROW_NUMBER" | "RANK" | "DENSE_RANK" | "PERCENT_RANK" | "CUME_DIST" | "NTILE" | "LAG" | "LEAD");
            let b = |s: &mut Self, b: &Bound| -> Res<BoundC> {
                Ok(match b {
                    Bound::UnboundedPreceding => BoundC::UnboundedPreceding,
                    Bound::Current => BoundC::Current,
                    Bound::UnboundedFollowing => BoundC::UnboundedFollowing,
                    Bound::Preceding(e) => BoundC::Preceding(s.ex(e, Some(&d(Ty::Int64)))?.0),
                    Bound::Following(e) => BoundC::Following(s.ex(e, Some(&d(Ty::Int64)))?.0),
                })
            };
            let (rows, start, end, exclude) = match &w.frame {
                Some(f) if !rank => {
                    let offs = |b: &Bound| matches!(b, Bound::Preceding(_) | Bound::Following(_));
                    if !f.rows && order.len() != 1 && (offs(&f.start) || offs(&f.end)) {
                        return Err(dsql(-104).gds("dsql_window_range_multi_key"));
                    }
                    (f.rows, b(self, &f.start)?, b(self, &f.end)?, f.exclude)
                }
                _ => (false, BoundC::UnboundedPreceding, BoundC::Current, Exclude::None),
            };
            Ok(WinC { agg, partition, order, rows, start, end, exclude, from_last: a.from_last })
        })();
        let Some(x) = &mut self.scopes[last].win else { return Err(dsql(-104)) };
        x.allowed = true;
        let c = r?;
        let t = c.agg.desc;
        x.wins.push(c);
        Ok((Expr::Field(x.slot, x.wins.len() - 1), t))
    }

    // ------------------------------------------------------------ consultas

    /// Subconsulta que enxerga os escopos correntes.
    pub fn subquery(&mut self, q: &Query) -> Res<SelectC> {
        // Uma agregada dentro da subconsulta pertence a ela.
        let saved: Vec<Option<bool>> = self.scopes.iter().map(|s| s.win.as_ref().map(|w| w.allowed)).collect();
        for s in &mut self.scopes {
            if let Some(w) = &mut s.win {
                w.allowed = false;
            }
        }
        let r = self.query(q);
        for (s, a) in self.scopes.iter_mut().zip(saved) {
            if let (Some(w), Some(a)) = (&mut s.win, a) {
                w.allowed = a;
            }
        }
        r
    }

    pub fn query(&mut self, q: &Query) -> Res<SelectC> {
        let mark = self.nslots;
        let (plan, outs, cols, target) = self.query_parts(q)?;
        Ok(self.finish(mark, plan, outs, cols, target, q.lock))
    }
    pub fn finish(&self, mark: Slot, plan: Plan, outs: Vec<Expr>, cols: Vec<OutCol>, target: Option<(Slot, Arc<Relation>)>, lock: bool) -> SelectC {
        let mut refs = BTreeSet::new();
        let mut volatile = false;
        outs.iter().for_each(|e| {
            e.slots(&mut refs);
            volatile |= e.volatile();
        });
        plan.visit(&mut |p| {
            for e in p.exprs() {
                e.slots(&mut refs);
                volatile |= e.volatile();
            }
            match p {
                Plan::RecRef { slot, .. } => {
                    refs.insert(*slot);
                }
                Plan::Proc { .. } => volatile = true,
                _ => {}
            }
        });
        let free: Vec<Slot> = refs.into_iter().filter(|s| *s < mark).collect();
        SelectC { plan: Arc::new(plan), outs, cols, cacheable: free.is_empty() && !volatile, volatile, free, target, lock }
    }

    #[allow(clippy::type_complexity)]
    fn query_parts(&mut self, q: &Query) -> Res<(Plan, Vec<Expr>, Vec<OutCol>, Option<(Slot, Arc<Relation>)>)> {
        let nctes = self.ctes.len();
        for c in &q.with {
            if self.ctes[nctes..].iter().any(|x| x.name == c.name) {
                return Err(dsql(-104).gds("dsql_token_unk_err").n(1).n(1));
            }
            let recursive = q.recursive && refers_to(&c.query.body, &c.name);
            self.ctes.push(CteEntry { name: c.name.clone(), cols: c.cols.clone(), query: Arc::new(c.query.clone()), recursive, active: None });
        }
        let t = Tail { order: &q.order, skip: q.skip.as_ref(), first: q.first.as_ref(), rows_to: q.rows_to.as_ref(), lock: q.lock, skip_locked: q.skip_locked };
        let r = self.body(&q.body, &t);
        self.ctes.truncate(nctes);
        r
    }

    pub fn limit(&mut self, p: Plan, skip: Option<&Ex>, first: Option<&Ex>, to: Option<&(Ex, Ex)>) -> Res<Plan> {
        if skip.is_none() && first.is_none() && to.is_none() {
            return Ok(p);
        }
        let h = d(Ty::Int64);
        // Os limites não enxergam as colunas da consulta.
        let save = std::mem::take(&mut self.scopes);
        let c = |s: &mut Self, e: Option<&Ex>| e.map(|e| s.to(e, &h)).transpose();
        let r = match to {
            Some((a, b)) => (c(self, Some(a)), c(self, Some(b)), true),
            None => (c(self, skip), c(self, first), false),
        };
        self.scopes = save;
        Ok(Plan::Limit { child: Arc::new(p), skip: r.0?, first: r.1?, to: r.2 })
    }

    #[allow(clippy::type_complexity)]
    fn body(&mut self, b: &Body, t: &Tail) -> Res<(Plan, Vec<Expr>, Vec<OutCol>, Option<(Slot, Arc<Relation>)>)> {
        match b {
            Body::Select(s) => self.select(s, t),
            Body::Paren(q) if t.is_empty() => self.query_parts(q),
            Body::Paren(q) => {
                let (p, outs, cols, _) = self.query_parts(q)?;
                let (slot, p) = self.project(p, outs);
                self.outer_tail(p, slot, cols, t)
            }
            Body::Union(..) => {
                let mut parts = vec![];
                let distinct = self.flatten_union(b, &mut parts);
                let mut done = vec![];
                for x in &parts {
                    done.push(self.body(x, &Tail::default())?);
                }
                let n = done[0].1.len();
                if done.iter().any(|x| x.1.len() != n) {
                    return Err(dsql(-104).gds("dsql_count_mismatch"));
                }
                let mut descs = vec![];
                for i in 0..n {
                    let ds: Vec<Desc> = done.iter().map(|x| x.2[i].desc).collect();
                    descs.push(unify(&ds, "UNION")?);
                }
                let slot = self.slot();
                let mut cols = vec![];
                let mut plans = vec![];
                for (p, outs, cs, _) in done {
                    if cols.is_empty() {
                        cols = cs.iter().zip(&descs).map(|(c, d)| OutCol { desc: *d, ..c.clone() }).collect();
                    }
                    let exprs = outs.into_iter().zip(&cs).zip(&descs).map(|((e, c), d)| self.conv((e, c.desc), d)).collect();
                    plans.push(Arc::new(Plan::Project { child: Arc::new(p), exprs, slot }));
                }
                // `a UNION ALL b UNION c`: elimina duplicatas do que está à esquerda do último DISTINCT.
                let mut p = match distinct {
                    Some(k) => {
                        let rest = plans.split_off(k + 1);
                        let dp = Plan::Distinct { child: Arc::new(Plan::Concat(plans)), slot, classes: descs.iter().map(KeyClass::of).collect() };
                        if rest.is_empty() { dp } else { Plan::Concat(std::iter::once(Arc::new(dp)).chain(rest).collect()) }
                    }
                    None => Plan::Concat(plans),
                };
                if let Plan::Concat(v) = &mut p {
                    if v.len() == 1 {
                        p = Plan::Limit { child: v.remove(0), skip: None, first: None, to: false };
                    }
                }
                self.outer_tail(p, slot, cols, t)
            }
        }
    }
    /// Achata a árvore de UNION; devolve a posição do último membro unido com DISTINCT.
    fn flatten_union<'q>(&self, b: &'q Body, out: &mut Vec<&'q Body>) -> Option<usize> {
        if let Body::Union(l, r, all) = b {
            let k = self.flatten_union(l, out);
            out.push(r);
            return if *all { k } else { Some(out.len() - 1) };
        }
        out.push(b);
        None
    }
    fn project(&mut self, p: Plan, exprs: Vec<Expr>) -> (Slot, Plan) {
        let slot = self.slot();
        (slot, Plan::Project { child: Arc::new(p), exprs, slot })
    }
    /// ORDER BY e limites sobre um resultado já projetado.
    #[allow(clippy::type_complexity)]
    fn outer_tail(&mut self, mut p: Plan, slot: Slot, cols: Vec<OutCol>, t: &Tail) -> Res<(Plan, Vec<Expr>, Vec<OutCol>, Option<(Slot, Arc<Relation>)>)> {
        if !t.order.is_empty() {
            let item = ItemC {
                alias: String::new(), rel: String::new(), owner: String::new(), slot: None, qualified: false,
                cols: cols.iter().enumerate().map(|(i, c)| Col { name: c.alias.clone(), expr: Expr::Field(slot, i), desc: c.desc, base: String::new(), hidden: false, origin: None }).collect(),
            };
            self.scopes.push(Scope { items: vec![item], ..Default::default() });
            let mut keys = vec![];
            for o in t.order {
                let x = match ordinal(&o.ex) {
                    Some(n) => (Expr::Field(slot, self.ordinal_pos(n, cols.len(), "ORDER BY")?), cols[n - 1].desc),
                    None => self.scalar(&o.ex)?,
                };
                keys.push(sort_key(x, o)?);
            }
            self.scopes.pop();
            p = Plan::Sort { child: Arc::new(p), keys, slots: vec![slot] };
        }
        p = self.limit(p, t.skip, t.first, t.rows_to)?;
        let outs = (0..cols.len()).map(|i| Expr::Field(slot, i)).collect();
        Ok((p, outs, cols, None))
    }
    fn ordinal_pos(&self, n: usize, len: usize, c: &str) -> Res<usize> {
        if n == 0 || n > len { Err(dsql(-104).gds("dsql_column_pos_err").s(c)) } else { Ok(n - 1) }
    }

    #[allow(clippy::type_complexity)]
    fn select(&mut self, s: &Select, t: &Tail) -> Res<(Plan, Vec<Expr>, Vec<OutCol>, Option<(Slot, Arc<Relation>)>)> {
        self.scopes.push(Scope::default());
        let r = self.select_inner(s, t);
        self.scopes.pop();
        r
    }

    #[allow(clippy::type_complexity, clippy::too_many_lines)]
    fn select_inner(&mut self, s: &Select, t: &Tail) -> Res<(Plan, Vec<Expr>, Vec<OutCol>, Option<(Slot, Arc<Relation>)>)> {
        let me = self.scopes.len() - 1;
        let mut joins = vec![];
        for f in &s.from {
            joins.push(self.from(f)?);
        }
        let mut conds = vec![];
        if let Some(w) = &s.filter {
            conjuncts(self.cond(w)?, &mut conds);
        }
        // Tabela única: candidata a cursor atualizável.
        let mut target = match joins.as_slice() {
            [Join::Leaf(Leaf { slot, rel: Some(r), .. })] if r.kind != RelKind::System => Some((*slot, r.clone())),
            _ => None,
        };
        let mut plan = self.optimize(Join::Inner(joins, conds))?;

        // Expande `*`.
        let mut items: Vec<(Option<&Ex>, Option<Typed>, OutCol)> = vec![];
        for it in &s.items {
            match it {
                Item::Star => {
                    let sc = &self.scopes[me];
                    if sc.items.is_empty() {
                        return Err(dsql(-104).gds("dsql_token_unk_err").n(1).n(8).gds("random").s("*"));
                    }
                    for (n, e, t) in &sc.merged {
                        items.push((None, Some((e.clone(), *t)), out_col(n, n, *t)));
                    }
                    for i in sc.items.iter().filter(|i| !i.qualified) {
                        for c in i.cols.iter().filter(|c| !c.hidden) {
                            items.push((None, Some((c.expr.clone(), c.desc)), col_out(i, c)));
                        }
                    }
                }
                Item::TableStar(a) => {
                    let sc = &self.scopes[me];
                    let i = sc.items.iter().find(|i| i.alias == *a).ok_or_else(|| self.unknown_col(&[a.clone(), "*".into()]))?;
                    for c in &i.cols {
                        items.push((None, Some((c.expr.clone(), c.desc)), col_out(i, c)));
                    }
                }
                Item::Ex(e, alias) => {
                    let mut o = out_col("", "", d(Ty::Null));
                    if let Some(a) = alias {
                        o.alias = a.clone();
                    }
                    items.push((Some(e), None, o));
                }
            }
        }

        // Um item referido por nome ou posição.
        let by_alias = |n: &str| s.items.iter().find_map(|i| match i {
            Item::Ex(e, Some(a)) if a == n => Some(e),
            _ => None,
        });
        let grouped = !s.group.is_empty();
        let aggregated = grouped || s.having.is_some() || items.iter().any(|i| i.0.is_some_and(has_agg)) || t.order.iter().any(|o| has_agg(&o.ex));
        if aggregated {
            target = None;
            let mut keys: Vec<(Ex, Expr, Desc)> = vec![];
            for g in &s.group {
                if has_agg(g) {
                    return Err(dsql(-104).gds("dsql_agg_group_err"));
                }
                let mut ast = g.clone();
                let x = match (ordinal(g), g) {
                    (Some(n), _) => {
                        let k = self.ordinal_pos(n, items.len(), "GROUP BY")?;
                        match (&items[k].0, &items[k].1) {
                            (Some(e), _) => {
                                ast = (*e).clone();
                                self.scalar(e)?
                            }
                            (_, Some(t)) => t.clone(),
                            _ => return Err(dsql(-104)),
                        }
                    }
                    (_, Ex::Name(n)) if n.len() == 1 => match self.field(n)? {
                        Some(x) => x,
                        None => match by_alias(&n[0]) {
                            Some(e) => {
                                ast = e.clone();
                                self.scalar(e)?
                            }
                            None => return Err(self.unknown_col(n)),
                        },
                    },
                    _ => self.scalar(g)?,
                };
                sortable(&x.1)?;
                keys.push((ast, x.0, x.1));
            }
            let slot = self.slot();
            self.scopes[me].agg = Some(AggCtx { keys, slot, aggs: vec![], active: true, clause: "select list" });
        }
        let win_slot = self.slot();
        self.scopes[me].win = Some(WinCtx { slot: win_slot, wins: vec![], named: s.windows.clone(), allowed: true });

        let mut outs: Vec<Expr> = vec![];
        let mut cols: Vec<OutCol> = vec![];
        for (e, ready, mut o) in items {
            let x = match (e, ready) {
                (Some(e), _) => {
                    let x = self.ex(e, None)?;
                    self.name_out(e, &mut o, &x.0);
                    x
                }
                (_, Some(x)) => {
                    if aggregated {
                        // `*` com agrupamento: cada coluna deve ser chave.
                        let a = self.scopes[me].agg.as_ref();
                        let k = a.and_then(|a| a.keys.iter().position(|k| k.1 == x.0).map(|i| (a.slot, i)));
                        let (sl, i) = k.ok_or_else(|| dsql(-104).gds("dsql_agg_column_err").s("select list"))?;
                        (Expr::Field(sl, i), x.1)
                    } else {
                        x
                    }
                }
                _ => return Err(dsql(-104)),
            };
            // NULL sem tipo é descrito como CHAR(1).
            o.desc = if x.1.ty == Ty::Null && !matches!(x.0, Expr::Param(_)) { d(Ty::Text(1)) } else { x.1 };
            outs.push(x.0);
            cols.push(o);
        }
        self.set_clause(me, "HAVING clause");
        let having = match &s.having {
            Some(h) => {
                if let Some(w) = &mut self.scopes[me].win {
                    w.allowed = false;
                }
                let r = self.cond(h)?;
                if let Some(w) = &mut self.scopes[me].win {
                    w.allowed = true;
                }
                Some(r)
            }
            None => None,
        };
        self.set_clause(me, "ORDER BY clause");
        let mut keys = vec![];
        for o in t.order {
            let x = if let Some(n) = ordinal(&o.ex) {
                let k = self.ordinal_pos(n, outs.len(), "ORDER BY")?;
                (outs[k].clone(), cols[k].desc)
            } else {
                let alias = match &o.ex {
                    Ex::Name(n) if n.len() == 1 => s.items.iter().any(|i| matches!(i, Item::Ex(_, Some(a)) if *a == n[0])).then(|| cols.iter().position(|c| c.alias == n[0])).flatten(),
                    _ => None,
                };
                match alias {
                    Some(k) => (outs[k].clone(), cols[k].desc),
                    None => self.scalar(&o.ex)?,
                }
            };
            keys.push(sort_key(x, o)?);
        }

        let sc = std::mem::take(&mut self.scopes[me]);
        if let Some(a) = sc.agg {
            let keys = a.keys.into_iter().map(|k| (k.1, KeyClass::of(&k.2))).collect();
            if let (false, [x]) = (grouped, a.aggs.as_slice()) {
                let max = x.name == "MAX";
                if (max || x.name == "MIN") && !x.distinct && x.filter.is_none() {
                    let k = SortKey { expr: x.args[0].clone(), class: KeyClass::of(&x.arg_desc[0]), desc: max, nulls_first: !max };
                    // O extremo é o primeiro valor não nulo na ordem do índice.
                    if !max {
                        plan = Plan::Filter(Arc::new(plan), Expr::Not(Box::new(Expr::IsNull(Box::new(x.args[0].clone())))));
                    }
                    if self.index_order(&mut plan, &[k]) {
                        plan = Plan::Limit { child: Arc::new(plan), skip: None, first: Some(Expr::Const(int(1))), to: false };
                    }
                }
            }
            plan = Plan::Agg { child: Arc::new(plan), keys, aggs: a.aggs, slot: a.slot, grouped };
        }
        if let Some(h) = having {
            plan = Plan::Filter(Arc::new(plan), h);
        }
        let local = |p: &Plan| {
            let mut o = BTreeSet::new();
            p.slots(&mut o);
            o.into_iter().collect::<Vec<_>>()
        };
        if let Some(w) = sc.win.filter(|w| !w.wins.is_empty()) {
            target = None;
            let slots = local(&plan);
            plan = Plan::Window { child: Arc::new(plan), wins: w.wins, slot: w.slot, slots };
        }
        if s.distinct {
            target = None;
            cols.iter().try_for_each(|c| sortable(&c.desc))?;
            let classes = cols.iter().map(|c| KeyClass::of(&c.desc)).collect();
            let old = std::mem::take(&mut outs);
            let (slot, p) = self.project(plan, old.clone());
            plan = Plan::Distinct { child: Arc::new(p), slot, classes };
            for k in &mut keys {
                let i = old.iter().position(|o| *o == k.expr).ok_or_else(|| dsql(-104).gds("order_by_err"))?;
                k.expr = Expr::Field(slot, i);
            }
            outs = (0..old.len()).map(|i| Expr::Field(slot, i)).collect();
        }
        if t.lock {
            let Some((slot, rel)) = target.clone().filter(|t| t.1.kind != RelKind::External) else {
                return Err(dsql(-104).gds("dsql_wlock_simple"));
            };
            plan = Plan::Lock { child: Arc::new(plan), slot, rel, skip_locked: t.skip_locked };
        }
        if !keys.is_empty() && !self.index_order(&mut plan, &keys) {
            let slots = local(&plan);
            plan = Plan::Sort { child: Arc::new(plan), keys, slots };
        }
        let inner = s.first.is_some() || s.skip.is_some();
        if inner && (t.first.is_some() || t.skip.is_some() || t.rows_to.is_some()) {
            return Err(dsql(-104).gds("dsql_firstskip_rows"));
        }
        plan = if inner { self.limit(plan, s.skip.as_ref(), s.first.as_ref(), None)? } else { self.limit(plan, t.skip, t.first, t.rows_to)? };
        Ok((plan, outs, cols, target))
    }

    /// Lista de saída no escopo corrente, sem agregação (RETURNING).
    pub fn out_items(&mut self, items: &[Item]) -> Res<(Vec<Expr>, Vec<OutCol>)> {
        let (mut outs, mut cols) = (vec![], vec![]);
        for i in items {
            match i {
                Item::Ex(e, a) => {
                    let x = self.scalar(e)?;
                    let mut o = out_col("", a.as_deref().unwrap_or(""), d(Ty::Null));
                    self.name_out(e, &mut o, &x.0);
                    o.desc = if x.1.ty == Ty::Null && !matches!(x.0, Expr::Param(_)) { d(Ty::Text(1)) } else { x.1 };
                    outs.push(x.0);
                    cols.push(o);
                }
                _ => {
                    let sc = self.scopes.last().map(|s| s.items.as_slice()).unwrap_or_default();
                    let it = match i {
                        Item::TableStar(a) => sc.iter().find(|i| i.alias == *a),
                        _ => sc.first(),
                    };
                    let it = it.ok_or_else(|| self.unknown_col(&["*".into()]))?;
                    for c in &it.cols {
                        outs.push(c.expr.clone());
                        cols.push(col_out(it, c));
                    }
                }
            }
        }
        Ok((outs, cols))
    }

    fn set_clause(&mut self, i: usize, c: &'static str) {
        if let Some(a) = &mut self.scopes[i].agg {
            a.clause = c;
        }
    }

    /// Nome e apelido de saída de uma expressão.
    fn name_out(&self, e: &Ex, o: &mut OutCol, x: &Expr) {
        let mut e = e;
        while let Ex::Collate(a, _) | Ex::Elem(a, _) = e {
            e = a;
        }
        let n = match e {
            Ex::Name(n) => {
                let c = n.last().cloned().unwrap_or_default();
                o.name = c.clone();
                for s in self.scopes.iter().rev() {
                    let hit = s.items.iter().filter(|i| n.len() == 1 && !i.qualified || n.len() > 1 && i.alias == n[0]).find_map(|i| i.cols.iter().find(|x| x.name == c).map(|x| (i, x)));
                    if let Some((i, x)) = hit {
                        let alias = std::mem::take(&mut o.alias);
                        *o = col_out(i, x);
                        o.alias = if alias.is_empty() { c.clone() } else { alias };
                        break;
                    }
                }
                if o.alias.is_empty() {
                    o.alias = if c == "RDB$DB_KEY" { "DB_KEY".into() } else { c.clone() };
                }
                if c == "RDB$DB_KEY" { "DB_KEY".into() } else { o.name.clone() }
            }
            Ex::Null | Ex::Num(_) | Ex::Str(..) | Ex::Hex(..) | Ex::Bool(_) | Ex::Date(_) | Ex::Time(_) | Ex::Timestamp(_) => "CONSTANT".into(),
            Ex::Bin(op, ..) => match op {
                BinOp::Add => "ADD",
                BinOp::Sub => "SUBTRACT",
                BinOp::Mul => "MULTIPLY",
                BinOp::Div => "DIVIDE",
                BinOp::Concat => "CONCATENATION",
                _ => "",
            }
            .into(),
            Ex::Case(..) => "CASE".into(),
            Ex::Cast(..) => "CAST".into(),
            Ex::AtZone(..) => "AT".into(),
            Ex::NextVal(_) => "NEXT_VALUE".into(),
            Ex::GenId(..) => "GEN_ID".into(),
            Ex::Agg(a) => a.name.clone(),
            Ex::Call(_, n, _) => match n.as_str() {
                "IIF" | "NULLIF" => "CASE".into(),
                "CURRENT_USER" | "USER" => "USER".into(),
                "CURRENT_ROLE" => "ROLE".into(),
                "SUBSTRING_SIMILAR" => "SUBSTRING".into(),
                "CEILING" | "DECODE" => n.clone(),
                n => funcs::canonical(n).to_string(),
            },
            Ex::Var(n) => n.clone(),
            Ex::Sub(q) => {
                if let Expr::Sub(s) = x {
                    let c = &s.cols[0];
                    (o.relation, o.rel_alias, o.owner) = (c.relation.clone(), c.rel_alias.clone(), c.owner.clone());
                }
                let mut b = &q.body;
                loop {
                    match b {
                        Body::Union(l, ..) => b = l,
                        Body::Paren(q) => b = &q.body,
                        Body::Select(s) => {
                            if let Some(Item::Ex(e, a)) = s.items.first() {
                                let mut x = out_col("", "", d(Ty::Null));
                                self.name_out(e, &mut x, &Expr::Const(Value::Null));
                                break a.clone().unwrap_or(x.name);
                            }
                            break String::new();
                        }
                    }
                }
            }
            _ => String::new(),
        };
        o.name = n.clone();
        if o.alias.is_empty() {
            o.alias = n;
        }
    }

    // ------------------------------------------------------------ FROM

    fn add_item(&mut self, i: ItemC) -> Res<()> {
        let Some(s) = self.scopes.last_mut() else { return Ok(()) };
        if !i.alias.is_empty() && s.items.iter().any(|x| x.alias == i.alias) {
            return Err(dsql(-204).gds("alias_conflict_err").s(&i.alias));
        }
        s.items.push(i);
        Ok(())
    }

    /// Item de escopo para uma tabela lida em `slot`.
    pub fn table_item(rel: &Relation, slot: Slot, alias: &str) -> ItemC {
        ItemC {
            alias: alias.into(),
            rel: rel.name.clone(),
            owner: rel.owner.clone(),
            slot: Some(slot),
            qualified: false,
            cols: rel
                .fields
                .iter()
                .map(|f| Col { name: f.name.clone(), expr: field_expr(f, slot), desc: f.desc.null_if(!f.not_null), base: rel.name.clone(), hidden: false, origin: None })
                .collect(),
        }
    }
    /// Expande colunas calculadas, compiladas contra o próprio registro.
    pub fn computed(&mut self, rel: &Arc<Relation>, item: &mut ItemC) -> Res<()> {
        for f in rel.fields.iter().filter(|f| f.computed.is_some()) {
            let mut plain = item.clone();
            plain.qualified = false;
            let e = self.meta_expr(f.computed.as_deref().unwrap_or(""), vec![plain], &f.desc)?;
            if let Some(c) = item.cols.iter_mut().find(|c| c.name == f.name) {
                c.expr = e;
            }
        }
        Ok(())
    }
    /// Compila com apenas o registro de `rel` em escopo e sem verificar privilégios.
    pub fn isolated<T>(&mut self, rel: &Arc<Relation>, slot: Slot, f: impl FnOnce(&mut Self) -> Res<T>) -> Res<T> {
        let mut item = Self::table_item(rel, slot, &rel.name);
        self.computed(rel, &mut item)?;
        self.with_items(vec![item], f)
    }
    pub fn with_items<T>(&mut self, items: Vec<ItemC>, f: impl FnOnce(&mut Self) -> Res<T>) -> Res<T> {
        let save = std::mem::replace(&mut self.scopes, vec![Scope { items, ..Default::default() }]);
        let vars = std::mem::take(&mut self.vars);
        let named = self.named.take();
        let chk = std::mem::replace(&mut self.check, false);
        let cs = self.stored_text();
        let r = f(self);
        (self.literal_cs, self.default_cs) = cs;
        self.scopes = save;
        self.vars = vars;
        self.named = named;
        self.check = chk;
        r
    }
    /// Compila uma expressão guardada nos metadados, convertida para `to`.
    pub fn meta_expr(&mut self, text: &str, items: Vec<ItemC>, to: &Desc) -> Res<Expr> {
        let ast = crate::parser::parse_expr(text)?;
        self.with_items(items, |c| c.to(&ast, to))
    }

    pub fn relation(&self, n: &str) -> Option<Arc<Relation>> {
        self.cat.relations.get(n).or_else(|| system_relations().get(n)).cloned()
    }

    pub fn from(&mut self, f: &From) -> Res<Join> {
        match f {
            From::Table { pkg: None, name, args: None, alias } => {
                let a = alias.clone().unwrap_or_else(|| name.clone());
                if let Some(i) = self.ctes.iter().rposition(|c| c.name == *name) {
                    return self.cte(i, &a);
                }
                if let Some(rel) = self.relation(name) {
                    return self.relation_leaf(rel, &a);
                }
                if self.cat.procedures.contains_key(name) || self.locals.get(name).is_some_and(|l| !l.0) {
                    return self.proc_leaf(None, name, &[], &a);
                }
                Err(self.unknown_table(name))
            }
            From::Table { pkg, name, args, alias } => {
                let a = alias.clone().unwrap_or_else(|| name.clone());
                self.proc_leaf(pkg.as_deref(), name, args.as_deref().unwrap_or(&[]), &a)
            }
            From::Derived { query, alias, cols, lateral } => {
                let hidden = if *lateral { None } else { self.scopes.pop() };
                let r = self.derived(query, alias.as_deref().unwrap_or(""), cols);
                if let Some(s) = hidden {
                    self.scopes.push(s);
                }
                let (j, item) = r?;
                self.add_item(item)?;
                Ok(j)
            }
            From::Join { left, right, kind, cond } => {
                let base = self.scopes.last().map_or(0, |s| s.items.len());
                let l = self.from(left)?;
                let mid = self.scopes.last().map_or(0, |s| s.items.len());
                let r = self.from(right)?;
                let mut on = vec![];
                match cond {
                    JoinCond::On(e) => {
                        // ON só enxerga os itens desta junção.
                        let mut outer = vec![];
                        if let Some(s) = self.scopes.last_mut() {
                            outer = s.items.drain(..base).collect();
                        }
                        let c = self.cond(e);
                        if let Some(s) = self.scopes.last_mut() {
                            s.items.splice(0..0, outer);
                        }
                        conjuncts(c?, &mut on);
                    }
                    JoinCond::None => {}
                    JoinCond::Natural | JoinCond::Using(_) => {
                        let Some(s) = self.scopes.last() else { return Err(dsql(-104)) };
                        let vis = |r: std::ops::Range<usize>| -> Vec<Col> { s.items[r].iter().flat_map(|i| i.cols.iter().filter(|c| !c.hidden).cloned()).collect() };
                        let (mut lc, rc) = (vis(base..mid), vis(mid..s.items.len()));
                        lc.extend(s.merged.iter().map(|m| Col { name: m.0.clone(), expr: m.1.clone(), desc: m.2, base: String::new(), hidden: false, origin: None }));
                        let names: Vec<String> = match cond {
                            JoinCond::Using(n) => n.clone(),
                            _ => lc.iter().map(|c| c.name.clone()).filter(|n| rc.iter().any(|c| c.name == *n)).collect(),
                        };
                        for n in names {
                            let find = |v: &[Col]| v.iter().find(|c| c.name == n).cloned().ok_or_else(|| self.unknown_col(&[n.clone()]));
                            let (a, b) = (find(&lc)?, find(&rc)?);
                            let (x, y, c) = self.comparable((a.expr.clone(), a.desc), (b.expr.clone(), b.desc))?;
                            on.push(Expr::Cmp(Cmp::Eq, Box::new(x), Box::new(y), c));
                            let m = match kind {
                                JoinKind::Inner | JoinKind::Left => (a.expr, a.desc),
                                JoinKind::Right => (b.expr, b.desc),
                                JoinKind::Full => {
                                    let (v, t) = self.unify_all(vec![(a.expr, a.desc), (b.expr, b.desc)], "JOIN")?;
                                    (Expr::Coalesce(v), t)
                                }
                            };
                            if let Some(s) = self.scopes.last_mut() {
                                s.merged.retain(|x| x.0 != n);
                                s.merged.push((n.clone(), m.0, m.1));
                                for i in &mut s.items[base..] {
                                    i.cols.iter_mut().filter(|c| c.name == n).for_each(|c| c.hidden = true);
                                }
                            }
                        }
                    }
                }
                // O lado opcional passa a admitir nulos.
                if let Some(s) = self.scopes.last_mut() {
                    let n = s.items.len();
                    let rs: &[std::ops::Range<usize>] = match kind {
                        JoinKind::Inner => &[],
                        JoinKind::Left => &[mid..n],
                        JoinKind::Right => &[base..mid],
                        JoinKind::Full => &[base..n],
                    };
                    for r in rs {
                        for i in &mut s.items[r.clone()] {
                            i.cols.iter_mut().for_each(|c| c.desc.nullable = true);
                        }
                    }
                }
                Ok(match kind {
                    JoinKind::Inner => Join::Inner(vec![l, r], on),
                    JoinKind::Left => Join::Left(Box::new(l), Box::new(r), on),
                    JoinKind::Right => Join::Left(Box::new(r), Box::new(l), on),
                    JoinKind::Full => Join::Full(Box::new(l), Box::new(r), on),
                })
            }
        }
    }

    pub fn relation_leaf(&mut self, rel: Arc<Relation>, alias: &str) -> Res<Join> {
        if self.check && rel.kind != RelKind::System {
            self.att.check_access(&self.cat, self.grantee.as_ref(), 'S', ObjKind::Table, &rel.name, &rel.owner, None)?;
        }
        if let Some(v) = &rel.view {
            // Visões usam os privilégios do dono sobre as tabelas de base.
            let q = crate::parser::parse_query(&v.text)?;
            let chk = std::mem::replace(&mut self.check, false);
            let scopes = std::mem::take(&mut self.scopes);
            let ctes = std::mem::take(&mut self.ctes);
            let vars = std::mem::take(&mut self.vars);
            let cs = self.stored_text();
            let r = self.derived(&q, alias, &[]);
            (self.literal_cs, self.default_cs) = cs;
            self.check = chk;
            self.scopes = scopes;
            self.ctes = ctes;
            self.vars = vars;
            let (j, mut item) = r?;
            for (c, f) in item.cols.iter_mut().zip(&rel.fields) {
                c.name = f.name.clone();
                c.base = rel.name.clone();
            }
            item.rel = rel.name.clone();
            item.cols.iter_mut().for_each(|c| c.origin = None);
            item.owner = rel.owner.clone();
            self.add_item(item)?;
            return Ok(j);
        }
        let slot = self.slot();
        let mut item = Self::table_item(&rel, slot, alias);
        self.computed(&rel, &mut item)?;
        self.add_item(item)?;
        Ok(Join::Leaf(Leaf { slot, plan: None, rel: Some(rel), alias: alias.into(), lateral: BTreeSet::new() }))
    }

    fn proc_leaf(&mut self, pkg: Option<&str>, n: &str, args: &[Ex], alias: &str) -> Res<Join> {
        let (r, ins, _) = self.routine(pkg, n, false)?;
        let outs = match &r {
            RoutineRef::Local(n) => self.locals[n].1.outs.clone(),
            RoutineRef::Stored(k) => self.cat.procedures[k].outs.clone(),
        };
        if outs.is_empty() {
            return Err(dsql(-84).gds("dsql_procedure_use_err").s(n));
        }
        let args = self.args(&ins, args, n, false)?;
        let slot = self.slot();
        let mut lateral = BTreeSet::new();
        args.iter().for_each(|a| a.slots(&mut lateral));
        let cols = outs.iter().enumerate().map(|(i, p)| Col { name: p.name.clone(), expr: Expr::Field(slot, i), desc: p.desc.null_if(!p.not_null), base: n.into(), hidden: false, origin: None }).collect();
        self.add_item(ItemC { alias: alias.into(), rel: n.into(), owner: "SYSDBA".into(), cols, slot: None, qualified: false })?;
        let plan = Plan::Proc { slot, call: r, args, alias: alias.into() };
        Ok(Join::Leaf(Leaf { slot, plan: Some(Arc::new(plan)), rel: None, alias: alias.into(), lateral }))
    }

    /// Subconsulta no FROM. Consultas simples são fundidas à externa, para usar índices.
    fn derived(&mut self, q: &Query, alias: &str, names: &[String]) -> Res<(Join, ItemC)> {
        let simple = q.with.is_empty() && q.order.is_empty() && q.first.is_none() && q.skip.is_none() && q.rows_to.is_none() && !q.lock;
        if let (true, Body::Select(s)) = (simple, &q.body) {
            let plain = !s.distinct && s.first.is_none() && s.skip.is_none() && s.group.is_empty() && s.having.is_none() && !s.from.is_empty()
                && s.items.iter().all(|i| !matches!(i, Item::Ex(e, _) if has_agg(e) || has_window(e)));
            if plain {
                return self.merge(s, alias, names);
            }
        }
        let c = self.query(q)?;
        let lateral = c.free.iter().copied().collect();
        let cols = c.cols;
        let child = Arc::try_unwrap(c.plan).unwrap_or(Plan::Empty);
        let (slot, p) = self.project(child, c.outs);
        let item = self.derived_item(alias, names, cols.iter().enumerate().map(|(i, c)| (c.alias.clone(), Expr::Field(slot, i), c.desc, Some(c.clone()))).collect())?;
        Ok((Join::Leaf(Leaf { slot, plan: Some(Arc::new(p)), rel: None, alias: alias.into(), lateral }), item))
    }
    fn derived_item(&self, alias: &str, names: &[String], cols: Vec<(String, Expr, Desc, Option<OutCol>)>) -> Res<ItemC> {
        if !names.is_empty() && names.len() != cols.len() {
            let c = if names.len() > cols.len() { "dsql_derived_table_more_columns" } else { "dsql_derived_table_less_columns" };
            return Err(dsql(-104).gds(c).s(alias));
        }
        let mut out: Vec<Col> = vec![];
        for (i, (n, expr, desc, origin)) in cols.into_iter().enumerate() {
            let name = names.get(i).cloned().unwrap_or(n);
            if name.is_empty() && !alias.is_empty() {
                return Err(dsql(-104).gds("dsql_command_err").gds("dsql_derived_field_unnamed").n(i as i32 + 1).s(alias));
            }
            if !name.is_empty() && out.iter().any(|c| c.name == name) && !alias.is_empty() {
                return Err(dsql(-104).gds("dsql_command_err").gds("dsql_derived_field_dup_name").s(&name).s(alias));
            }
            out.push(Col { name, expr, desc, base: alias.into(), hidden: false, origin: origin.map(Arc::new) });
        }
        Ok(ItemC { alias: alias.into(), rel: alias.into(), owner: String::new(), cols: out, slot: None, qualified: false })
    }
    fn merge(&mut self, s: &Select, alias: &str, names: &[String]) -> Res<(Join, ItemC)> {
        self.scopes.push(Scope::default());
        let r = (|| -> Res<_> {
            let me = self.scopes.len() - 1;
            let mut joins = vec![];
            for f in &s.from {
                joins.push(self.from(f)?);
            }
            let mut conds = vec![];
            if let Some(w) = &s.filter {
                conjuncts(self.cond(w)?, &mut conds);
            }
            let mut slots = BTreeSet::new();
            joins.iter().for_each(|j| j.slots(&mut slots));
            let guard: Vec<Slot> = slots.into_iter().collect();
            let mut cols = vec![];
            let mut add = |n: String, e: Expr, t: Desc, o: Option<OutCol>| {
                let e = if matches!(e, Expr::Field(..) | Expr::Guard(..)) { e } else { Expr::Guard(guard.clone(), Box::new(e)) };
                cols.push((n, e, t, o));
            };
            for i in &s.items {
                match i {
                    Item::Star => {
                        let sc = &self.scopes[me];
                        sc.merged.iter().for_each(|m| add(m.0.clone(), m.1.clone(), m.2, None));
                        for i in &sc.items {
                            i.cols.iter().filter(|c| !c.hidden).for_each(|c| add(c.name.clone(), c.expr.clone(), c.desc, Some(col_out(i, c))));
                        }
                    }
                    Item::TableStar(a) => {
                        let i = self.scopes[me].items.iter().find(|i| i.alias == *a).ok_or_else(|| self.unknown_col(&[a.clone(), "*".into()]))?;
                        i.cols.iter().for_each(|c| add(c.name.clone(), c.expr.clone(), c.desc, Some(col_out(i, c))));
                    }
                    Item::Ex(e, al) => {
                        let (x, t) = self.scalar(e)?;
                        let mut o = out_col("", "", t);
                        o.alias = al.clone().unwrap_or_default();
                        self.name_out(e, &mut o, &x);
                        add(o.alias.clone(), x, if t.ty == Ty::Null { d(Ty::Text(1)) } else { t }, Some(o));
                    }
                }
            }
            // Mantém acesso ao registro de base quando há uma só tabela.
            let base = match (joins.as_slice(), self.scopes[me].items.as_slice()) {
                ([_], [i]) => i.slot,
                _ => None,
            };
            Ok((Join::Inner(joins, conds), cols, base))
        })();
        self.scopes.pop();
        let (j, cols, base) = r?;
        let mut item = self.derived_item(alias, names, cols)?;
        item.slot = base;
        Ok((j, item))
    }

    fn cte(&mut self, i: usize, alias: &str) -> Res<Join> {
        let c = self.ctes[i].clone();
        if let Some((slot, cols)) = &c.active {
            // Referência recursiva: lê o registro do nível anterior.
            let cols = cols.iter().enumerate().map(|(k, (n, t))| (n.clone(), Expr::Field(*slot, k), *t, None)).collect();
            let item = self.derived_item(alias, &[], cols)?;
            self.add_item(item)?;
            let s = self.slot();
            let plan = Plan::RecRef { slot: *slot, alias: alias.into() };
            return Ok(Join::Leaf(Leaf { slot: s, plan: Some(Arc::new(plan)), rel: None, alias: alias.into(), lateral: BTreeSet::new() }));
        }
        // A CTE só enxerga as declaradas antes dela, e nenhum escopo externo.
        let later = self.ctes.split_off(i + usize::from(c.recursive));
        let scopes = std::mem::take(&mut self.scopes);
        let r = if c.recursive { self.recursive(i, &c, alias) } else { self.derived(&c.query, alias, &c.cols) };
        self.scopes = scopes;
        self.ctes.extend(later);
        let (j, item) = r?;
        self.add_item(item)?;
        Ok(j)
    }

    fn recursive(&mut self, i: usize, c: &CteEntry, alias: &str) -> Res<(Join, ItemC)> {
        let mut parts = vec![];
        let distinct = self.flatten_union(&c.query.body, &mut parts);
        if parts.len() < 2 {
            return Err(dsql(-104).gds("dsql_cte_not_a_union").s(&c.name));
        }
        let (rec, base): (Vec<&Body>, Vec<&Body>) = parts.into_iter().partition(|b| refers_to(b, &c.name));
        if base.is_empty() {
            return Err(dsql(-104).gds("dsql_cte_miss_nonrecursive").s(&c.name));
        }
        if distinct.is_some_and(|k| k >= base.len()) {
            return Err(dsql(-104).gds("dsql_cte_union_all").s(&c.name));
        }
        let mut anchors = vec![];
        for b in base {
            anchors.push(self.body(b, &Tail::default())?);
        }
        let n = anchors[0].1.len();
        let parent = self.slot();
        let mark = self.nslots;
        let names: Vec<String> = (0..n).map(|k| c.cols.get(k).cloned().unwrap_or_else(|| anchors[0].2[k].alias.clone())).collect();
        let origins = anchors[0].2.clone();
        let mut descs: Vec<Desc> = vec![];
        for k in 0..n {
            let ds: Vec<Desc> = anchors.iter().map(|a| a.2.get(k).map_or(d(Ty::Null), |c| c.desc)).collect();
            descs.push(unify(&ds, "UNION")?.null_if(true));
        }
        // O tipo final depende do membro recursivo; duas passagens bastam para estabilizar.
        let mut members = vec![];
        for pass in 0..2 {
            self.ctes[i].active = Some((parent, names.iter().cloned().zip(descs.iter().copied()).collect()));
            members.clear();
            for b in &rec {
                let r = self.body(b, &Tail::default());
                match r {
                    Ok(x) if x.1.len() == n => members.push(x),
                    Ok(_) => {
                        self.ctes[i].active = None;
                        return Err(dsql(-104).gds("dsql_count_mismatch"));
                    }
                    Err(e) => {
                        self.ctes[i].active = None;
                        return Err(e);
                    }
                }
            }
            if pass == 0 {
                for k in 0..n {
                    let ds: Vec<Desc> = members.iter().map(|m| m.2[k].desc).collect();
                    let all: Vec<Desc> = std::iter::once(descs[k]).chain(ds).collect();
                    // O tipo é o da âncora, desde que os membros caibam nele.
                    unify(&all, "UNION")?;
                    descs[k] = descs[k].null_if(true);
                }
            }
        }
        self.ctes[i].active = None;
        let out = self.slot();
        let wrap = |s: &Self, v: Vec<(Plan, Vec<Expr>, Vec<OutCol>, _)>| -> Arc<Plan> {
            let mut p: Vec<Arc<Plan>> = v
                .into_iter()
                .map(|(p, o, cs, _): (Plan, Vec<Expr>, Vec<OutCol>, Option<(Slot, Arc<Relation>)>)| {
                    let exprs = o.into_iter().zip(&cs).zip(&descs).map(|((e, c), d)| s.conv((e, c.desc), d)).collect();
                    Arc::new(Plan::Project { child: Arc::new(p), exprs, slot: out })
                })
                .collect();
            if p.len() == 1 { p.remove(0) } else { Arc::new(Plan::Concat(p)) }
        };
        let anchor = wrap(self, anchors);
        let member = wrap(self, members);
        let mut inner = BTreeSet::new();
        member.all_slots(&mut inner);
        inner.retain(|s| *s >= mark && *s != out);
        let plan = Plan::Recursive { anchor, member, out, parent, inner: inner.into_iter().collect() };
        let item = self.derived_item(alias, &[], names.into_iter().enumerate().map(|(k, nm)| (nm, Expr::Field(out, k), descs[k], origins.get(k).cloned())).collect())?;
        Ok((Join::Leaf(Leaf { slot: out, plan: Some(Arc::new(plan)), rel: None, alias: alias.into(), lateral: BTreeSet::new() }), item))
    }

    /// Falha se algum `?` ficou sem tipo.
    pub fn check_params(&self) -> Res<Vec<Desc>> {
        self.params.iter().map(|p| p.ok_or_else(|| dsql(-804).gds("dsql_datatype_err"))).collect()
    }
}

/// Expressão de leitura de uma coluna armazenada.
pub fn field_expr(f: &Field, slot: Slot) -> Expr {
    let e = Expr::Field(slot, f.id);
    if f.retyped { Expr::Cast(Box::new(e), f.desc) } else { e }
}

fn cmp_of(op: BinOp) -> Cmp {
    match op {
        BinOp::Ne => Cmp::Ne,
        BinOp::Lt => Cmp::Lt,
        BinOp::Le => Cmp::Le,
        BinOp::Gt => Cmp::Gt,
        BinOp::Ge => Cmp::Ge,
        BinOp::Same => Cmp::Same,
        _ => Cmp::Eq,
    }
}
fn pick_coll(a: &Desc, b: &Desc) -> charset::Coll {
    if a.coll.id != 0 { a.coll } else { b.coll }
}
/// Arrays não têm ordem.
pub fn sortable(t: &Desc) -> Res<()> {
    if t.is_array() { Err(gds("invalid_sort_datatype").s(t.name())) } else { Ok(()) }
}
pub fn sort_key((expr, t): Typed, o: &OrderItem) -> Res<SortKey> {
    sortable(&t)?;
    Ok(SortKey { expr, class: KeyClass::of(&t), desc: o.desc, nulls_first: o.nulls_first.unwrap_or(!o.desc) })
}
pub fn ordinal(e: &Ex) -> Option<usize> {
    match e {
        Ex::Num(s) => s.parse().ok(),
        _ => None,
    }
}
pub fn has_window(e: &Ex) -> bool {
    matches!(e, Ex::Agg(a) if a.over.is_some()) || ex_children(e).into_iter().any(has_window)
}
pub fn out_col(name: &str, alias: &str, desc: Desc) -> OutCol {
    OutCol { desc, name: name.into(), alias: alias.into(), relation: String::new(), rel_alias: String::new(), owner: String::new() }
}
fn col_out(i: &ItemC, c: &Col) -> OutCol {
    if let Some(o) = &c.origin {
        let rel_alias = if i.alias == o.relation { String::new() } else { i.alias.clone() };
        return OutCol { desc: c.desc, alias: c.name.clone(), rel_alias, ..(**o).clone() };
    }
    OutCol {
        desc: c.desc,
        name: c.name.clone(),
        alias: c.name.clone(),
        relation: i.rel.clone(),
        rel_alias: if i.alias == i.rel { String::new() } else { i.alias.clone() },
        owner: i.owner.clone(),
    }
}
pub fn refers_to(b: &Body, n: &str) -> bool {
    fn from(f: &From, n: &str) -> bool {
        match f {
            From::Table { pkg: None, name, .. } => name == n,
            From::Table { .. } => false,
            From::Derived { query, .. } => refers_to(&query.body, n),
            From::Join { left, right, .. } => from(left, n) || from(right, n),
        }
    }
    match b {
        Body::Select(s) => s.from.iter().any(|f| from(f, n)),
        Body::Union(a, b, _) => refers_to(a, n) || refers_to(b, n),
        Body::Paren(q) => refers_to(&q.body, n),
    }
}

pub fn number(s: &str) -> Res<Typed> {
    let c = |v: i128, sc: i8, ty: Ty| Ok((Expr::Const(Value::Int(v, sc)), Desc::scaled(ty, sc).not_null()));
    if let Some(h) = s.strip_prefix("0x").or(s.strip_prefix("0X")) {
        let v = u128::from_str_radix(h, 16).map_err(|_| conv_err(s))?;
        return if h.len() <= 8 { c(v as u32 as i32 as i128, 0, Ty::Long) } else if h.len() <= 16 { c(v as u64 as i64 as i128, 0, Ty::Int64) } else { c(v as i128, 0, Ty::Int128) };
    }
    if s.contains(['e', 'E']) {
        let f: f64 = s.parse().map_err(|_| conv_err(s))?;
        if f.is_finite() {
            return Ok((Expr::Const(Value::Double(f)), d(Ty::Double).not_null()));
        }
        let x = crate::decimal::Dec::parse(s).ok_or_else(|| conv_err(s))?;
        return Ok((Expr::Const(Value::Dec(x)), d(Ty::Dec34).not_null()));
    }
    let (i, f) = s.split_once('.').unwrap_or((s, ""));
    match format!("{i}{f}").parse::<i128>() {
        Ok(v) if f.len() <= 38 => {
            let sc = -(f.len() as i8);
            let ty = if i32::try_from(v).is_ok() && sc == 0 { Ty::Long } else if i64::try_from(v).is_ok() { Ty::Int64 } else { Ty::Int128 };
            c(v, sc, ty)
        }
        _ => {
            let x = crate::decimal::Dec::parse(s).ok_or_else(|| conv_err(s))?;
            Ok((Expr::Const(Value::Dec(x)), d(Ty::Dec34).not_null()))
        }
    }
}

/// Tipo e nó de uma operação aritmética, segundo as regras do dialeto 3.
fn arith_type(op: BinOp, x: Typed, y: Typed) -> Res<Typed> {
    let (a, b) = (x.1, y.1);
    let nullable = a.nullable || b.nullable;
    let (o, err_s, err_t) = match op {
        BinOp::Add => (Op::Add, "dsql_nostring_addsub_dial3", "dsql_invalid_type_addsub_dial3"),
        BinOp::Sub => (Op::Sub, "dsql_nostring_addsub_dial3", "dsql_invalid_type_addsub_dial3"),
        BinOp::Mul => (Op::Mul, "dsql_nostring_multip_dial3", "dsql_invalid_type_multip_dial3"),
        _ => (Op::Div, "dsql_nostring_div_dial3", "dsql_invalid_type_div_dial3"),
    };
    let bad = |n: &str| Err(gds("dsql_error").gds("expression_eval_err").gds(n));
    if (a.is_text() || b.is_text()) && !a.is_dt() && !b.is_dt() {
        return bad(err_s);
    }
    if a.is_array() || b.is_array() {
        return Err(dsql(-607).gds("dsql_no_blob_array"));
    }
    let bx = |x: Typed, y: Typed| (Box::new(x.0), Box::new(y.0));
    if a.is_dt() || b.is_dt() {
        if a.is_text() || b.is_text() {
            return bad("dsql_nodateortime_pm_string");
        }
        let secs = |t: Ty| matches!(t, Ty::Time | Ty::TimeTz);
        let full = |t: Ty| matches!(t, Ty::Timestamp | Ty::TimestampTz);
        let t = match (o, a.is_dt(), b.is_dt()) {
            (Op::Sub, true, true) => match (a.ty, b.ty) {
                (Ty::Date, Ty::Date) => d(Ty::Long),
                (p, q) if secs(p) && secs(q) => Desc { sub: 1, precision: 9, ..Desc::scaled(Ty::Long, -4) },
                (p, q) if (full(p) || p == Ty::Date) && (full(q) || q == Ty::Date) => Desc { sub: 1, precision: 18, ..Desc::scaled(Ty::Int64, -9) },
                _ => return bad("dsql_invalid_datetime_subtract"),
            },
            (Op::Add, true, true) => match (a.ty, b.ty) {
                (Ty::Date, q) | (q, Ty::Date) if secs(q) => d(if q == Ty::TimeTz { Ty::TimestampTz } else { Ty::Timestamp }),
                _ => return bad("dsql_invalid_dateortime_add"),
            },
            (Op::Add, ..) | (Op::Sub, true, false) => d(if a.is_dt() { a.ty } else { b.ty }),
            (Op::Sub, ..) => return bad("dsql_invalid_type_minus_date"),
            _ => return bad(err_t),
        };
        let (p, q) = bx(x, y);
        return Ok((Expr::ArithDt(o, p, q, t), t.null_if(nullable)));
    }
    let num = |t: &Desc| t.is_num() || t.ty == Ty::Null;
    if !num(&a) || !num(&b) {
        return bad(err_t);
    }
    let wide = |t: &Desc| matches!(t.ty, Ty::Int64 | Ty::Int128);
    let t = if a.is_dec() || b.is_dec() {
        d(if a.ty == Ty::Dec16 && b.ty == Ty::Dec16 { Ty::Dec16 } else { Ty::Dec34 })
    } else if !a.is_exact() && a.ty != Ty::Null || !b.is_exact() && b.ty != Ty::Null {
        d(Ty::Double)
    } else {
        let sub = if o == Op::Div { 0 } else { a.sub.max(b.sub) };
        let (big, scale) = match o {
            Op::Add | Op::Sub => (a.ty == Ty::Int128 || b.ty == Ty::Int128, a.scale.min(b.scale)),
            _ => (wide(&a) || wide(&b), a.scale + b.scale),
        };
        Desc { sub, precision: if big { 38 } else { 18 }, ..Desc::scaled(if big { Ty::Int128 } else { Ty::Int64 }, scale) }
    };
    // Só parâmetros sem tipo: quem usa a expressão ainda pode dar um.
    let known = if untyped(&x) && untyped(&y) { d(Ty::Null) } else { t };
    let (p, q) = bx(x, y);
    Ok((Expr::Arith(o, p, q, t), known.null_if(nullable)))
}
