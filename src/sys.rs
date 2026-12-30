//! Conteúdo das tabelas de sistema RDB$, MON$ e SEC$, montado a partir do catálogo.

use crate::ast::{ObjKind, RefAction, TrigEvents};
use crate::catalog::*;
use crate::charset;
use crate::datetime as dt;
use crate::error::*;
use crate::exec::*;
use crate::value::*;
use std::sync::Arc;

type Cols<'a> = Vec<(&'a str, Value)>;

fn s(v: impl AsRef<str>) -> Value {
    str_val(v)
}
fn n(v: impl Into<i128>) -> Value {
    int(v)
}
fn os<T: AsRef<str>>(v: &Option<T>) -> Value {
    v.as_ref().map_or(Value::Null, str_val)
}
/// Valor `f(x)` ou nulo.
fn flag(b: bool) -> Value {
    if b { n(1) } else { Value::Null }
}

/// (tipo, tamanho em bytes, escala, subtipo, precisão, tamanho em caracteres)
pub fn type_info(d: &Desc) -> (i32, u32, i8, i16, Option<u8>, Option<u32>) {
    let t = match d.ty {
        Ty::Short => 7,
        Ty::Long => 8,
        Ty::Int64 => 16,
        Ty::Int128 => 26,
        Ty::Float => 10,
        Ty::Double => 27,
        Ty::Dec16 => 24,
        Ty::Dec34 => 25,
        Ty::Bool => 23,
        Ty::Date => 12,
        Ty::Time => 13,
        Ty::Timestamp => 35,
        Ty::TimeTz => 28,
        Ty::TimestampTz => 29,
        Ty::Varying(_) => 37,
        Ty::Blob(_) => 261,
        Ty::Array(_) => 9,
        Ty::Text(_) | Ty::Null => 14,
    };
    let (len, chars) = match d.ty {
        Ty::Array(_) => (8, None),
        Ty::Text(k) | Ty::Varying(k) => (k * charset::bpc(d.cs), Some(k)),
        Ty::Blob(_) => (8, None),
        _ => (d.byte_len(), None),
    };
    let sub = match d.ty {
        Ty::Blob(s) => s,
        _ => d.sub,
    };
    (t, len, d.scale, sub, d.is_exact().then_some(d.precision), chars)
}

/// Nome do domínio implícito de uma coluna ou parâmetro.
pub fn implicit(id: u32, k: usize) -> String {
    format!("RDB${}", id as usize * 1000 + k)
}

fn field_row<'a>(name: String, d: &Desc, sys: bool, owner: &str) -> Cols<'a> {
    // Um array é descrito pelo tipo do elemento e pelo número de dimensões.
    let (d, dims) = match &d.ty {
        Ty::Array(a) => (&a.elem, n(a.dims.len() as i32)),
        _ => (d, Value::Null),
    };
    let (t, len, scale, sub, prec, chars) = type_info(d);
    let text = d.is_text() || matches!(d.ty, Ty::Blob(1));
    vec![
        ("RDB$FIELD_NAME", s(name)),
        ("RDB$FIELD_LENGTH", n(len)),
        ("RDB$FIELD_SCALE", n(scale)),
        ("RDB$FIELD_TYPE", n(t)),
        ("RDB$FIELD_SUB_TYPE", n(sub)),
        ("RDB$FIELD_PRECISION", prec.map_or(Value::Null, n)),
        ("RDB$CHARACTER_LENGTH", chars.map_or(Value::Null, n)),
        ("RDB$CHARACTER_SET_ID", if text { n(d.cs) } else { Value::Null }),
        ("RDB$COLLATION_ID", if text { n(d.coll.id) } else { Value::Null }),
        ("RDB$SEGMENT_LENGTH", if d.is_blob() { n(80) } else { Value::Null }),
        ("RDB$DIMENSIONS", dims),
        ("RDB$SYSTEM_FLAG", n(sys as i32)),
        ("RDB$OWNER_NAME", s(owner)),
    ]
}

pub fn trigger_type(e: &TrigEvents) -> i64 {
    match e {
        TrigEvents::Dml(before, ev) => {
            // Cada evento ocupa dois bits; o tipo é o valor composto menos um quando BEFORE.
            let mut t = 0;
            for (i, c) in ev.iter().enumerate() {
                let k = match c {
                    'I' => 1,
                    'U' => 2,
                    _ => 3,
                };
                t |= k << (2 * i + 1);
            }
            t - *before as i64
        }
        TrigEvents::Connect => 8192,
        TrigEvents::Disconnect => 8193,
        TrigEvents::TxStart => 8194,
        TrigEvents::TxCommit => 8195,
        TrigEvents::TxRollback => 8196,
        TrigEvents::Ddl(before, ev) => {
            let mut m = 0i64;
            for e in ev {
                m |= 1 << (1 + DDL_EVENTS.iter().position(|x| x == e).unwrap_or(0));
            }
            0x4000 | if ev.is_empty() { ANY_DDL } else { m } | !*before as i64
        }
    }
}
const ANY_DDL: i64 = 0x7FFF_FFFF_FFFF_9FFE;
/// O inverso de `trigger_type`.
pub fn trigger_events(t: i64) -> Option<TrigEvents> {
    let before = t & 1 == 1;
    Some(match t {
        8192 => TrigEvents::Connect,
        8193 => TrigEvents::Disconnect,
        8194 => TrigEvents::TxStart,
        8195 => TrigEvents::TxCommit,
        8196 => TrigEvents::TxRollback,
        1..8192 => {
            let v = t + before as i64;
            TrigEvents::Dml(before, (0..3).filter_map(|i| [None, Some('I'), Some('U'), Some('D')][(v >> (2 * i + 1) & 3) as usize]).collect())
        }
        t if t & 0x6000 == 0x4000 || t > 0xFFFF => {
            let ev = (0..DDL_EVENTS.len()).filter(|i| t >> (i + 1) & 1 == 1 && !DDL_EVENTS[*i].is_empty()).map(|i| DDL_EVENTS[i].to_string()).collect();
            // Aqui o bit zero diz AFTER, ao contrário dos gatilhos de tabela.
            TrigEvents::Ddl(!before, if t & ANY_DDL == ANY_DDL { vec![] } else { ev })
        }
        _ => return None,
    })
}
const DDL_EVENTS: &[&str] = &[
    "CREATE TABLE", "ALTER TABLE", "DROP TABLE", "CREATE PROCEDURE", "ALTER PROCEDURE", "DROP PROCEDURE", "CREATE FUNCTION", "ALTER FUNCTION", "DROP FUNCTION",
    "CREATE TRIGGER", "ALTER TRIGGER", "DROP TRIGGER", "", "", "", "CREATE EXCEPTION", "ALTER EXCEPTION", "DROP EXCEPTION", "CREATE VIEW", "ALTER VIEW", "DROP VIEW",
    "CREATE DOMAIN", "ALTER DOMAIN", "DROP DOMAIN", "CREATE ROLE", "ALTER ROLE", "DROP ROLE", "CREATE INDEX", "ALTER INDEX", "DROP INDEX", "CREATE SEQUENCE",
    "ALTER SEQUENCE", "DROP SEQUENCE", "CREATE USER", "ALTER USER", "DROP USER", "CREATE COLLATION", "DROP COLLATION", "ALTER CHARACTER SET", "CREATE PACKAGE",
    "ALTER PACKAGE", "DROP PACKAGE", "CREATE PACKAGE BODY", "DROP PACKAGE BODY", "CREATE MAPPING", "ALTER MAPPING", "DROP MAPPING",
];

/// Linha de RDB$AUTH_MAPPING ou de SEC$GLOBAL_AUTH_MAPPING.
fn mapping_row(local: bool, (name, m): (&String, &crate::mapping::Mapping)) -> Cols<'static> {
    let c = |rdb, sec| if local { rdb } else { sec };
    let s = |v: &str| str_val(v.to_string());
    let os = |v: &Option<String>| v.as_ref().map_or(Value::Null, |v| s(v));
    let mut v = vec![
        (c("RDB$MAP_NAME", "SEC$MAP_NAME"), s(name)),
        (c("RDB$MAP_USING", "SEC$MAP_USING"), str_val(m.using.to_string())),
        (c("RDB$MAP_PLUGIN", "SEC$MAP_PLUGIN"), os(&m.plugin)),
        (c("RDB$MAP_DB", "SEC$MAP_DB"), os(&m.db)),
        (c("RDB$MAP_FROM_TYPE", "SEC$MAP_FROM_TYPE"), s(&m.from_type)),
        (c("RDB$MAP_FROM", "SEC$MAP_FROM"), s(&m.from)),
        (c("RDB$MAP_TO_TYPE", "SEC$MAP_TO_TYPE"), Value::Int(m.to_role as i128, 0)),
        (c("RDB$MAP_TO", "SEC$MAP_TO"), os(&m.to)),
        (c("RDB$DESCRIPTION", "SEC$DESCRIPTION"), os(&m.comment)),
    ];
    if local {
        v.push(("RDB$SYSTEM_FLAG", Value::Int(0, 0)));
    }
    v
}

pub(crate) fn kind_id(k: ObjKind) -> i32 {
    match k {
        ObjKind::Table => 0,
        ObjKind::View => 1,
        ObjKind::Trigger => 2,
        ObjKind::Procedure => 5,
        ObjKind::Exception => 7,
        ObjKind::User | ObjKind::PublicOrUser => 8,
        ObjKind::Domain => 9,
        ObjKind::Index => 10,
        ObjKind::CharSet => 11,
        ObjKind::Role => 13,
        ObjKind::Generator => 14,
        ObjKind::Function => 15,
        ObjKind::Filter => 16,
        ObjKind::Collation => 17,
        ObjKind::Package => 18,
        ObjKind::Database => 20,
        ObjKind::Mapping | ObjKind::GlobalMapping => 23,
    }
}

/// Objetos citados no código-fonte de visões, gatilhos e rotinas:
/// (dependente, tipo, citado, tipo, coluna, pacote).
pub fn dependencies(cat: &Catalog) -> Vec<(String, i32, String, i32, Option<String>)> {
    let mut out = vec![];
    let mut scan = |name: &str, kind: i32, text: &str, tables: &[&str]| {
        let Ok(toks) = crate::lexer::lex(text) else { return };
        let ids: std::collections::BTreeSet<&str> = toks
            .iter()
            .filter_map(|t| match &t.tok {
                crate::lexer::Tok::Id(n, _) => Some(n.as_str()),
                _ => None,
            })
            .collect();
        // Só é tabela o nome que está onde cabe uma tabela; colunas podem ter o mesmo nome.
        let word = |i: usize, w: &[&str]| matches!(toks.get(i).map(|t| &t.tok), Some(crate::lexer::Tok::Id(n, false)) if w.contains(&n.as_str()));
        let sym = |i: usize, c: &str| matches!(toks.get(i).map(|t| &t.tok), Some(crate::lexer::Tok::Sym(s)) if *s == c);
        let from = |i: usize| word(i, &["FROM", "JOIN", "INTO", "UPDATE", "USING", "COLUMN"]);
        let as_table = |n: &str| {
            (1..toks.len()).any(|i| {
                matches!(&toks[i].tok, crate::lexer::Tok::Id(x, _) if x == n) && (from(i - 1) || sym(i - 1, ",") || sym(i - 1, "(") && i > 1 && (from(i - 2) || sym(i - 2, "(")))
            })
        };
        let mut rels: Vec<&str> = tables.to_vec();
        for i in &ids {
            if *i == name {
                continue;
            }
            if let Some(r) = cat.relations.get(*i).filter(|_| as_table(i)) {
                out.push((name.to_string(), kind, i.to_string(), r.is_view() as i32, None));
                if !rels.contains(i) {
                    rels.push(i);
                }
            } else if cat.procedures.contains_key(*i) {
                out.push((name.to_string(), kind, i.to_string(), 5, None));
            } else if cat.functions.contains_key(*i) {
                out.push((name.to_string(), kind, i.to_string(), 15, None));
            } else if cat.packages.contains_key(*i) {
                out.push((name.to_string(), kind, i.to_string(), 18, None));
            } else if cat.generators.contains_key(*i) {
                out.push((name.to_string(), kind, i.to_string(), 14, None));
            } else if cat.exceptions.contains_key(*i) {
                out.push((name.to_string(), kind, i.to_string(), 7, None));
            }
        }
        for r in rels {
            let Some(rel) = cat.relations.get(r) else { continue };
            for f in &rel.fields {
                if ids.contains(f.name.as_str()) {
                    out.push((name.to_string(), kind, r.to_string(), rel.is_view() as i32, Some(f.name.clone())));
                }
            }
        }
    };
    for r in cat.relations.values() {
        if let Some(v) = &r.view {
            scan(&r.name, 1, &v.text, &[]);
        }
        for f in r.fields.iter().filter(|f| f.computed.is_some()) {
            scan(&implicit(r.id, f.id), 3, f.computed.as_deref().unwrap_or(""), &[&r.name]);
        }
    }
    for t in cat.triggers.values() {
        let own: Vec<&str> = t.table.iter().map(|t| t.as_str()).collect();
        scan(&t.name, 2, &t.text, &own);
        if let Some(n) = &t.table {
            if !out_has(&t.text, n) {
                scan(&t.name, 2, &format!("FROM \"{n}\""), &[]);
            }
        }
    }
    for r in cat.procedures.values().filter(|r| r.package.is_none()) {
        scan(&r.name, 5, &r.text, &[]);
    }
    for r in cat.functions.values().filter(|r| r.package.is_none()) {
        scan(&r.name, 15, &r.text, &[]);
    }
    for p in cat.packages.values() {
        scan(&p.name, 19, p.body.as_deref().unwrap_or(""), &[]);
    }
    out
}
fn out_has(text: &str, n: &str) -> bool {
    text.to_uppercase().contains(n)
}

pub fn rows(a: &Att, f: &Frame, rel: &Arc<Relation>) -> Res<Vec<Row>> {
    let cat = a.catalog();
    let mut out: Vec<Row> = vec![];
    let mut put = |mut v: Cols| {
        // Quem lê os metadados testa o BLR para saber se há código; aqui ele é só um marcador.
        for i in 0..v.len() {
            let Some(b) = v[i].0.strip_suffix("_SOURCE").filter(|_| !v[i].1.is_null()) else { continue };
            let blr = match b {
                "RDB$VIEW" => "RDB$VIEW_BLR",
                "RDB$DEFAULT" => "RDB$DEFAULT_VALUE",
                "RDB$VALIDATION" => "RDB$VALIDATION_BLR",
                "RDB$COMPUTED" => "RDB$COMPUTED_BLR",
                "RDB$EXPRESSION" => "RDB$EXPRESSION_BLR",
                "RDB$CONDITION" => "RDB$CONDITION_BLR",
                "RDB$TRIGGER" => "RDB$TRIGGER_BLR",
                "RDB$PROCEDURE" => "RDB$PROCEDURE_BLR",
                "RDB$FUNCTION" => "RDB$FUNCTION_BLR",
                _ => continue,
            };
            v.push((blr, Value::Blob(crate::value::Blob::make(2, 1, vec![5, 76]))));
        }
        out.push(sys_row(rel, &v))
    };
    let sysrel = system_relations();
    let snap = f.ctx.snap();
    match rel.name.as_str() {
        "RDB$DATABASE" => put(vec![
            ("RDB$DESCRIPTION", os(&cat.comment)),
            ("RDB$RELATION_ID", n(cat.next_id + 1)),
            ("RDB$SECURITY_CLASS", s("SQL$DATABASE")),
            ("RDB$CHARACTER_SET_NAME", s(charset::by_id(cat.charset).name)),
            ("RDB$LINGER", if cat.linger > 0 { n(cat.linger) } else { Value::Null }),
        ]),
        "RDB$RELATIONS" => {
            for r in sysrel.values().chain(cat.relations.values()) {
                let sys = r.kind == RelKind::System;
                let ty = match r.kind {
                    RelKind::View => 1,
                    RelKind::System if r.name.starts_with("MON$") || r.name.starts_with("SEC$") => 3,
                    RelKind::External => 2,
                    RelKind::GttPreserve => 4,
                    RelKind::GttDelete => 5,
                    _ => 0,
                };
                put(vec![
                    ("RDB$VIEW_SOURCE", r.view.as_ref().map_or(Value::Null, |v| s(if v.check { format!("{} with check option", v.text) } else { v.text.clone() }))),
                    ("RDB$DESCRIPTION", os(&r.comment)),
                    ("RDB$EXTERNAL_FILE", os(&r.file)),
                    ("RDB$RELATION_ID", n(r.id)),
                    ("RDB$SYSTEM_FLAG", n(sys as i32)),
                    ("RDB$DBKEY_LENGTH", n(8)),
                    ("RDB$FORMAT", n(!sys as i32)),
                    ("RDB$FIELD_ID", n(r.fields.len() as i32)),
                    ("RDB$RELATION_NAME", s(&r.name)),
                    ("RDB$SECURITY_CLASS", s(format!("SQL${}", r.id))),
                    ("RDB$OWNER_NAME", s(&r.owner)),
                    ("RDB$DEFAULT_CLASS", s(format!("SQL$DEFAULT{}", r.id))),
                    ("RDB$FLAGS", if sys { Value::Null } else { n(1) }),
                    ("RDB$RELATION_TYPE", n(ty)),
                    ("RDB$SQL_SECURITY", r.definer.map_or(Value::Null, Value::Bool)),
                ]);
            }
        }
        "RDB$RELATION_FIELDS" => {
            for r in sysrel.values().chain(cat.relations.values()) {
                let sys = r.kind == RelKind::System;
                for (i, c) in r.fields.iter().enumerate() {
                    put(vec![
                        ("RDB$FIELD_NAME", s(&c.name)),
                        ("RDB$RELATION_NAME", s(&r.name)),
                        ("RDB$FIELD_SOURCE", s(c.domain.clone().unwrap_or_else(|| implicit(r.id, c.id)))),
                        ("RDB$FIELD_POSITION", n(i as i32)),
                        ("RDB$UPDATE_FLAG", n((!sys && c.computed.is_none()) as i32)),
                        ("RDB$FIELD_ID", n(c.id as i32)),
                        ("RDB$DESCRIPTION", os(&c.comment)),
                        ("RDB$SYSTEM_FLAG", n(sys as i32)),
                        ("RDB$NULL_FLAG", flag(c.not_null && (!c.domain.as_ref().and_then(|d| cat.domains.get(d)).is_some_and(|d| d.not_null) || r.constraints.iter().any(|k| matches!(&k.kind, ConType::NotNull { col } if *col == c.name))))),
                        ("RDB$DEFAULT_SOURCE", c.default.as_ref().map_or(Value::Null, |d| s(format!("default {d}")))),
                        ("RDB$COLLATION_ID", if c.collate.is_some() { n(c.desc.coll.id) } else { Value::Null }),
                        ("RDB$GENERATOR_NAME", c.identity.as_ref().map_or(Value::Null, |i| s(&i.generator))),
                        ("RDB$IDENTITY_TYPE", c.identity.as_ref().map_or(Value::Null, |i| n(!i.always as i32))),
                        ("RDB$VIEW_CONTEXT", if r.is_view() { n(1) } else { Value::Null }),
                        ("RDB$BASE_FIELD", if r.is_view() { s(&c.name) } else { Value::Null }),
                    ]);
                }
            }
        }
        "RDB$FIELDS" => {
            let mut seen = std::collections::BTreeSet::new();
            for r in sysrel.values() {
                for c in &r.fields {
                    let d = c.domain.clone().unwrap_or_default();
                    if seen.insert(d.clone()) {
                        put(field_row(d, &c.desc, true, "SYSDBA"));
                    }
                }
            }
            for d in cat.domains.values() {
                let mut v = field_row(d.name.clone(), &d.desc, false, &d.owner);
                v.extend([
                    ("RDB$VALIDATION_SOURCE", d.check.as_ref().map_or(Value::Null, |c| s(format!("check ({c})")))),
                    ("RDB$DEFAULT_SOURCE", d.default.as_ref().map_or(Value::Null, |c| s(format!("default {c}")))),
                    ("RDB$NULL_FLAG", flag(d.not_null)),
                    ("RDB$DESCRIPTION", os(&d.comment)),
                ]);
                put(v);
            }
            for r in cat.relations.values() {
                for c in r.fields.iter().filter(|c| c.domain.is_none()) {
                    let mut v = field_row(implicit(r.id, c.id), &c.desc, false, &r.owner);
                    v.push(("RDB$COMPUTED_SOURCE", c.computed.as_ref().map_or(Value::Null, |c| s(format!("({c})")))));
                    put(v);
                }
            }
            for r in cat.procedures.values().chain(cat.functions.values()) {
                for (i, p) in r.ret.iter().chain(&r.ins).chain(&r.outs).enumerate().filter(|p| p.1.domain.is_none() && p.1.like == Like::None) {
                    let mut v = field_row(implicit(r.id, i), &p.desc, false, &r.owner);
                    v.push(("RDB$NULL_FLAG", flag(p.not_null)));
                    put(v);
                }
            }
        }
        "RDB$FIELD_DIMENSIONS" => {
            let fields = cat.relations.values().flat_map(|r| r.fields.iter().filter(|c| c.domain.is_none()).map(|c| (implicit(r.id, c.id), c.desc)));
            for (name, d) in cat.domains.values().map(|d| (d.name.clone(), d.desc)).chain(fields) {
                let Ty::Array(a) = d.ty else { continue };
                for (i, (lo, hi)) in a.dims.iter().enumerate() {
                    put(vec![("RDB$FIELD_NAME", s(&name)), ("RDB$DIMENSION", n(i as i32)), ("RDB$LOWER_BOUND", n(*lo)), ("RDB$UPPER_BOUND", n(*hi))]);
                }
            }
        }
        "RDB$TRANSACTIONS" => {
            for (id, l) in crate::store::lock(&a.db.limbo).iter() {
                put(vec![
                    ("RDB$TRANSACTION_ID", Value::Int(*id as i128, 0)),
                    ("RDB$TRANSACTION_STATE", n(1)),
                    ("RDB$TIMESTAMP", Value::TsTz(l.since.0, l.since.1, crate::datetime::GMT)),
                    ("RDB$TRANSACTION_DESCRIPTION", Value::Blob(crate::value::Blob::make(7, 1, l.desc.to_vec()))),
                ]);
            }
        }
        "RDB$INDICES" | "RDB$INDEX_SEGMENTS" => {
            for x in sys_indices() {
                if rel.name == "RDB$INDEX_SEGMENTS" {
                    for (k, c) in x[3].split(',').enumerate() {
                        put(vec![("RDB$INDEX_NAME", s(x[0])), ("RDB$FIELD_NAME", s(c)), ("RDB$FIELD_POSITION", n(k as i32)), ("RDB$STATISTICS", Value::Double(0.0))]);
                    }
                    continue;
                }
                let int = |i: usize| x[i].parse::<i32>().map_or(Value::Null, n);
                put(vec![
                    ("RDB$INDEX_NAME", s(x[0])),
                    ("RDB$RELATION_NAME", s(x[1])),
                    ("RDB$INDEX_ID", int(6)),
                    ("RDB$UNIQUE_FLAG", int(2)),
                    ("RDB$SEGMENT_COUNT", int(8)),
                    ("RDB$INDEX_INACTIVE", int(7)),
                    ("RDB$INDEX_TYPE", int(4)),
                    ("RDB$SYSTEM_FLAG", n(1)),
                    ("RDB$STATISTICS", Value::Double(0.0)),
                ]);
            }
            for i in cat.indexes.values() {
                let r = cat.relations.get(&i.table);
                let uses = r.and_then(|r| a.table(r, &f.ctx.tx).ok()).map_or(0, |t| t.index_stats(i.id).1);
                let stat = Value::Double(if uses == 0 { 0.0 } else { 1.0 / uses as f64 });
                if rel.name == "RDB$INDEX_SEGMENTS" {
                    for (k, c) in i.cols.iter().enumerate() {
                        put(vec![("RDB$INDEX_NAME", s(&i.name)), ("RDB$FIELD_NAME", s(c)), ("RDB$FIELD_POSITION", n(k as i32)), ("RDB$STATISTICS", stat.clone())]);
                    }
                    continue;
                }
                let fk = cat.constraint_of_index(&i.name).and_then(|(_, c)| match &c.kind {
                    ConType::Foreign { ref_index, .. } => Some(ref_index.clone()),
                    _ => None,
                });
                put(vec![
                    ("RDB$INDEX_NAME", s(&i.name)),
                    ("RDB$RELATION_NAME", s(&i.table)),
                    ("RDB$INDEX_ID", n(i.id)),
                    ("RDB$UNIQUE_FLAG", n(i.unique as i32)),
                    ("RDB$DESCRIPTION", os(&i.comment)),
                    ("RDB$SEGMENT_COUNT", n(i.cols.len() as i32)),
                    ("RDB$INDEX_INACTIVE", n(!i.active as i32)),
                    ("RDB$INDEX_TYPE", if i.desc { n(1) } else if cat.constraint_of_index(&i.name).is_some() { Value::Null } else { n(0) }),
                    ("RDB$FOREIGN_KEY", os(&fk)),
                    ("RDB$SYSTEM_FLAG", n(0)),
                    ("RDB$EXPRESSION_SOURCE", i.expr.as_ref().map_or(Value::Null, |e| s(format!("({e})")))),
                    ("RDB$STATISTICS", stat),
                    ("RDB$CONDITION_SOURCE", i.cond.as_ref().map_or(Value::Null, |e| s(format!("WHERE {e}")))),
                ]);
            }
        }
        "RDB$RELATION_CONSTRAINTS" | "RDB$CHECK_CONSTRAINTS" | "RDB$REF_CONSTRAINTS" => {
            if rel.name == "RDB$RELATION_CONSTRAINTS" {
                for x in sys_indices().iter().filter(|x| !x[5].is_empty()) {
                    put(vec![
                        ("RDB$CONSTRAINT_NAME", s(x[0])),
                        ("RDB$CONSTRAINT_TYPE", s(x[5])),
                        ("RDB$RELATION_NAME", s(x[1])),
                        ("RDB$DEFERRABLE", s("NO")),
                        ("RDB$INITIALLY_DEFERRED", s("NO")),
                        ("RDB$INDEX_NAME", s(x[0])),
                    ]);
                }
            }
            for r in cat.relations.values() {
                for c in &r.constraints {
                    let (t, ix) = match &c.kind {
                        ConType::Primary { index } => ("PRIMARY KEY", Some(index)),
                        ConType::Unique { index } => ("UNIQUE", Some(index)),
                        ConType::Foreign { index, .. } => ("FOREIGN KEY", Some(index)),
                        ConType::Check { .. } => ("CHECK", None),
                        ConType::NotNull { .. } => ("NOT NULL", None),
                    };
                    match (rel.name.as_str(), &c.kind) {
                        ("RDB$RELATION_CONSTRAINTS", _) => put(vec![
                            ("RDB$CONSTRAINT_NAME", s(&c.name)),
                            ("RDB$CONSTRAINT_TYPE", s(t)),
                            ("RDB$RELATION_NAME", s(&r.name)),
                            ("RDB$DEFERRABLE", s("NO")),
                            ("RDB$INITIALLY_DEFERRED", s("NO")),
                            ("RDB$INDEX_NAME", os(&ix)),
                        ]),
                        ("RDB$CHECK_CONSTRAINTS", ConType::Check { trig, .. }) => {
                            for k in 0..2 {
                                put(vec![("RDB$CONSTRAINT_NAME", s(&c.name)), ("RDB$TRIGGER_NAME", s(format!("CHECK_{}", trig + k)))]);
                            }
                        }
                        ("RDB$CHECK_CONSTRAINTS", ConType::Foreign { trig, on_update, on_delete, .. }) => {
                            for (k, _) in fk_triggers(on_update, on_delete).enumerate() {
                                put(vec![("RDB$CONSTRAINT_NAME", s(&c.name)), ("RDB$TRIGGER_NAME", s(format!("CHECK_{}", trig + k as u32)))]);
                            }
                        }
                        ("RDB$CHECK_CONSTRAINTS", ConType::NotNull { col }) => put(vec![("RDB$CONSTRAINT_NAME", s(&c.name)), ("RDB$TRIGGER_NAME", s(col))]),
                        ("RDB$REF_CONSTRAINTS", ConType::Foreign { ref_index, on_update, on_delete, .. }) => {
                            let rule = |r: &RefAction| {
                                s(match r {
                                    RefAction::NoAction => "RESTRICT",
                                    RefAction::Cascade => "CASCADE",
                                    RefAction::SetNull => "SET NULL",
                                    RefAction::SetDefault => "SET DEFAULT",
                                })
                            };
                            let uq = cat.constraint_of_index(ref_index).map(|(_, c)| c.name.clone());
                            put(vec![
                                ("RDB$CONSTRAINT_NAME", s(&c.name)),
                                ("RDB$CONST_NAME_UQ", os(&uq)),
                                ("RDB$MATCH_OPTION", s("FULL")),
                                ("RDB$UPDATE_RULE", rule(on_update)),
                                ("RDB$DELETE_RULE", rule(on_delete)),
                            ]);
                        }
                        _ => {}
                    }
                }
            }
        }
        "RDB$TRIGGERS" => {
            for t in cat.triggers.values() {
                put(vec![
                    ("RDB$TRIGGER_NAME", s(&t.name)),
                    ("RDB$RELATION_NAME", os(&t.table)),
                    ("RDB$TRIGGER_SEQUENCE", n(t.pos)),
                    ("RDB$TRIGGER_TYPE", n(trigger_type(&t.events))),
                    ("RDB$TRIGGER_SOURCE", s(&t.text)),
                    ("RDB$DESCRIPTION", os(&t.comment)),
                    ("RDB$TRIGGER_INACTIVE", n(!t.active as i32)),
                    ("RDB$SYSTEM_FLAG", n(0)),
                    ("RDB$FLAGS", n(1)),
                    ("RDB$VALID_BLR", n(1)),
                    ("RDB$SQL_SECURITY", t.definer.map_or(Value::Null, Value::Bool)),
                ]);
            }
            for r in cat.relations.values() {
                if let Some(v) = r.view.as_ref().filter(|v| v.check) {
                    for (k, ty) in [(0, 3), (1, 1)] {
                        put(vec![
                            ("RDB$TRIGGER_NAME", s(format!("CHECK_{}", v.trig + k))),
                            ("RDB$RELATION_NAME", s(&r.name)),
                            ("RDB$TRIGGER_SEQUENCE", n(0)),
                            ("RDB$TRIGGER_TYPE", n(ty)),
                            ("RDB$TRIGGER_INACTIVE", n(0)),
                            ("RDB$SYSTEM_FLAG", n(5)),
                            ("RDB$FLAGS", n(1)),
                        ]);
                    }
                }
            }
            for r in cat.relations.values() {
                for c in &r.constraints {
                    if let ConType::Foreign { trig, table, on_update, on_delete, .. } = &c.kind {
                        for (k, ty) in fk_triggers(on_update, on_delete).enumerate() {
                            put(vec![
                                ("RDB$TRIGGER_NAME", s(format!("CHECK_{}", trig + k as u32))),
                                ("RDB$RELATION_NAME", s(table)),
                                ("RDB$TRIGGER_SEQUENCE", n(0)),
                                ("RDB$TRIGGER_TYPE", n(ty)),
                                ("RDB$TRIGGER_INACTIVE", n(0)),
                                ("RDB$SYSTEM_FLAG", n(4)),
                                ("RDB$FLAGS", n(1)),
                            ]);
                        }
                    }
                    if let ConType::Check { text, trig } = &c.kind {
                        for (k, ty) in [(1, 1), (2, 3)] {
                            put(vec![
                                ("RDB$TRIGGER_NAME", s(format!("CHECK_{}", trig + k - 1))),
                                ("RDB$RELATION_NAME", s(&r.name)),
                                ("RDB$TRIGGER_SEQUENCE", n(0)),
                                ("RDB$TRIGGER_TYPE", n(ty)),
                                ("RDB$TRIGGER_SOURCE", s(format!("CHECK ({text})"))),
                                ("RDB$TRIGGER_INACTIVE", n(0)),
                                ("RDB$SYSTEM_FLAG", n(3)),
                                ("RDB$FLAGS", n(1)),
                            ]);
                        }
                    }
                }
            }
        }
        "RDB$VIEW_RELATIONS" => {
            for r in cat.relations.values() {
                let Some(v) = &r.view else { continue };
                let Ok(q) = crate::parser::parse_query(&v.text) else { continue };
                let mut k = 0;
                view_sources(&q.body, &mut |name, alias, proc| {
                    k += 1;
                    put(vec![
                        ("RDB$VIEW_NAME", s(&r.name)),
                        ("RDB$RELATION_NAME", s(name)),
                        ("RDB$VIEW_CONTEXT", n(k)),
                        ("RDB$CONTEXT_NAME", s(alias)),
                        ("RDB$CONTEXT_TYPE", n(if proc { 2 } else { cat.relations.get(name).is_some_and(|r| r.is_view()) as i32 })),
                    ]);
                });
            }
        }
        "RDB$DEPENDENCIES" => {
            for (d, k, on, ok, c) in dependencies(&cat) {
                put(vec![("RDB$DEPENDENT_NAME", s(d)), ("RDB$DEPENDED_ON_NAME", s(on)), ("RDB$FIELD_NAME", os(&c)), ("RDB$DEPENDENT_TYPE", n(k)), ("RDB$DEPENDED_ON_TYPE", n(ok))]);
            }
        }
        "RDB$GENERATORS" => {
            for g in cat.generators.values() {
                put(vec![
                    ("RDB$GENERATOR_NAME", s(&g.name)),
                    ("RDB$GENERATOR_ID", n(g.id)),
                    ("RDB$SYSTEM_FLAG", n(if g.system { 6 } else { 0 })),
                    ("RDB$DESCRIPTION", os(&g.comment)),
                    ("RDB$SECURITY_CLASS", s(format!("SQL${}", g.id))),
                    ("RDB$OWNER_NAME", s(&g.owner)),
                    ("RDB$INITIAL_VALUE", n(g.initial)),
                    ("RDB$GENERATOR_INCREMENT", n(g.increment)),
                ]);
            }
        }
        "RDB$EXCEPTIONS" => {
            for x in cat.exceptions.values() {
                put(vec![
                    ("RDB$EXCEPTION_NAME", s(&x.name)),
                    ("RDB$EXCEPTION_NUMBER", n(x.id)),
                    ("RDB$MESSAGE", s(charset::decode(charset::NONE, x.msg.as_bytes()).unwrap_or_default())),
                    ("RDB$DESCRIPTION", os(&x.comment)),
                    ("RDB$SYSTEM_FLAG", n(0)),
                    ("RDB$OWNER_NAME", s(&x.owner)),
                ]);
            }
        }
        "RDB$PROCEDURES" => {
            for r in cat.procedures.values() {
                let src = if r.package.is_some() { Value::Null } else { s(r.text.get(r.body_pos..).unwrap_or(&r.text)) };
                put(vec![
                    ("RDB$PROCEDURE_NAME", s(&r.name)),
                    ("RDB$PROCEDURE_ID", n(r.id)),
                    ("RDB$PROCEDURE_INPUTS", n(r.ins.len() as i32)),
                    ("RDB$PROCEDURE_OUTPUTS", n(r.outs.len() as i32)),
                    ("RDB$DESCRIPTION", os(&r.comment)),
                    ("RDB$PROCEDURE_SOURCE", src),
                    ("RDB$SECURITY_CLASS", s(format!("SQL${}", r.id))),
                    ("RDB$OWNER_NAME", s(&r.owner)),
                    ("RDB$SYSTEM_FLAG", n(0)),
                    ("RDB$PROCEDURE_TYPE", n(if r.selectable { 1 } else { 2 })),
                    ("RDB$VALID_BLR", n(1)),
                    ("RDB$PACKAGE_NAME", os(&r.package)),
                    ("RDB$PRIVATE_FLAG", if r.package.is_some() { n(r.private as i32) } else { Value::Null }),
                    ("RDB$SQL_SECURITY", r.definer.map_or(Value::Null, Value::Bool)),
                ]);
            }
        }
        "RDB$PROCEDURE_PARAMETERS" => {
            for r in cat.procedures.values() {
                for (t, ps) in [(0, &r.ins), (1, &r.outs)] {
                    for (i, p) in ps.iter().enumerate() {
                        let k = i + if t == 1 { r.ins.len() } else { 0 };
                        put(vec![
                            ("RDB$PARAMETER_NAME", s(&p.name)),
                            ("RDB$PROCEDURE_NAME", s(&r.name)),
                            ("RDB$PARAMETER_NUMBER", n(i as i32)),
                            ("RDB$PARAMETER_TYPE", n(t)),
                            ("RDB$FIELD_SOURCE", s(param_source(&cat, p, r.id, k))),
                            ("RDB$DESCRIPTION", os(&p.comment)),
                            ("RDB$SYSTEM_FLAG", n(0)),
                            ("RDB$DEFAULT_SOURCE", p.default.as_ref().map_or(Value::Null, |d| s(format!("= {d}")))),
                            ("RDB$NULL_FLAG", param_null(&cat, p)),
                            ("RDB$PARAMETER_MECHANISM", n((p.like != Like::None) as i32)),
("RDB$RELATION_NAME", param_col(p).map_or(Value::Null, |c| s(c.0))),
("RDB$FIELD_NAME", param_col(p).map_or(Value::Null, |c| s(c.1))),
                            ("RDB$PACKAGE_NAME", os(&r.package)),
                        ]);
                    }
                }
            }
        }
        "RDB$FUNCTIONS" => {
            for r in cat.functions.values() {
                let src = if r.package.is_some() { Value::Null } else { s(r.text.get(r.body_pos..).unwrap_or(&r.text)) };
                put(vec![
                    ("RDB$FUNCTION_NAME", s(&r.name)),
                    ("RDB$DESCRIPTION", os(&r.comment)),
                    ("RDB$RETURN_ARGUMENT", n(0)),
                    ("RDB$SYSTEM_FLAG", n(0)),
                    ("RDB$PACKAGE_NAME", os(&r.package)),
                    ("RDB$PRIVATE_FLAG", if r.package.is_some() { n(r.private as i32) } else { Value::Null }),
                    ("RDB$FUNCTION_SOURCE", src),
                    ("RDB$FUNCTION_ID", n(r.id)),
                    ("RDB$VALID_BLR", n(1)),
                    ("RDB$OWNER_NAME", s(&r.owner)),
                    ("RDB$LEGACY_FLAG", n(0)),
                    ("RDB$DETERMINISTIC_FLAG", n(r.deterministic as i32)),
                    ("RDB$SQL_SECURITY", r.definer.map_or(Value::Null, Value::Bool)),
                ]);
            }
        }
        "RDB$FUNCTION_ARGUMENTS" => {
            for r in cat.functions.values() {
                for (i, p) in r.ret.iter().chain(&r.ins).enumerate() {
                    put(vec![
                        ("RDB$FUNCTION_NAME", s(&r.name)),
                        ("RDB$ARGUMENT_POSITION", n(i as i32)),
                        ("RDB$DESCRIPTION", os(&p.comment)),
                        ("RDB$PACKAGE_NAME", os(&r.package)),
                        ("RDB$ARGUMENT_NAME", if i == 0 { Value::Null } else { s(&p.name) }),
                        ("RDB$FIELD_SOURCE", s(param_source(&cat, p, r.id, i))),
                        ("RDB$DEFAULT_SOURCE", p.default.as_ref().map_or(Value::Null, |d| s(format!("= {d}")))),
                        ("RDB$NULL_FLAG", param_null(&cat, p)),
                        ("RDB$ARGUMENT_MECHANISM", n((p.like != Like::None) as i32)),
("RDB$RELATION_NAME", param_col(p).map_or(Value::Null, |c| s(c.0))),
("RDB$FIELD_NAME", param_col(p).map_or(Value::Null, |c| s(c.1))),
                        ("RDB$SYSTEM_FLAG", n(0)),
                    ]);
                }
            }
        }
        "RDB$PACKAGES" => {
            for p in cat.packages.values() {
                put(vec![
                    ("RDB$PACKAGE_NAME", s(&p.name)),
                    ("RDB$PACKAGE_HEADER_SOURCE", s(&p.header)),
                    ("RDB$PACKAGE_BODY_SOURCE", os(&p.body)),
                    ("RDB$VALID_BODY_FLAG", if p.body.is_some() { n(1) } else { Value::Null }),
                    ("RDB$OWNER_NAME", s(&p.owner)),
                    ("RDB$SYSTEM_FLAG", n(0)),
                    ("RDB$DESCRIPTION", os(&p.comment)),
                    ("RDB$SQL_SECURITY", p.definer.map_or(Value::Null, Value::Bool)),
                ]);
            }
        }
        "RDB$ROLES" => {
            for (name, r) in &cat.roles {
                put(vec![("RDB$ROLE_NAME", s(name)), ("RDB$OWNER_NAME", s(&r.owner)), ("RDB$DESCRIPTION", os(&r.comment)), ("RDB$SYSTEM_FLAG", n((name == "RDB$ADMIN") as i32))]);
            }
        }
        "RDB$AUTH_MAPPING" => cat.mappings.iter().for_each(|m| put(mapping_row(true, m))),
        "SEC$GLOBAL_AUTH_MAPPING" if a.is_server_admin() => a.sec.mappings().iter().for_each(|m| put(mapping_row(false, m))),
        "RDB$USER_PRIVILEGES" => {
            let owned = cat.relations.values().map(|r| (&r.name, &r.owner, ObjKind::Table, "SIUDR"));
            let owned = owned
                .chain(cat.procedures.values().filter(|r| r.package.is_none()).map(|r| (&r.name, &r.owner, ObjKind::Procedure, "X")))
                .chain(cat.functions.values().filter(|r| r.package.is_none()).map(|r| (&r.name, &r.owner, ObjKind::Function, "X")))
                .chain(cat.packages.values().map(|r| (&r.name, &r.owner, ObjKind::Package, "X")))
                .chain(cat.generators.values().map(|r| (&r.name, &r.owner, ObjKind::Generator, "G")))
                .chain(cat.exceptions.values().map(|r| (&r.name, &r.owner, ObjKind::Exception, "G")));
            for (name, owner, k, privs) in owned {
                for p in privs.chars() {
                    put(vec![
                        ("RDB$USER", s(owner)),
                        ("RDB$GRANTOR", s(owner)),
                        ("RDB$PRIVILEGE", s(p.to_string())),
                        ("RDB$GRANT_OPTION", n(1)),
                        ("RDB$RELATION_NAME", s(name)),
                        ("RDB$USER_TYPE", n(8)),
                        ("RDB$OBJECT_TYPE", n(kind_id(k))),
                    ]);
                }
            }
            for g in &cat.grants {
                let ddl = g.object.is_empty();
                let k = match g.kind {
                    k if ddl => ddl_class(k).0,
                    ObjKind::Table | ObjKind::View => 0,
                    k => kind_id(k),
                };
                put(vec![
                    ("RDB$USER", s(&g.grantee)),
                    ("RDB$GRANTOR", s(&g.grantor)),
                    ("RDB$PRIVILEGE", s(g.privilege.to_string())),
                    ("RDB$GRANT_OPTION", n(if g.option { if g.privilege == 'M' { 2 } else { 1 } } else { 0 })),
                    ("RDB$RELATION_NAME", s(if ddl { format!("SQL${}", ddl_class(g.kind).1) } else { g.object.clone() })),
                    ("RDB$FIELD_NAME", os(&g.field)),
                    ("RDB$USER_TYPE", n(kind_id(g.grantee_kind))),
                    ("RDB$OBJECT_TYPE", n(k)),
                ]);
            }
        }
        "RDB$CHARACTER_SETS" => {
            for c in charset::all() {
                put(vec![
                    ("RDB$CHARACTER_SET_NAME", s(c.name)),
                    ("RDB$DEFAULT_COLLATE_NAME", s(cat.default_colls.get(&c.id).map_or(c.name, |x| x))),
                    ("RDB$CHARACTER_SET_ID", n(c.id)),
                    ("RDB$SYSTEM_FLAG", n(1)),
                    ("RDB$BYTES_PER_CHARACTER", n(c.bytes)),
                    ("RDB$OWNER_NAME", s("SYSDBA")),
                ]);
            }
        }
        "RDB$COLLATIONS" => {
            for c in charset::collations() {
                put(vec![
                    ("RDB$COLLATION_NAME", s(c.name)),
                    ("RDB$COLLATION_ID", n(c.id)),
                    ("RDB$CHARACTER_SET_ID", n(c.cs)),
                    ("RDB$COLLATION_ATTRIBUTES", n(c.attr)),
                    ("RDB$SYSTEM_FLAG", n(1)),
                    ("RDB$OWNER_NAME", s("SYSDBA")),
                ]);
            }
            for c in cat.collations.values() {
                put(vec![
                    ("RDB$COLLATION_NAME", s(&c.name)),
                    ("RDB$COLLATION_ID", n(c.coll.id)),
                    ("RDB$CHARACTER_SET_ID", n(c.cs)),
                    ("RDB$COLLATION_ATTRIBUTES", n(1 + 2 * c.coll.ci as i32 + 4 * c.coll.ai as i32)),
                    ("RDB$SYSTEM_FLAG", n(0)),
                    ("RDB$BASE_COLLATION_NAME", os(&c.base)),
                ]);
            }
        }
        "RDB$TYPES" => {
            for l in include_str!("../data/types.txt").lines() {
                let p: Vec<&str> = l.splitn(3, ':').collect();
                if let [f, t, name] = p[..] {
                    put(vec![("RDB$FIELD_NAME", s(f)), ("RDB$TYPE", n(t.parse::<i32>().unwrap_or(0))), ("RDB$TYPE_NAME", s(name)), ("RDB$SYSTEM_FLAG", n(1))]);
                }
            }
        }
        "RDB$TIME_ZONES" => {
            for (i, z) in dt::zone_names().iter().enumerate() {
                put(vec![("RDB$TIME_ZONE_ID", n(65535 - i as i32)), ("RDB$TIME_ZONE_NAME", s(z))]);
            }
        }
        "RDB$KEYWORDS" => {
            for l in include_str!("../data/keywords.txt").lines() {
                if let Some((w, r)) = l.rsplit_once(':') {
                    put(vec![("RDB$KEYWORD_NAME", s(w)), ("RDB$KEYWORD_RESERVED", Value::Bool(r == "TRUE"))]);
                }
            }
        }
        "MON$DATABASE" => {
            let (oat, next, _) = a.db.counters();
            put(vec![
                ("MON$DATABASE_NAME", s(a.db.path.display().to_string())),
                ("MON$PAGE_SIZE", n(8192)),
                ("MON$ODS_MAJOR", n(13)),
                ("MON$ODS_MINOR", n(1)),
                ("MON$OLDEST_TRANSACTION", n(oat.saturating_sub(1))),
                ("MON$OLDEST_ACTIVE", n(oat)),
                ("MON$OLDEST_SNAPSHOT", n(oat)),
                ("MON$NEXT_TRANSACTION", n(next)),
                ("MON$PAGE_BUFFERS", n(2048)),
                ("MON$SQL_DIALECT", n(3)),
                ("MON$SHUTDOWN_MODE", n(0)),
                ("MON$SWEEP_INTERVAL", n(20000)),
                ("MON$READ_ONLY", n(0)),
                ("MON$FORCED_WRITES", n(a.db.sync as i32)),
                ("MON$RESERVE_SPACE", n(1)),
                ("MON$CREATION_DATE", Value::TsTz(cat.created.0, cat.created.1, a.tz.get())),
                ("MON$PAGES", n(a.db.file_size() / 8192)),
                ("MON$STAT_ID", n(1)),
                ("MON$BACKUP_STATE", n(0)),
                ("MON$OWNER", s(&cat.owner)),
                ("MON$SEC_DATABASE", s("Default")),
                ("MON$CRYPT_STATE", n(0)),
                ("MON$GUID", s(&cat.guid)),
                ("MON$FILE_ID", s(&cat.guid)),
                ("MON$NEXT_ATTACHMENT", n(a.db.next_att.load(std::sync::atomic::Ordering::Relaxed))),
                ("MON$NEXT_STATEMENT", n(a.db.next_stmt.load(std::sync::atomic::Ordering::Relaxed))),
                ("MON$REPLICA_MODE", n(0)),
            ]);
        }
        "MON$ATTACHMENTS" => {
            for (id, m) in a.db.attachments() {
                if !a.is_admin() && m.user != a.user {
                    continue;
                }
                put(vec![
                    ("MON$ATTACHMENT_ID", n(id)),
                    ("MON$SERVER_PID", n(std::process::id())),
                    ("MON$STATE", n(m.busy() as i32)),
                    ("MON$ATTACHMENT_NAME", s(a.db.path.display().to_string())),
                    ("MON$USER", s(&m.user)),
                    ("MON$ROLE", s(&m.role)),
                    ("MON$REMOTE_PROTOCOL", s("TCPv4")),
                    ("MON$REMOTE_ADDRESS", s(&m.client.address)),
                    ("MON$REMOTE_PID", if m.client.pid != 0 { n(m.client.pid) } else { Value::Null }),
                    ("MON$CHARACTER_SET_ID", n(m.cs)),
                    ("MON$TIMESTAMP", Value::TsTz(m.started.0, m.started.1, a.tz.get())),
                    ("MON$GARBAGE_COLLECTION", n(1)),
                    ("MON$REMOTE_PROCESS", s(&m.client.process)),
                    ("MON$STAT_ID", n(id + 1)),
                    ("MON$CLIENT_VERSION", s(&m.client.version)),
                    ("MON$REMOTE_HOST", s(&m.client.host)),
                    ("MON$REMOTE_OS_USER", s(&m.client.os_user)),
                    ("MON$AUTH_METHOD", s(&m.method)),
                    ("MON$SYSTEM_FLAG", n(0)),
                    ("MON$WIRE_COMPRESSED", Value::Bool(m.client.compressed)),
                    ("MON$WIRE_ENCRYPTED", Value::Bool(!m.client.crypt.is_empty())),
                    ("MON$WIRE_CRYPT_PLUGIN", if m.client.crypt.is_empty() { Value::Null } else { s(&m.client.crypt) }),
                    ("MON$SESSION_TIMEZONE", s(dt::zone_name(a.tz.get()))),
                    ("MON$PARALLEL_WORKERS", n(1)),
                ]);
            }
        }
        "MON$STATEMENTS" => {
            for (id, m) in a.db.attachments() {
                if !a.is_admin() && m.user != a.user {
                    continue;
                }
                for (sid, st) in &m.stmts {
                    put(vec![
                        ("MON$STATEMENT_ID", n(*sid)),
                        ("MON$ATTACHMENT_ID", n(id)),
                        ("MON$TRANSACTION_ID", if st.tx == 0 { Value::Null } else { n(st.tx) }),
                        ("MON$STATE", n(st.active as i32)),
                        ("MON$TIMESTAMP", if st.active { Value::TsTz(st.since.0, st.since.1, a.tz.get()) } else { Value::Null }),
                        ("MON$SQL_TEXT", s(&st.sql)),
                        ("MON$STAT_ID", n(100_000 + sid)),
                    ]);
                }
            }
        }
        "MON$TRANSACTIONS" => {
            let (oat, _, _) = a.db.counters();
            let act = a.db.active.lock().unwrap_or_else(|e| e.into_inner());
            for (id, t) in act.iter() {
                let m = t.mode;
                let iso = if m.read_committed { 4 } else { m.opts.min(1) as i32 ^ 1 };
                put(vec![
                    ("MON$TRANSACTION_ID", n(*id)),
                    ("MON$ATTACHMENT_ID", n(t.att)),
                    ("MON$STATE", n((*id == snap.tx) as i32)),
                    ("MON$TIMESTAMP", Value::TsTz(t.started.0, t.started.1, a.tz.get())),
                    ("MON$TOP_TRANSACTION", n(*id)),
                    ("MON$OLDEST_TRANSACTION", n(oat)),
                    ("MON$OLDEST_ACTIVE", n(oat)),
                    ("MON$ISOLATION_MODE", n(iso)),
                    ("MON$LOCK_TIMEOUT", n(m.timeout.map_or(-1, |t| t as i32))),
                    ("MON$READ_ONLY", n(m.read_only as i32)),
                    ("MON$AUTO_COMMIT", n(0)),
                    ("MON$AUTO_UNDO", n(1)),
                    ("MON$STAT_ID", n(200_000 + id)),
                ]);
            }
        }
        "MON$CONTEXT_VARIABLES" => {
            for (k, v) in a.ctx_session.borrow().iter() {
                put(vec![("MON$ATTACHMENT_ID", n(a.id)), ("MON$VARIABLE_NAME", s(k)), ("MON$VARIABLE_VALUE", s(v))]);
            }
            for (t, m) in a.ctx_tx.borrow().iter() {
                for (k, v) in m.iter().filter(|(k, _)| !k.starts_with('\u{1}')) {
                    put(vec![("MON$TRANSACTION_ID", n(*t)), ("MON$VARIABLE_NAME", s(k)), ("MON$VARIABLE_VALUE", s(v))]);
                }
            }
        }
        "MON$MEMORY_USAGE" => {
            let used = std::fs::read_to_string("/proc/self/statm").ok().and_then(|t| t.split(' ').nth(1).and_then(|x| x.parse::<i64>().ok())).unwrap_or(0) * 4096;
            put(vec![("MON$STAT_ID", n(1)), ("MON$STAT_GROUP", n(0)), ("MON$MEMORY_USED", n(used)), ("MON$MEMORY_ALLOCATED", n(used)), ("MON$MAX_MEMORY_USED", n(used)), ("MON$MAX_MEMORY_ALLOCATED", n(used))]);
        }
        "SEC$USERS" => {
            for u in a.sec.list() {
                if !a.is_server_admin() && u.name != a.server_user {
                    continue;
                }
                put(vec![
                    ("SEC$USER_NAME", s(&u.name)),
                    ("SEC$FIRST_NAME", os(&u.first)),
                    ("SEC$MIDDLE_NAME", os(&u.middle)),
                    ("SEC$LAST_NAME", os(&u.last)),
                    ("SEC$ACTIVE", Value::Bool(u.active)),
                    ("SEC$ADMIN", Value::Bool(u.admin)),
                    ("SEC$DESCRIPTION", os(&u.comment)),
                    ("SEC$PLUGIN", s("Srp")),
                ]);
            }
        }
        "SEC$USER_ATTRIBUTES" => {
            for u in a.sec.list() {
                if !a.is_server_admin() && u.name != a.server_user {
                    continue;
                }
                for (k, v) in &u.tags {
                    put(vec![("SEC$USER_NAME", s(&u.name)), ("SEC$KEY", s(k)), ("SEC$VALUE", s(v)), ("SEC$PLUGIN", s("Srp"))]);
                }
            }
        }
        "RDB$PUBLICATIONS" => put(vec![("RDB$PUBLICATION_NAME", s("RDB$DEFAULT")), ("RDB$OWNER_NAME", s("SYSDBA")), ("RDB$SYSTEM_FLAG", n(1)), ("RDB$ACTIVE_FLAG", n(0)), ("RDB$AUTO_ENABLE", n(0))]),
        // As demais existem para que as consultas funcionem, mas são sempre vazias.
        _ => {}
    }
    Ok(out)
}

fn view_sources(b: &crate::ast::Body, f: &mut dyn FnMut(&str, &str, bool)) {
    use crate::ast::{Body, From};
    fn from(x: &From, f: &mut dyn FnMut(&str, &str, bool)) {
        match x {
            From::Table { name, args, alias, .. } => f(name, alias.as_deref().unwrap_or(name), args.is_some()),
            From::Derived { query, .. } => view_sources(&query.body, f),
            From::Join { left, right, .. } => {
                from(left, f);
                from(right, f);
            }
        }
    }
    match b {
        Body::Select(s) => s.from.iter().for_each(|x| from(x, f)),
        Body::Union(l, r, _) => {
            view_sources(l, f);
            view_sources(r, f);
        }
        Body::Paren(q) => view_sources(&q.body, f),
    }
}

/// Tipos dos gatilhos internos que aplicam as ações de uma chave estrangeira.
pub fn fk_triggers<'a>(on_update: &'a RefAction, on_delete: &'a RefAction) -> impl Iterator<Item = i32> + 'a {
    [(on_update, 4), (on_delete, 6)].into_iter().filter(|(a, _)| !matches!(a, RefAction::NoAction)).map(|(_, t)| t)
}

/// Índices das tabelas de sistema: nome, tabela, único, colunas, tipo, restrição, número, inativo e segmentos.
fn sys_indices() -> &'static Vec<Vec<&'static str>> {
    static T: std::sync::OnceLock<Vec<Vec<&'static str>>> = std::sync::OnceLock::new();
    T.get_or_init(|| include_str!("../data/sys_indices.txt").lines().map(|l| l.split(':').collect()).filter(|v: &Vec<&str>| v.len() == 9).collect())
}

/// Domínio de um parâmetro; `TYPE OF COLUMN` aponta para o da coluna.
fn param_source(cat: &Catalog, p: &Param, id: u32, i: usize) -> String {
    let col = |t: &str, c: &str| {
        let r = cat.relations.get(t)?;
        let f = r.field(c)?;
        Some(f.domain.clone().unwrap_or_else(|| implicit(r.id, f.id)))
    };
    match &p.like {
        Like::Domain(d) => Some(d.clone()),
        Like::Column(t, c) => col(t, c),
        Like::None => p.domain.clone(),
    }
    .unwrap_or_else(|| implicit(id, i))
}
/// Só o NOT NULL escrito no parâmetro, não o que vem do domínio.
fn param_null(cat: &Catalog, p: &Param) -> Value {
    flag(p.not_null && !p.domain.as_ref().and_then(|d| cat.domains.get(d)).is_some_and(|d| d.not_null))
}
fn param_col(p: &Param) -> Option<(&str, &str)> {
    if let Like::Column(t, c) = &p.like { Some((t, c)) } else { None }
}
/// Privilégios de DDL valem para um tipo de objeto, com número e nome próprios.
pub(crate) fn ddl_class(k: ObjKind) -> (i32, &'static str) {
    match k {
        ObjKind::Database => (21, "DATABASE"),
        ObjKind::View => (23, "VIEWS"),
        ObjKind::Procedure => (24, "PROCEDURES"),
        ObjKind::Function => (25, "FUNCTIONS"),
        ObjKind::Package => (26, "PACKAGES"),
        ObjKind::Generator => (27, "GENERATORS"),
        ObjKind::Domain => (28, "DOMAINS"),
        ObjKind::Exception => (29, "EXCEPTIONS"),
        ObjKind::Role => (30, "ROLES"),
        ObjKind::CharSet => (31, "CHARSETS"),
        ObjKind::Collation => (32, "COLLATIONS"),
        ObjKind::Filter => (33, "FILTERS"),
        _ => (22, "TABLES"),
    }
}
