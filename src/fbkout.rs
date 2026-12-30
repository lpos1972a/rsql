//! Gravação de cópias `.fbk` que o `gbak` do Firebird 5 restaura.
//!
//! O arquivo leva tabelas, domínios, dados, sequências, exceções, índices, chaves, papéis e
//! privilégios. O Firebird guarda procedures, gatilhos, visões e expressões também compilados
//! (BLR), que o RSQL não produz. Por isso eles vão, em SQL, num script para rodar depois de
//! restaurar: quem os compila é o próprio Firebird.

use crate::ast::*;
use crate::catalog::*;
use crate::charset;
use crate::datetime as dt;
use crate::error::*;
use crate::exec::{Att, Ctx};
use crate::extfile;
use crate::fbk::rec;
use crate::store::TxMode;
use crate::sys;
use crate::value::*;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs::File;
use std::io::{BufWriter, Write};
use std::path::{Path, PathBuf};
use std::sync::Arc;

const TX: TxMode = TxMode { read_only: true, timeout: None, read_committed: false, opts: 0 };
const SEGMENT: usize = 32_000;

struct Out(BufWriter<File>, usize);
impl Out {
    fn raw(&mut self, b: &[u8]) -> Res<&mut Self> {
        self.1 += b.len();
        self.0.write_all(b)?;
        Ok(self)
    }
    fn kind(&mut self, k: u8) -> Res<&mut Self> {
        self.raw(&[k])
    }
    fn end(&mut self) -> Res<()> {
        self.raw(&[0]).map(|_| ())
    }
    fn int(&mut self, tag: u8, v: i64) -> Res<&mut Self> {
        match i32::try_from(v) {
            Ok(v) => self.raw(&[tag, 4])?.raw(&v.to_le_bytes()),
            Err(_) => self.raw(&[tag, 8])?.raw(&v.to_le_bytes()),
        }
    }
    fn flag(&mut self, tag: u8, v: bool) -> Res<&mut Self> {
        self.raw(&[tag, 1, v as u8])
    }
    /// Texto de até 255 bytes; nomes não passam disso.
    fn text(&mut self, tag: u8, s: &str) -> Res<&mut Self> {
        let n = u8::try_from(s.len()).map_err(|_| gds("random").s(format!("text too long for a Firebird backup: {}", s.chars().take(40).collect::<String>())))?;
        self.raw(&[tag, n])?.raw(s.as_bytes())
    }
    /// Texto guardado em blob, com um zero no fim.
    fn long(&mut self, tag: u8, s: &Option<String>) -> Res<&mut Self> {
        let Some(s) = s else { return Ok(self) };
        self.int(tag, s.len() as i64 + 1)?.raw(s.as_bytes())?.raw(&[0])
    }
    /// O inverso de `Input::packed`.
    fn packed(&mut self, b: &[u8]) -> Res<()> {
        let run = |i: usize| b[i..].iter().take(127).take_while(|c| **c == b[i]).count();
        let mut i = 0;
        while i < b.len() {
            let n = run(i);
            if n >= 3 {
                self.raw(&[(n as i32).wrapping_neg() as u8, b[i]])?;
                i += n;
                continue;
            }
            let from = i;
            while i < b.len() && i - from < 127 && !(i + 2 < b.len() && b[i] == b[i + 1] && b[i] == b[i + 2]) {
                i += 1;
            }
            self.raw(&[(i - from) as u8])?.raw(&b[from..i])?;
        }
        Ok(())
    }
}

/// Valor em formato portátil (XDR). O que é nulo ocupa o mesmo lugar, zerado.
fn xdr(o: &mut Vec<u8>, d: &Desc, v: &Value) -> Res<()> {
    let pad = |o: &mut Vec<u8>, n: usize| o.resize(o.len() + n.next_multiple_of(4) - n, 0);
    match d.ty {
        Ty::Blob(_) | Ty::Array(_) => return Err(gds("wish_list")),
        Ty::Text(_) | Ty::Varying(_) | Ty::Bool => {
            let mut b = vec![0; extfile::size(d).0];
            extfile::put(&mut b, d, v)?;
            if let Ty::Varying(_) = d.ty {
                let n = u16::from_le_bytes([b[0], b[1]]) as usize;
                o.extend((n as u32).to_be_bytes());
                b.drain(..2);
                b.truncate(n);
            }
            let n = b.len();
            o.extend(b);
            pad(o, n);
        }
        Ty::Dec16 | Ty::Dec34 => {
            let n = if d.ty == Ty::Dec16 { 8 } else { 16 };
            match v {
                Value::Dec(x) => o.extend(x.encode(n)),
                _ => o.resize(o.len() + n, 0),
            }
        }
        // Inteiros curtos ocupam quatro bytes.
        Ty::Short => o.extend(match v {
            Value::Int(x, _) => (*x as i32).to_be_bytes(),
            _ => [0; 4],
        }),
        // Partes de 4 bytes, da mais alta para a mais baixa, ou na ordem dos campos.
        _ => {
            let mut b = vec![0; extfile::size(d).0];
            extfile::put(&mut b, d, v)?;
            if let Ty::Int64 | Ty::Int128 | Ty::Double | Ty::Long | Ty::Float = d.ty {
                b.reverse();
            } else {
                b.chunks_mut(4).for_each(<[u8]>::reverse);
            }
            o.extend(b);
        }
    }
    Ok(())
}
/// Tamanho e alinhamento na mensagem do gbak em memória.
fn message(d: &Desc) -> (usize, usize) {
    match d.ty {
        Ty::Blob(_) | Ty::Array(_) | Ty::TimeTz => (8, 4),
        Ty::TimestampTz => (12, 4),
        _ => extfile::size(d),
    }
}

fn q(n: &str) -> String {
    format!("\"{}\"", n.replace('"', "\"\""))
}
fn list(v: &[String]) -> String {
    v.iter().map(|c| q(c)).collect::<Vec<_>>().join(", ")
}
fn lit(s: &str) -> String {
    format!("'{}'", s.replace('\'', "''"))
}
/// Nome dado pelo banco, que o Firebird escolhe de novo.
fn auto_name(n: &str, prefix: &str) -> bool {
    n.strip_prefix(prefix).is_some_and(|r| !r.is_empty() && r.bytes().all(|c| c.is_ascii_digit()))
}
fn element(d: &Desc) -> Desc {
    if let Ty::Array(a) = d.ty { a.elem } else { *d }
}

/// O que vai no script, na ordem em que precisa rodar.
#[derive(Default)]
struct Script {
    cmds: Vec<String>,
}
impl Script {
    fn add(&mut self, s: impl Into<String>) {
        self.cmds.push(s.into());
    }
    fn text(&self, db: &str) -> String {
        // O terminador não pode aparecer em nenhum comando.
        let term = ["^", "^^", "@@", "$$", "~~~", "@#@", "<<<>>>"].into_iter().find(|t| !self.cmds.iter().any(|c| c.contains(t))).unwrap_or("@#$#@");
        let mut s = format!(
            "/* Segunda parte da cópia do banco {}, feita pelo RSQL.\n   Rode depois de restaurar o .fbk no Firebird, como dono do banco ou SYSDBA:\n   isql -ch utf8 -user sysdba -i ESTE_ARQUIVO servidor:banco.fdb */\n\nSET SQL DIALECT 3;\nSET AUTODDL ON;\nSET TERM {term} ;\n\n",
            db.replace("*/", "* /")
        );
        for c in &self.cmds {
            s += &format!("{} {term}\n\n", c.trim_end());
        }
        s + &format!("SET TERM ; {term}\n")
    }
}

struct Backup<'a> {
    a: &'a Att,
    c: Ctx,
    cat: Arc<Catalog>,
    o: Out,
    s: Script,
    log: String,
    warnings: usize,
    meta_only: bool,
    /// Número no Firebird das collations criadas no banco.
    colls: HashMap<u16, i64>,
    /// Chaves cujas ações dependem de gatilhos compilados; elas e seus índices vão no script.
    late: HashSet<String>,
    implicit: usize,
    classes: usize,
}

impl Backup<'_> {
    fn say(&mut self, m: impl std::fmt::Display) {
        self.log += &format!("gbak:{m}\n");
    }
    fn warn(&mut self, m: impl std::fmt::Display) {
        self.warnings += 1;
        self.log += &format!("gbak: WARNING:{m}\n");
    }

    /// Classe de segurança de um objeto. Sem ela, o gbak o toma por um de versão antiga e dá uso a todos.
    fn class(&mut self, tag: u8) -> Res<()> {
        self.classes += 1;
        self.o.text(tag, &format!("SQL${}", 1000 + self.classes)).map(|_| ())
    }

    fn run(&mut self) -> Res<()> {
        let name = self.a.db.path.display().to_string();
        let short: String = name.chars().rev().take(60).collect::<Vec<_>>().into_iter().rev().collect();
        let (d, t) = dt::now_utc();
        let now = Value::Ts(d, t).to_text(&self.a.sess());
        self.o.kind(0)?.int(2, 11)?.int(4, 1)?.int(5, 1)?.int(6, 262_144)?.int(8, 1)?.text(7, &short)?.text(1, &now)?.end()?;
        self.o.kind(rec::PHYSICAL)?.int(14, 3)?.int(5, 8192)?.int(8, 20_000)?.int(12, 1)?.text(1, &short)?.end()?;
        let cat = self.cat.clone();
        self.o.kind(rec::DATABASE)?.long(10, &cat.comment)?.text(11, charset::by_id(cat.charset).name)?;
        if cat.linger != 0 {
            self.o.int(16, cat.linger as i64)?;
        }
        self.o.flag(20, false)?.flag(21, false)?.end()?;
        self.basics(&cat)?;
        self.relations(&cat)?;
        for r in cat.relations.values().filter(|r| matches!(r.kind, RelKind::Table | RelKind::GttDelete | RelKind::GttPreserve | RelKind::External)) {
            self.data(&cat, r)?;
        }
        self.constraints(&cat)?;
        self.security(&cat)?;
        self.o.kind(rec::END)?;
        // O gbak grava em blocos.
        let rest = self.o.1.next_multiple_of(1024) - self.o.1;
        self.o.raw(&vec![0; rest])?;
        self.script(&cat);
        Ok(())
    }

    // ------------------------------------------------------------ definições no arquivo

    fn basics(&mut self, cat: &Catalog) -> Res<()> {
        let mut used: HashMap<u8, i64> = HashMap::new();
        for c in cat.collations.values() {
            let n = used.entry(c.cs).or_insert(126);
            self.colls.insert(c.coll.id, *n);
            *n -= 1;
        }
        for d in cat.domains.values() {
            self.say(format!("    writing domain {}", d.name));
            self.domain(&d.name, &d.desc, d.not_null, &d.comment, &d.owner)?;
        }
        for r in cat.relations.values().filter(|r| !r.is_view()) {
            for f in r.fields.iter().filter(|f| f.domain.is_none() && f.computed.is_none()) {
                // Na mesma ordem em que `relations` os cita.
                self.implicit += 1;
                let n = self.implicit_name(cat, self.implicit);
                self.domain(&n, &f.desc, false, &None, &r.owner)?;
            }
        }
        for (cs, n) in &cat.default_colls {
            self.o.kind(rec::CHARSET)?.text(1, charset::by_id(*cs).name)?.text(4, n)?.end()?;
        }
        for c in cat.collations.values() {
            let id = self.colls[&c.coll.id];
            // O que já vem da collation de base não é atributo desta.
            let from = c.base.as_ref().and_then(|b| charset::coll_by_name(c.cs, b)).unwrap_or_default();
            let attrs = 1 | ((c.coll.ci && !from.ci) as i64) << 1 | ((c.coll.ai && !from.ai) as i64) << 2;
            self.o.kind(rec::COLLATION)?.text(1, &c.name)?.int(2, id)?.int(3, c.cs as i64)?.int(4, attrs)?;
            if let Some(b) = &c.base {
                self.o.text(9, b)?;
            }
            self.class(11)?;
            self.o.text(12, &cat.owner)?.end()?;
        }
        Ok(())
    }
    /// Nome de um domínio implícito, fora dos que o usuário possa ter criado assim.
    fn implicit_name(&self, cat: &Catalog, k: usize) -> String {
        let base = cat.domains.keys().filter_map(|d| d.strip_prefix("RDB$")?.parse::<usize>().ok()).max().unwrap_or(0);
        format!("RDB${}", base + k)
    }
    /// Tipo, nas etiquetas comuns a domínios e colunas.
    fn desc(&mut self, d: &Desc, domain: bool) -> Res<()> {
        let e = element(d);
        let (t, len, scale, sub, prec, chars) = sys::type_info(&e);
        self.o.int(8, t as i64)?.int(10, len as i64)?.int(9, sub as i64)?.int(11, scale as i64)?;
        if let (Ty::Blob(_), true) = (e.ty, domain) {
            self.o.int(12, 80)?;
        }
        if let (Some(p), true) = (prec, domain) {
            self.o.int(44, p as i64)?;
        }
        if let (Some(n), true) = (chars, domain) {
            self.o.int(41, n as i64)?;
        }
        if e.is_text() || e.ty == Ty::Blob(1) {
            self.o.int(42, e.cs as i64)?;
            if domain {
                self.o.int(43, self.coll(&e))?;
            }
        }
        Ok(())
    }
    fn coll(&self, d: &Desc) -> i64 {
        self.colls.get(&d.coll.id).copied().unwrap_or(d.coll.id as i64)
    }
    fn domain(&mut self, name: &str, d: &Desc, not_null: bool, comment: &Option<String>, owner: &str) -> Res<()> {
        self.o.kind(rec::DOMAIN)?.text(1, name)?;
        self.desc(d, true)?;
        self.o.long(35, comment)?;
        if not_null {
            self.o.int(38, 1)?;
        }
        if let Ty::Array(a) = d.ty {
            self.o.int(29, a.dims.len() as i64)?;
        }
        if !name.starts_with("RDB$") {
            self.class(25)?;
        }
        self.o.text(45, owner)?.end()?;
        if let Ty::Array(a) = d.ty {
            for (i, (l, u)) in a.dims.iter().enumerate() {
                self.o.kind(rec::DIMENSION)?.text(1, name)?.int(29, i as i64)?.int(32, *l as i64)?.int(33, *u as i64)?.end()?;
            }
        }
        Ok(())
    }

    fn relations(&mut self, cat: &Catalog) -> Res<()> {
        let mut k = 0;
        for r in cat.relations.values().filter(|r| !r.is_view()) {
            self.say(format!("    writing table {}", r.name));
            self.o.kind(rec::RELATION)?.text(1, &r.name)?.int(16, 1)?;
            self.class(8)?;
            self.o.long(13, &r.comment)?.text(12, &r.owner)?;
            if let Some(f) = &r.file {
                self.o.text(17, f)?;
            }
            self.o.int(18, match r.kind {
                RelKind::External => 2,
                RelKind::GttPreserve => 4,
                RelKind::GttDelete => 5,
                _ => 0,
            })?;
            if let Some(d) = r.definer {
                self.o.flag(20, d)?;
            }
            self.o.end()?;
            for (i, f) in stored(r).enumerate() {
                let source = f.domain.clone().unwrap_or_else(|| {
                    k += 1;
                    self.implicit_name(cat, k)
                });
                self.o.kind(rec::FIELD)?.text(1, &f.name)?.text(2, &source)?.long(35, &f.comment)?.int(13, i as i64)?;
                self.desc(&f.desc, false)?;
                self.o.int(22, i as i64 + 1)?.int(24, 0)?.int(34, 1)?;
                if f.collate.is_some() && f.domain.is_some() {
                    self.o.int(43, self.coll(&element(&f.desc)))?;
                }
                let of_domain = f.domain.as_ref().and_then(|d| cat.domains.get(d)).is_some_and(|d| d.not_null);
                if f.not_null && (!of_domain || r.constraints.iter().any(|c| matches!(&c.kind, ConType::NotNull { col } if *col == f.name))) {
                    self.o.int(38, 1)?;
                }
                if let Some(g) = &f.identity {
                    self.o.text(46, &g.generator)?.int(47, !g.always as i64)?;
                }
                if let Ty::Array(a) = f.desc.ty {
                    self.o.int(29, a.dims.len() as i64)?;
                    for (l, u) in &a.dims {
                        self.o.int(32, *l as i64)?.int(33, *u as i64)?;
                    }
                }
                self.o.end()?;
            }
            self.o.kind(rec::RELATION_END)?;
        }
        for g in cat.generators.values() {
            let v = self.a.db.gen_add(g.id, 0);
            self.say(format!("    writing generator {} value: {v}", g.name));
            self.o.kind(rec::GENERATOR)?.text(1, &g.name)?.raw(&[3, 8])?.raw(&v.to_le_bytes())?.long(4, &g.comment)?;
            if g.system {
                self.o.int(7, 6)?;
            }
            self.class(5)?;
            self.o.text(6, &g.owner)?.raw(&[8, 8])?.raw(&g.initial.to_le_bytes())?.int(9, g.increment)?.end()?;
        }
        for x in cat.exceptions.values() {
            self.say(format!("    writing exception {}", x.name));
            self.o.kind(rec::EXCEPTION)?.text(1, &x.name)?;
            if x.msg.len() < 255 {
                self.o.text(2, &x.msg)?;
            } else {
                let n = u16::try_from(x.msg.len()).map_err(|_| gds("random").s(format!("message of exception {} too long", x.name)))?;
                self.o.raw(&[5])?.raw(&n.to_le_bytes())?.raw(x.msg.as_bytes())?;
            }
            self.o.long(4, &x.comment)?;
            self.class(6)?;
            self.o.text(7, &x.owner)?.end()?;
        }
        Ok(())
    }

    // ------------------------------------------------------------ dados

    fn data(&mut self, cat: &Catalog, r: &Arc<Relation>) -> Res<()> {
        self.o.kind(rec::RELATION_DATA)?.text(1, &r.name)?.end()?;
        let list: Vec<_> = cat.table_indexes(&r.name).filter(|i| in_file(cat, i) && !self.late.contains(&i.name)).collect();
        for i in list {
            self.say(format!("    writing index {}", i.name));
            self.o.kind(rec::INDEX)?.text(1, &i.name)?.int(2, i.cols.len() as i64)?.int(3, !i.active as i64)?.int(4, i.unique as i64)?;
            for c in &i.cols {
                self.o.text(5, c)?;
            }
            self.o.long(9, &i.comment)?.int(7, i.desc as i64)?;
            if let Some(ConType::Foreign { ref_index, .. }) = r.constraints.iter().map(|c| &c.kind).find(|k| matches!(k, ConType::Foreign { index, .. } if *index == i.name)) {
                self.o.text(8, ref_index)?;
            }
            self.o.end()?;
        }
        if r.kind == RelKind::Table && !self.meta_only {
            self.rows(r)?;
        }
        self.o.kind(rec::RELATION_END)?;
        Ok(())
    }

    fn rows(&mut self, r: &Arc<Relation>) -> Res<()> {
        self.say(format!("    writing data for table {}", r.name));
        let cols: Vec<&Field> = stored(r).collect();
        // Tamanho da mensagem em memória, com um indicador de nulo de dois bytes por coluna.
        let len = cols.iter().fold(0usize, |at, f| {
            let (n, align) = message(&f.desc);
            at.next_multiple_of(align) + n
        });
        let len = len.next_multiple_of(2) + 2 * cols.len();
        let t = self.a.table(r, &self.c.tx)?;
        let (mut from, end, mut count) = (Some(0), t.read().next_recno(), 0u64);
        let s = self.a.sess();
        let mut odd = HashSet::new();
        while let Some(at) = from {
            let mut rows = vec![];
            from = t.scan(&self.a.db, self.c.snap(), at, end, 1024, &mut rows)?;
            self.a.check_cancel()?;
            for (_, row) in rows {
                let mut vals = Vec::with_capacity(cols.len());
                for f in &cols {
                    let v = row.get(f.id).cloned().unwrap_or_default();
                    vals.push(if f.retyped { cast(&v, &f.desc, &s)? } else { v });
                }
                let mut b = vec![];
                let mut extra: Vec<(usize, &Desc, Arc<Blob>)> = vec![];
                for (i, (f, v)) in cols.iter().zip(&vals).enumerate() {
                    if !f.desc.is_blob() && !f.desc.is_array() {
                        xdr(&mut b, &f.desc, v).map_err(|e| gds("random").s(format!("table {}, column {}", r.name, f.name)).chain(&e))?;
                        continue;
                    }
                    // O identificador só importa por ser zero ou não; um blob vazio não tem registro próprio.
                    let full = match v {
                        Value::Blob(x) if !x.is_empty() || f.desc.is_array() => Some(x.clone()),
                        _ => None,
                    };
                    b.extend([0, 0, 0, 0x80 * full.is_some() as u8, 0, 0, 0, full.is_some() as u8]);
                    extra.extend(full.map(|x| (i + 1, &f.desc, x)));
                }
                for v in &vals {
                    b.extend((-(v.is_null() as i32)).to_be_bytes());
                }
                self.o.kind(rec::DATA)?.int(1, len as i64)?.int(17, b.len() as i64)?.raw(&[2])?.packed(&b)?;
                for (n, d, x) in extra {
                    if let Ty::Array(a) = d.ty {
                        if !self.array(n, &a, &x)? && odd.insert(n) {
                            self.warn(format!("table {}, column {}: arrays with other bounds were fitted to the column", r.name, cols[n - 1].name));
                        }
                        continue;
                    }
                    let b = x.data()?;
                    let parts = b.len().div_ceil(SEGMENT);
                    self.o.kind(rec::BLOB)?.int(3, n as i64)?.int(6, b.len().min(SEGMENT) as i64)?.int(5, parts as i64)?.int(4, 0)?.raw(&[7])?;
                    for p in b.chunks(SEGMENT) {
                        self.o.raw(&(p.len() as u16).to_le_bytes())?.raw(p)?;
                    }
                }
                count += 1;
            }
        }
        self.say(format!("    {count} records written"));
        Ok(())
    }
    fn array(&mut self, n: usize, a: &crate::array::ArrayTy, x: &Blob) -> Res<bool> {
        let (v, whole) = crate::array::fitted(x, &a.dims, &a.elem)?;
        self.o.kind(rec::ARRAY)?.int(3, n as i64)?.int(14, a.dims.len() as i64)?;
        for (l, u) in &a.dims {
            self.o.int(15, *l as i64)?.int(16, *u as i64)?;
        }
        let size = extfile::size(&a.elem).0 * v.len();
        let mut b = (size as u32).to_be_bytes().to_vec();
        for e in v.iter() {
            xdr(&mut b, &a.elem, e)?;
        }
        self.o.raw(&[7])?.raw(&(size as u32).to_le_bytes())?.raw(&[18])?.raw(&(b.len() as u32).to_le_bytes())?.raw(&b)?;
        Ok(whole)
    }

    // ------------------------------------------------------------ definições depois dos dados

    fn constraints(&mut self, cat: &Catalog) -> Res<()> {
        let mut after = vec![];
        for r in cat.relations.values() {
            for k in &r.constraints {
                let (kind, index) = match &k.kind {
                    ConType::Primary { index } => ("PRIMARY KEY", Some(index)),
                    ConType::Unique { index } => ("UNIQUE", Some(index)),
                    ConType::Foreign { index, table, ref_index, .. } => {
                        if self.late.contains(index) {
                            continue;
                        }
                        let target = cat.relations.get(table).and_then(|t| {
                            t.constraints.iter().find(|c| matches!(&c.kind, ConType::Primary { index } | ConType::Unique { index } if index == ref_index)).map(|c| c.name.clone())
                        });
                        let Some(target) = target else { return Err(gds("random").s(format!("constraint {} without target", k.name))) };
                        after.push((k.name.clone(), Some(target), None));
                        ("FOREIGN KEY", Some(index))
                    }
                    ConType::NotNull { col } => {
                        after.push((k.name.clone(), None, Some(col.clone())));
                        ("NOT NULL", None)
                    }
                    ConType::Check { .. } => continue,
                };
                self.o.kind(rec::CONSTRAINT)?.text(1, &k.name)?.text(2, kind)?.text(3, &r.name)?.text(4, "NO")?.text(5, "NO")?;
                if let Some(i) = index {
                    self.o.text(6, i)?;
                }
                self.o.end()?;
            }
        }
        for (n, target, _) in &after {
            if let Some(t) = target {
                self.o.kind(rec::REFERENCE)?.text(1, n)?.text(2, t)?.text(3, "FULL")?.text(4, "RESTRICT")?.text(5, "RESTRICT")?.end()?;
            }
        }
        for (n, _, col) in &after {
            if let Some(c) = col {
                self.o.kind(rec::CHECK)?.text(1, n)?.text(2, c)?.end()?;
            }
        }
        Ok(())
    }

    fn security(&mut self, cat: &Catalog) -> Res<()> {
        for (n, r) in cat.roles.iter().filter(|r| r.0 != "RDB$ADMIN") {
            self.say(format!("    writing SQL role: {n}"));
            self.o.kind(rec::ROLE)?.text(1, n)?.text(2, &r.owner)?.long(3, &r.comment)?.raw(&[4, 8])?.raw(&[0; 8])?.end()?;
        }
        for (n, m) in &cat.mappings {
            self.say(format!("    writing mapping for {n}"));
            self.o.kind(rec::MAPPING)?.text(1, n)?.text(2, &m.using.to_string())?;
            for (tag, v) in [(3, &m.plugin), (4, &m.db)] {
                if let Some(v) = v {
                    self.o.text(tag, v)?;
                }
            }
            self.o.text(6, &m.from_type)?.text(7, &m.from)?.int(8, m.to_role as i64)?;
            if let Some(v) = &m.to {
                self.o.text(9, v)?;
            }
            self.o.long(10, &m.comment)?.end()?;
        }
        // Para o Firebird, até o dono precisa dos seus privilégios por escrito.
        let rels = cat.relations.values().filter(|r| !r.is_view()).map(|r| (&r.name, &r.owner, "SIUDR", 0));
        let owned: Vec<_> = rels
            .chain(cat.generators.values().filter(|g| !g.system).map(|g| (&g.name, &g.owner, "G", 14)))
            .chain(cat.exceptions.values().map(|x| (&x.name, &x.owner, "G", 7)))
            .chain(cat.domains.values().map(|d| (&d.name, &d.owner, "G", 9)))
            .chain(cat.collations.values().map(|c| (&c.name, &cat.owner, "G", 17)))
            .map(|(n, o, p, k)| (n.clone(), o.clone(), p, k))
            .collect();
        for (n, o, privs, k) in owned {
            for p in privs.chars() {
                self.o.kind(rec::PRIVILEGE)?.text(1, &o)?.text(2, &o)?.text(3, &p.to_string())?.int(4, 1)?.text(5, &n)?.int(7, 8)?.int(8, k)?.end()?;
            }
        }
        for g in cat.grants.iter().filter(|g| !late_grant(g)) {
            let ddl = g.object.is_empty();
            let (k, name) = if ddl {
                let (k, n) = sys::ddl_class(g.kind);
                (k, format!("SQL${n}"))
            } else {
                (if g.kind == ObjKind::View { 0 } else { sys::kind_id(g.kind) }, g.object.clone())
            };
            let option = if g.option { 1 + (g.privilege == 'M') as i64 } else { 0 };
            self.o.kind(rec::PRIVILEGE)?.text(1, &g.grantee)?.text(2, &g.grantor)?.text(3, &g.privilege.to_string())?.int(4, option)?.text(5, &name)?;
            if let Some(f) = &g.field {
                self.o.text(6, f)?;
            }
            self.o.int(7, sys::kind_id(g.grantee_kind) as i64)?.int(8, k as i64)?.end()?;
        }
        Ok(())
    }

    // ------------------------------------------------------------ script

    fn script(&mut self, cat: &Catalog) {
        let mut s = Script::default();
        // Domínios cujas expressões não citam rotinas nem tabelas; os outros esperam por elas.
        let cites = |t: &str| {
            crate::lexer::lex(t).is_ok_and(|v| {
                v.iter().any(|t| matches!(&t.tok, crate::lexer::Tok::Id(n, _) if cat.functions.contains_key(n) || cat.packages.contains_key(n) || cat.relations.contains_key(n) || cat.procedures.contains_key(n)))
            })
        };
        let mut domains = [vec![], vec![]];
        for d in cat.domains.values() {
            if let Some(t) = &d.default {
                domains[cites(t) as usize].push(format!("ALTER DOMAIN {} SET DEFAULT {t}", q(&d.name)));
            }
            if let Some(t) = &d.check {
                domains[cites(t) as usize].push(format!("ALTER DOMAIN {} ADD CONSTRAINT CHECK ({t})", q(&d.name)));
            }
        }
        let [first, later] = domains;
        s.cmds.extend(first);

        // Colunas calculadas, cabeçalhos e visões dependem uns dos outros.
        let mut deps: BTreeMap<Node, BTreeSet<Node>> = BTreeMap::new();
        let node = |k: i32, n: &str| match k {
            0 | 1 => Some(Node::Rel(n.into())),
            5 => Some(Node::Proc(n.into())),
            15 => Some(Node::Func(n.into())),
            18 => Some(Node::Pack(n.into())),
            _ => None,
        };
        let owner_of: HashMap<String, String> = cat.relations.values().flat_map(|r| r.fields.iter().map(|f| (sys::implicit(r.id, f.id), r.name.clone()))).collect();
        for (n, k, on, ok, _) in sys::dependencies(cat) {
            let from = match k {
                1 => Node::Rel(n),
                3 => match owner_of.get(&n) {
                    Some(r) => Node::Rel(r.clone()),
                    None => continue,
                },
                _ => continue,
            };
            deps.entry(from).or_default().extend(node(ok, &on));
        }
        let like = |ps: &mut dyn Iterator<Item = &Param>| -> BTreeSet<Node> { ps.filter_map(|p| if let Like::Column(t, _) = &p.like { Some(Node::Rel(t.clone())) } else { None }).collect() };
        for r in cat.procedures.values().chain(cat.functions.values()) {
            let from = match (&r.package, r.func) {
                (Some(p), _) => Node::Pack(p.clone()),
                (None, true) => Node::Func(r.name.clone()),
                (None, false) => Node::Proc(r.name.clone()),
            };
            deps.entry(from).or_default().extend(like(&mut r.ins.iter().chain(&r.outs).chain(&r.ret)));
        }
        let all = cat.relations.keys().map(|n| Node::Rel(n.clone()));
        let all = all.chain(cat.packages.keys().map(|n| Node::Pack(n.clone())));
        let all: Vec<Node> = all.chain(deps.keys().cloned()).collect();
        let (mut done, mut order) = (HashSet::new(), vec![]);
        for n in &all {
            visit(n, &deps, &mut done, &mut order);
        }
        for n in &order {
            match n {
                Node::Rel(n) => {
                    let Some(r) = cat.relations.get(n) else { continue };
                    if r.is_view() { view(&mut s, r) } else { computed(&mut s, r) }
                }
                Node::Proc(n) => cat.procedures.get(n).into_iter().for_each(|r| stub(&mut s, r)),
                Node::Func(n) => cat.functions.get(n).into_iter().for_each(|r| stub(&mut s, r)),
                Node::Pack(n) => {
                    let Some(p) = cat.packages.get(n) else { continue };
                    s.add(format!("CREATE OR ALTER PACKAGE {}{} AS\n{}", q(n), security(p.definer), p.header));
                }
            }
        }
        s.cmds.extend(later);
        for r in cat.relations.values().filter(|r| !r.is_view()) {
            for f in &r.fields {
                if let (Some(t), None, false) = (&f.default, &f.identity, f.desc.is_array()) {
                    s.add(format!("ALTER TABLE {} ALTER {} SET DEFAULT {t}", q(&r.name), q(&f.name)));
                }
            }
        }
        for r in cat.functions.values().chain(cat.procedures.values()).filter(|r| r.package.is_none()) {
            s.add(format!("CREATE OR ALTER {} {}", if r.func { "FUNCTION" } else { "PROCEDURE" }, r.text));
        }
        for p in cat.packages.values() {
            if let Some(b) = &p.body {
                s.add(format!("RECREATE PACKAGE BODY {} AS\n{b}", q(&p.name)));
            }
        }
        for r in cat.relations.values() {
            for k in &r.constraints {
                let name = if auto_name(&k.name, "INTEG_") { String::new() } else { format!("CONSTRAINT {} ", q(&k.name)) };
                match &k.kind {
                    ConType::Check { text, .. } => s.add(format!("ALTER TABLE {} ADD {name}CHECK ({text})", q(&r.name))),
                    ConType::Foreign { index, table, ref_index, on_update, on_delete, .. } if self.late.contains(index) => {
                        let (Some(i), Some(p)) = (cat.indexes.get(index), cat.indexes.get(ref_index)) else { continue };
                        let rule = |w: &str, a: &RefAction| match a {
                            RefAction::NoAction => String::new(),
                            RefAction::Cascade => format!(" ON {w} CASCADE"),
                            RefAction::SetNull => format!(" ON {w} SET NULL"),
                            RefAction::SetDefault => format!(" ON {w} SET DEFAULT"),
                        };
                        let using = if auto_name(index, "RDB$FOREIGN") || *index == k.name && !i.desc { String::new() } else { format!(" USING {}INDEX {}", if i.desc { "DESCENDING " } else { "" }, q(index)) };
                        s.add(format!(
                            "ALTER TABLE {} ADD {name}FOREIGN KEY ({}) REFERENCES {} ({}){}{}{using}",
                            q(&r.name), list(&i.cols), q(table), list(&p.cols), rule("UPDATE", on_update), rule("DELETE", on_delete)
                        ));
                    }
                    _ => {}
                }
            }
        }
        for i in cat.indexes.values().filter(|i| !in_file(cat, i)) {
            let cols = i.expr.as_ref().map_or_else(|| format!("({})", list(&i.cols)), |e| format!("COMPUTED BY ({e})"));
            let cond = i.cond.as_ref().map_or(String::new(), |c| format!(" WHERE {c}"));
            s.add(format!("CREATE {}{}INDEX {} ON {} {cols}{cond}", if i.unique { "UNIQUE " } else { "" }, if i.desc { "DESCENDING " } else { "" }, q(&i.name), q(&i.table)));
            if !i.active {
                s.add(format!("ALTER INDEX {} INACTIVE", q(&i.name)));
            }
        }
        let comment = |s: &mut Script, what: &str, name: String, c: &Option<String>| {
            if let Some(c) = c {
                s.add(format!("COMMENT ON {what} {name} IS {}", lit(c)));
            }
        };
        for r in cat.relations.values() {
            if r.is_view() {
                comment(&mut s, "VIEW", q(&r.name), &r.comment);
            }
            for f in r.fields.iter().filter(|f| r.is_view() || f.computed.is_some()) {
                comment(&mut s, "COLUMN", format!("{}.{}", q(&r.name), q(&f.name)), &f.comment);
            }
        }
        for r in cat.functions.values().chain(cat.procedures.values()).filter(|r| !r.private) {
            let what = if r.func { "FUNCTION" } else { "PROCEDURE" };
            let n = r.package.as_ref().map_or(String::new(), |p| format!("{}.", q(p))) + &q(&r.name);
            comment(&mut s, what, n.clone(), &r.comment);
            for p in r.ins.iter().chain(&r.outs) {
                comment(&mut s, &format!("{what} PARAMETER"), format!("{n}.{}", q(&p.name)), &p.comment);
            }
        }
        cat.packages.values().for_each(|p| comment(&mut s, "PACKAGE", q(&p.name), &p.comment));
        for i in cat.indexes.values().filter(|i| !in_file(cat, i) || self.late.contains(&i.name) && !auto_name(&i.name, "RDB$FOREIGN")) {
            comment(&mut s, "INDEX", q(&i.name), &i.comment);
        }
        // Os gatilhos de banco e de DDL ficam por último, para não dispararem com o próprio script.
        let (tables, others): (Vec<_>, Vec<_>) = cat.triggers.values().partition(|t| t.table.is_some());
        for t in &tables {
            trigger(&mut s, t);
            comment(&mut s, "TRIGGER", q(&t.name), &t.comment);
        }
        for g in cat.grants.iter().filter(|g| late_grant(g)) {
            if g.grantee_kind != ObjKind::Trigger || tables.iter().any(|t| t.name == g.grantee) {
                s.cmds.extend(grant(cat, g));
            }
        }
        for t in &others {
            trigger(&mut s, t);
            comment(&mut s, "TRIGGER", q(&t.name), &t.comment);
        }
        for g in cat.grants.iter().filter(|g| late_grant(g) && g.grantee_kind == ObjKind::Trigger && others.iter().any(|t| t.name == g.grantee)) {
            s.cmds.extend(grant(cat, g));
        }
        let owners = cat.relations.values().filter(|r| r.is_view()).map(|r| &r.owner);
        let owners: BTreeSet<_> = owners.chain(cat.functions.values().chain(cat.procedures.values()).map(|r| &r.owner)).chain(cat.packages.values().map(|p| &p.owner)).collect();
        if owners.len() > 1 {
            self.warn("the views and routines in the script will belong to whoever runs it");
        }
        self.s = s;
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Node {
    Rel(String),
    Proc(String),
    Func(String),
    Pack(String),
}
/// Põe em `order` o que `n` usa e depois `n`. Um ciclo é cortado onde aparecer.
fn visit(n: &Node, deps: &BTreeMap<Node, BTreeSet<Node>>, done: &mut HashSet<Node>, order: &mut Vec<Node>) {
    if done.insert(n.clone()) {
        deps.get(n).into_iter().flatten().for_each(|d| visit(d, deps, done, order));
        order.push(n.clone());
    }
}
/// Colunas que têm lugar no registro.
fn stored(r: &Relation) -> impl Iterator<Item = &Field> {
    r.fields.iter().filter(|f| f.computed.is_none())
}
/// Índices só de colunas não têm nada a compilar.
fn in_file(cat: &Catalog, i: &Index) -> bool {
    i.expr.is_none() && i.cond.is_none() && cat.relations.get(&i.table).is_some_and(|r| i.cols.iter().all(|c| r.field(c).is_some_and(|f| f.computed.is_none())))
}
/// Privilégios sobre objetos do script, ou dados a eles.
fn late_grant(g: &Grant) -> bool {
    let k = |k: ObjKind| matches!(k, ObjKind::View | ObjKind::Procedure | ObjKind::Function | ObjKind::Package | ObjKind::Trigger);
    !g.object.is_empty() && k(g.kind) || k(g.grantee_kind)
}
fn security(d: Option<bool>) -> &'static str {
    match d {
        Some(true) => " SQL SECURITY DEFINER",
        Some(false) => " SQL SECURITY INVOKER",
        None => "",
    }
}
fn view(s: &mut Script, r: &Relation) {
    let Some(v) = &r.view else { return };
    let cols: Vec<String> = r.fields.iter().map(|f| f.name.clone()).collect();
    s.add(format!("CREATE OR ALTER VIEW {} ({}) AS\n{}{}", q(&r.name), list(&cols), v.text, if v.check { " WITH CHECK OPTION" } else { "" }));
}
fn computed(s: &mut Script, r: &Relation) {
    let mut v: Vec<(usize, &Field)> = r.fields.iter().enumerate().filter(|f| f.1.computed.is_some()).collect();
    if v.is_empty() {
        return;
    }
    // Uma pode citar outra criada antes.
    v.sort_by_key(|f| f.1.id);
    for (_, f) in &v {
        let mut t = if f.desc.is_array() { String::new() } else { f.desc.name() };
        if f.desc.is_text() || f.desc.ty == Ty::Blob(1) {
            t += &format!(" CHARACTER SET {}", charset::by_id(f.desc.cs).name);
        }
        s.add(format!("ALTER TABLE {} ADD {} {t} COMPUTED BY ({})", q(&r.name), q(&f.name), f.computed.as_deref().unwrap_or_default()));
    }
    v.sort_by_key(|f| f.0);
    for (i, f) in &v {
        s.add(format!("ALTER TABLE {} ALTER {} POSITION {}", q(&r.name), q(&f.name), i + 1));
    }
}
/// Rotina vazia com o cabeçalho certo, para que as outras possam citá-la.
fn stub(s: &mut Script, r: &Routine) {
    let head = r.text.get(..r.body_pos).unwrap_or(&r.text).trim_end();
    s.add(format!("CREATE OR ALTER {} {head}\nBEGIN END", if r.func { "FUNCTION" } else { "PROCEDURE" }));
}
fn trigger(s: &mut Script, t: &Trigger) {
    let ev = |v: &[&str]| v.join(" OR ");
    let when = match &t.events {
        TrigEvents::Dml(b, e) => {
            let e: Vec<&str> = e.iter().map(|c| match c {
                'I' => "INSERT",
                'U' => "UPDATE",
                _ => "DELETE",
            }).collect();
            format!("{} {}", if *b { "BEFORE" } else { "AFTER" }, ev(&e))
        }
        TrigEvents::Connect => "ON CONNECT".into(),
        TrigEvents::Disconnect => "ON DISCONNECT".into(),
        TrigEvents::TxStart => "ON TRANSACTION START".into(),
        TrigEvents::TxCommit => "ON TRANSACTION COMMIT".into(),
        TrigEvents::TxRollback => "ON TRANSACTION ROLLBACK".into(),
        TrigEvents::Ddl(b, e) => format!("{} {}", if *b { "BEFORE" } else { "AFTER" }, if e.is_empty() { "ANY DDL STATEMENT".into() } else { ev(&e.iter().map(|s| s.as_str()).collect::<Vec<_>>()) }),
    };
    let on = t.table.as_ref().map_or(String::new(), |n| format!(" FOR {}", q(n)));
    s.add(format!("CREATE OR ALTER TRIGGER {}{on}\n{} {when} POSITION {}{}\n{}", q(&t.name), if t.active { "ACTIVE" } else { "INACTIVE" }, t.pos, security(t.definer), t.text));
}
fn grant(cat: &Catalog, g: &Grant) -> Option<String> {
    let noun = |k: ObjKind| {
        Some(match k {
            ObjKind::Table | ObjKind::View => "TABLE",
            ObjKind::Procedure => "PROCEDURE",
            ObjKind::Function => "FUNCTION",
            ObjKind::Package => "PACKAGE",
            ObjKind::Generator => "SEQUENCE",
            ObjKind::Exception => "EXCEPTION",
            ObjKind::Trigger => "TRIGGER",
            ObjKind::Role => "ROLE",
            ObjKind::User | ObjKind::PublicOrUser => "USER",
            _ => return None,
        })
    };
    let to = match (g.grantee_kind, g.grantee.as_str()) {
        (ObjKind::User | ObjKind::PublicOrUser, "PUBLIC") => "PUBLIC".into(),
        (ObjKind::View, n) => format!("VIEW {}", q(n)),
        (k, n) => format!("{} {}", noun(k)?, q(n)),
    };
    let cols = g.field.as_ref().map_or(String::new(), |c| format!(" ({})", q(c)));
    let what = match g.privilege {
        'S' => "SELECT".into(),
        'I' => "INSERT".into(),
        'U' => format!("UPDATE{cols}"),
        'D' => "DELETE".into(),
        'R' => format!("REFERENCES{cols}"),
        'X' => "EXECUTE".into(),
        'G' => "USAGE".into(),
        _ => return None,
    };
    if !cat.relations.contains_key(&g.object) && matches!(g.kind, ObjKind::Table | ObjKind::View) {
        return None;
    }
    Some(format!("GRANT {what} ON {} {} TO {to}{}", noun(g.kind)?, q(&g.object), if g.option { " WITH GRANT OPTION" } else { "" }))
}

fn suffixed(p: &Path, s: &str) -> PathBuf {
    let mut o = p.as_os_str().to_owned();
    o.push(s);
    o.into()
}
/// Nome do script que acompanha a cópia.
pub fn script_path(p: &Path) -> PathBuf {
    suffixed(p, ".sql")
}

/// Grava em `file` uma cópia do banco de `a` e, se preciso, o script que a completa. Devolve as
/// mensagens. Os arquivos só recebem o nome final quando estão completos.
pub fn backup(a: &Att, file: &Path, meta_only: bool) -> Res<String> {
    a.admin.set(true);
    a.no_triggers.set(true);
    a.tz.set(dt::GMT);
    let tx = Arc::new(a.db.begin(a.id, TX));
    a.enter(&tx);
    let cat = a.catalog();
    let mut late = HashSet::new();
    for k in cat.relations.values().flat_map(|r| &r.constraints) {
        if let ConType::Foreign { index, on_update, on_delete, .. } = &k.kind {
            if (*on_update, *on_delete) != (RefAction::NoAction, RefAction::NoAction) {
                late.insert(index.clone());
            }
        }
    }
    let tmp = suffixed(file, ".tmp");
    let mut b = Backup {
        a, c: Ctx::new(&tx), cat, o: Out(BufWriter::with_capacity(1 << 20, File::create(&tmp)?), 0), s: Script::default(), log: String::new(), warnings: 0, meta_only, colls: HashMap::new(), late, implicit: 0, classes: 0,
    };
    let r = b.run().and_then(|()| Ok(b.o.0.flush()?)).and_then(|()| Ok(b.o.0.get_ref().sync_all()?));
    tx.rollback();
    let (sql, tmp_sql) = (script_path(file), suffixed(file, ".sql.tmp"));
    let done = r.and_then(|()| {
        if b.s.cmds.is_empty() {
            // Um script de uma cópia anterior não vale para esta.
            if sql.exists() {
                std::fs::remove_file(&sql)?;
            }
        } else {
            let name = a.db.path.file_name().map_or(String::new(), |n| n.to_string_lossy().into());
            std::fs::write(&tmp_sql, b.s.text(&name))?;
            File::open(&tmp_sql)?.sync_all()?;
            std::fs::rename(&tmp_sql, &sql)?;
        }
        std::fs::rename(&tmp, file)?;
        Ok(())
    });
    if let Err(e) = done {
        let _ = std::fs::remove_file(&tmp);
        let _ = std::fs::remove_file(&tmp_sql);
        return Err(e);
    }
    if !b.s.cmds.is_empty() {
        b.warn(format!("after restoring this backup, run the script {} to create views, routines, triggers and expressions", sql.display()));
    }
    Ok(b.log)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn terminador() {
        let mut s = Script::default();
        s.add("select 1 from t where a ^= 2");
        assert!(s.text("x").contains("SET TERM ^^ ;") && s.text("x").ends_with("SET TERM ; ^^\n"));
    }
}
