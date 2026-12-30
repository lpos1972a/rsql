//! Gravação de cópias `.fbk` que o `gbak` do Firebird 5 restaura.
//!
//! O Firebird guarda procedures, gatilhos, visões e expressões também compilados, e a cópia leva
//! os dois: o texto e o código que `fbkcode` produz. O que ele não sabe compilar, e o que depende
//! disso, vai em SQL num script para rodar depois de restaurar.

use crate::ast::*;
use crate::catalog::*;
use crate::charset;
use crate::datetime as dt;
use crate::error::*;
use crate::exec::{Att, Ctx};
use crate::blrgen;
use crate::extfile;
use crate::fbkcode::{self, Code};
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
    /// Código compilado.
    fn blr(&mut self, tag: u8, b: Option<&Vec<u8>>) -> Res<&mut Self> {
        let Some(b) = b else { return Ok(self) };
        self.int(tag, b.len() as i64)?.raw(b)
    }
    fn src(&mut self, tag: u8, s: impl Into<String>) -> Res<&mut Self> {
        self.long(tag, &Some(s.into()))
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
    code: Arc<Code>,
    /// Domínios implícitos, e o de cada coluna e parâmetro.
    implicit: Vec<Implicit>,
    source: HashMap<(char, String, String), usize>,
    /// Números já usados em gatilhos CHECK_n.
    checks: BTreeSet<u32>,
    classes: usize,
}

/// Domínio que o banco cria para uma coluna ou um parâmetro.
struct Implicit {
    desc: Desc,
    owner: String,
    /// Código e texto de uma coluna calculada.
    blr: Option<Vec<u8>>,
    text: Option<String>,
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
        self.implicits(&cat);
        self.basics(&cat)?;
        self.relations(&cat)?;
        self.views(&cat)?;
        self.objects(&cat)?;
        self.routines(&cat)?;
        for r in cat.relations.values().filter(|r| matches!(r.kind, RelKind::Table | RelKind::GttDelete | RelKind::GttPreserve | RelKind::External)) {
            self.data(&cat, r)?;
        }
        let links = self.triggers(&cat)?;
        self.constraints(&cat, links)?;
        self.security(&cat)?;
        self.o.kind(rec::END)?;
        // O gbak grava em blocos.
        let rest = self.o.1.next_multiple_of(1024) - self.o.1;
        self.o.raw(&vec![0; rest])?;
        self.script(&cat);
        Ok(())
    }

    // ------------------------------------------------------------ definições no arquivo

    /// Escolhe os domínios implícitos de tudo o que vai na cópia.
    fn implicits(&mut self, cat: &Catalog) {
        let mut put = |k: (char, &str, &str), desc: Desc, owner: &str, blr: Option<Vec<u8>>, text: Option<String>| {
            self.source.insert((k.0, k.1.into(), k.2.into()), self.implicit.len());
            self.implicit.push(Implicit { desc, owner: owner.into(), blr, text });
        };
        for r in cat.relations.values().filter(|r| !r.is_view()) {
            for f in &r.fields {
                let blr = self.code.computed.get(&(r.name.clone(), f.name.clone())).cloned();
                if f.computed.is_none() && f.domain.is_none() || blr.is_some() {
                    put(('T', &r.name, &f.name), f.desc, &r.owner, blr, f.computed.as_ref().map(|c| format!("({c})")));
                }
            }
        }
        for r in cat.relations.values() {
            let Some(v) = self.code.views.get(&r.name) else { continue };
            for (f, x) in r.fields.iter().zip(&v.fields) {
                if x.base.is_none() {
                    put(('T', &r.name, &f.name), f.desc, &r.owner, x.blr.clone(), None);
                }
            }
        }
        for (key, r) in cat.functions.iter().chain(&cat.procedures).filter(|(k, r)| self.code.routines.contains_key(&(r.func, (*k).clone()))) {
            for p in r.ret.iter().chain(&r.ins).chain(&r.outs) {
                // O tipo de uma coluna do sistema não tem domínio que se possa citar.
                let known = match &p.like {
                    Like::Column(t, _) => cat.relations.contains_key(t),
                    Like::Domain(_) => true,
                    Like::None => p.domain.is_some(),
                };
                if !known {
                    put((if r.func { 'F' } else { 'P' }, key, &p.name), p.desc, &r.owner, None, None);
                }
            }
        }
    }
    fn implicit_of(&self, cat: &Catalog, k: char, a: &str, b: &str) -> Res<String> {
        let n = self.source.get(&(k, a.into(), b.into())).ok_or_else(|| gds("random").s(format!("type of {a}.{b} not found")))?;
        Ok(self.implicit_name(cat, n + 1))
    }
    /// Domínio de uma coluna de tabela ou visão.
    fn column_source(&self, cat: &Catalog, rel: &str, col: &str) -> Res<String> {
        if let Some(d) = cat.relations.get(rel).and_then(|r| r.field(col)).filter(|f| f.computed.is_none()).and_then(|f| f.domain.clone()) {
            return Ok(d);
        }
        if let (Some(r), Some(v)) = (cat.relations.get(rel), self.code.views.get(rel)) {
            if let Some((_, t, c)) = r.fields.iter().position(|f| f.name == col).and_then(|i| v.fields[i].base.as_ref()) {
                return self.column_source(cat, t, c);
            }
        }
        self.implicit_of(cat, 'T', rel, col)
    }

    fn basics(&mut self, cat: &Catalog) -> Res<()> {
        for d in cat.domains.values() {
            self.say(format!("    writing domain {}", d.name));
            self.domain(&d.name, &d.desc, d.not_null, &d.comment, &d.owner, None)?;
        }
        let list = std::mem::take(&mut self.implicit);
        for (k, i) in list.iter().enumerate() {
            let n = self.implicit_name(cat, k + 1);
            self.domain(&n, &i.desc, false, &None, &i.owner, Some(i))?;
        }
        self.implicit = list;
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
    fn domain(&mut self, name: &str, d: &Desc, not_null: bool, comment: &Option<String>, owner: &str, own: Option<&Implicit>) -> Res<()> {
        self.o.kind(rec::DOMAIN)?.text(1, name)?;
        self.desc(d, true)?;
        self.o.long(35, comment)?;
        if let Some(i) = own {
            self.o.blr(18, i.blr.as_ref())?.long(37, &i.text)?;
        } else if let Some(d) = self.cat.domains.get(name) {
            if let (Some(b), Some(t)) = (self.code.domain_default.get(name), &d.default) {
                self.o.blr(15, Some(b))?.src(39, format!("default {t}"))?;
            }
            if let (Some(b), Some(t)) = (self.code.domain_check.get(name), &d.check) {
                self.o.blr(20, Some(b))?.src(36, format!("check ({t})"))?;
            }
        }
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
            for (i, f) in self.fields(r).into_iter().enumerate() {
                let source = self.column_source(cat, &r.name, &f.name)?;
                self.o.kind(rec::FIELD)?.text(1, &f.name)?.text(2, &source)?.long(35, &f.comment)?.int(13, i as i64)?;
                self.desc(&f.desc, false)?;
                self.o.int(22, i as i64 + 1)?.int(24, 0)?.int(34, f.computed.is_none() as i64)?;
                if f.computed.is_some() {
                    self.o.int(23, 1)?.end()?;
                    continue;
                }
                if let (Some(b), Some(t)) = (self.code.default.get(&(r.name.clone(), f.name.clone())), &f.default) {
                    self.o.blr(15, Some(b))?.src(39, format!("default {t}"))?;
                }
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
        Ok(())
    }
    /// Colunas que vão na cópia, na ordem delas.
    fn fields<'r>(&self, r: &'r Relation) -> Vec<&'r Field> {
        r.fields.iter().filter(|f| f.computed.is_none() || self.code.computed.contains_key(&(r.name.clone(), f.name.clone()))).collect()
    }

    /// Visões, cada uma depois das que usa.
    fn views(&mut self, cat: &Catalog) -> Res<()> {
        fn go<'c>(n: &str, code: &'c Code, order: &mut Vec<&'c str>) {
            if let Some((n, v)) = code.views.get_key_value(n).filter(|v| !order.contains(&v.0.as_str())) {
                v.sources.iter().filter(|s| s.kind == 1).for_each(|s| go(&s.name, code, order));
                order.push(n);
            }
        }
        let code = self.code.clone();
        let mut order = vec![];
        cat.relations.keys().for_each(|n| go(n, &code, &mut order));
        for n in order {
            let (Some(r), Some(v)) = (cat.relations.get(n), code.views.get(n)) else { continue };
            let Some(def) = &r.view else { continue };
            self.say(format!("    writing view {n}"));
            self.o.kind(rec::RELATION)?.text(1, n)?.blr(2, Some(&v.blr))?.int(16, 1)?;
            self.class(8)?;
            self.o.src(14, format!("{}{}", def.text, if def.check { " with check option" } else { "" }))?.long(13, &r.comment)?.text(12, &r.owner)?.int(18, 1)?;
            if let Some(d) = r.definer {
                self.o.flag(20, d)?;
            }
            self.o.end()?;
            for (i, (f, x)) in r.fields.iter().zip(&v.fields).enumerate() {
                let source = self.column_source(cat, n, &f.name)?;
                self.o.kind(rec::FIELD)?.text(1, &f.name)?.text(2, &source)?.long(35, &f.comment)?.int(13, i as i64)?;
                self.desc(&f.desc, false)?;
                self.o.int(22, i as i64 + 1)?.int(24, 0)?;
                match &x.base {
                    Some((ctx, _, col)) => {
                        if f.desc.is_text() || f.desc.ty == Ty::Blob(1) {
                            self.o.int(43, self.coll(&f.desc))?;
                        }
                        self.o.int(34, v.updatable as i64)?.int(4, *ctx as i64)?.text(3, col)?
                    }
                    None => self.o.int(34, 0)?.int(4, 0)?.int(23, 1)?,
                };
                self.o.end()?;
            }
            for x in &v.sources {
                self.o.kind(rec::VIEW_SOURCE)?.text(8, &x.name)?.int(9, x.ctx as i64)?.text(10, &x.alias)?.int(11, x.kind)?;
                if let Some(p) = &x.package {
                    self.o.text(12, p)?;
                }
                self.o.end()?;
            }
            self.o.kind(rec::RELATION_END)?;
        }
        Ok(())
    }

    fn routines(&mut self, cat: &Catalog) -> Res<()> {
        let code = self.code.clone();
        for (key, r) in cat.functions.iter().chain(&cat.procedures) {
            let Some(c) = code.routines.get(&(r.func, key.clone())) else { continue };
            self.say(format!("    writing {} {key}", if r.func { "function" } else { "stored procedure" }));
            // O texto das rotinas de pacotes está no pacote.
            let body = r.package.is_none().then(|| r.text.get(r.body_pos..).unwrap_or_default().trim_start().to_string());
            if r.func {
                self.o.kind(rec::FUNCTION)?;
                if let Some(p) = &r.package {
                    self.o.text(11, p)?.int(12, r.private as i64)?;
                }
                self.o.text(1, &r.name)?.int(6, 0)?.int(8, 0)?.text(7, "")?.long(9, &r.comment)?.blr(13, Some(&c.blr))?.long(14, &body)?.int(15, 1)?.blr(16, Some(&c.debug))?;
                self.class(17)?;
                self.o.text(18, &r.owner)?.int(20, r.deterministic as i64)?;
                if let Some(d) = r.definer {
                    self.o.flag(22, d)?;
                }
                self.o.end()?;
                for (i, p) in r.ret.iter().chain(&r.ins).enumerate() {
                    self.o.kind(rec::ARGUMENT)?;
                    if let Some(p) = &r.package {
                        self.o.text(10, p)?;
                    }
                    self.o.text(1, &r.name)?.int(2, i as i64)?;
                    for t in 3..=7 {
                        self.o.int(t, 0)?;
                    }
                    if i > 0 {
                        self.o.text(11, &p.name)?;
                    }
                    self.param(cat, key, true, p, [12, 13, 14, 16, 17, 18, 19, 20])?;
                }
                self.o.kind(rec::FUNCTION_END)?;
                continue;
            }
            self.o.kind(rec::PROCEDURE)?;
            if let Some(p) = &r.package {
                self.o.text(16, p)?.int(17, r.private as i64)?;
            }
            self.o.text(1, &r.name)?.int(2, r.ins.len() as i64)?.int(3, r.outs.len() as i64)?.long(5, &r.comment)?.long(7, &body)?.blr(8, Some(&c.blr))?;
            self.class(9)?;
            self.o.text(10, &r.owner)?.int(11, if r.selectable { 1 } else { 2 })?.int(12, 1)?.blr(13, Some(&c.debug))?;
            if let Some(d) = r.definer {
                self.o.flag(19, d)?;
            }
            self.o.end()?;
            for (out, list) in [(0, &r.ins), (1, &r.outs)] {
                for (i, p) in list.iter().enumerate() {
                    self.o.kind(rec::PARAMETER)?.text(1, &p.name)?.int(2, i as i64)?.int(3, out)?;
                    self.param(cat, key, false, p, [4, 7, 8, 10, 11, 12, 13, 6])?;
                }
            }
            self.o.kind(rec::PROCEDURE_END)?;
        }
        for p in cat.packages.values().filter(|p| code.packages.contains(&p.name)) {
            self.say(format!("    writing package {}", p.name));
            self.o.kind(rec::PACKAGE)?.text(1, &p.name)?.src(2, &p.header)?.long(3, &p.body)?.int(4, p.body.is_some() as i64)?;
            self.class(5)?;
            self.o.text(6, &p.owner)?.long(7, &p.comment)?;
            if let Some(d) = p.definer {
                self.o.flag(9, d)?;
            }
            self.o.end()?;
        }
        Ok(())
    }
    /// O fim de um parâmetro. `t` são as etiquetas de domínio, código e texto do padrão, NOT NULL,
    /// TYPE OF, coluna, tabela e comentário.
    fn param(&mut self, cat: &Catalog, key: &str, func: bool, p: &Param, t: [u8; 8]) -> Res<()> {
        let mut column = None;
        let source = match (&p.like, &p.domain) {
            (Like::Column(r, c), _) if cat.relations.contains_key(r) => {
                column = Some((r, c));
                self.column_source(cat, r, c)?
            }
            (Like::Domain(d), _) | (Like::None, Some(d)) => d.clone(),
            _ => self.implicit_of(cat, if func { 'F' } else { 'P' }, key, &p.name)?,
        };
        self.o.text(t[0], &source)?;
        let code = self.code.clone();
        if let (Some(b), Some(d)) = (code.params.get(&(func, key.into(), p.name.clone())), &p.default) {
            self.o.blr(t[1], Some(b))?.src(t[2], format!("= {d}"))?;
        }
        let own = p.domain.as_ref().and_then(|d| cat.domains.get(d)).is_some_and(|d| d.not_null);
        if p.not_null && !own {
            self.o.int(t[3], 1)?;
        }
        self.o.int(t[4], (column.is_some() || matches!(p.like, Like::Domain(_))) as i64)?;
        if let Some((r, c)) = column {
            self.o.text(t[5], c)?.text(t[6], r)?;
        }
        self.o.long(t[7], &p.comment)?.end()
    }

    /// Gatilho CHECK_n, com o número que tem aqui se estiver livre.
    fn check_name(&mut self, n: u32) -> String {
        let n = if n > 0 && !self.checks.contains(&n) { n } else { self.checks.last().unwrap_or(&0) + 1 };
        self.checks.insert(n);
        format!("CHECK_{n}")
    }
    fn system_trigger(&mut self, name: &str, table: &str, kind: i64, blr: &Vec<u8>, text: Option<String>, system: i64) -> Res<()> {
        self.o.kind(rec::TRIGGER)?.text(4, name)?.text(5, table)?.int(6, 0)?.int(1, kind)?.blr(2, Some(blr))?.long(10, &text)?;
        self.o.int(8, system)?.int(9, 0)?.int(12, if system == 4 { 3 } else { 1 })?.int(13, 1)?.end()
    }
    /// Devolve as restrições e os gatilhos que as cumprem.
    fn triggers(&mut self, cat: &Catalog) -> Res<Vec<(String, String)>> {
        let code = self.code.clone();
        let mut links = vec![];
        self.checks = cat.triggers.keys().filter_map(|n| n.strip_prefix("CHECK_")?.parse().ok()).collect();
        for r in cat.relations.values() {
            if let (Some(v), Some((update, insert))) = (&r.view, code.views.get(&r.name).and_then(|v| v.check.as_ref())) {
                for (k, kind, blr) in [(0, 3, update), (1, 1, insert)] {
                    let n = self.check_name(if v.trig > 0 { v.trig + k } else { 0 });
                    self.system_trigger(&n, &r.name, kind, blr, None, 5)?;
                }
            }
            for k in &r.constraints {
                match &k.kind {
                    ConType::Check { text, trig } => {
                        let Some(b) = code.checks.get(&(r.name.clone(), k.name.clone())) else { continue };
                        for (i, kind) in [(0, 1), (1, 3)] {
                            let n = self.check_name(if *trig > 0 { trig + i } else { 0 });
                            self.system_trigger(&n, &r.name, kind, b, Some(format!("CHECK ({text})")), 3)?;
                            links.push((k.name.clone(), n));
                        }
                    }
                    ConType::Foreign { trig, index, table, ref_index, on_update, on_delete } => {
                        let (Some(i), Some(p)) = (cat.indexes.get(index), cat.indexes.get(ref_index)) else { continue };
                        let cols: Vec<_> = i.cols.iter().cloned().zip(p.cols.iter().cloned()).collect();
                        let mut at = *trig;
                        for (action, update) in [(on_update, true), (on_delete, false)] {
                            let Some(b) = blrgen::foreign_action(&r.name, &cols, *action, update)? else { continue };
                            let n = self.check_name(at);
                            at += (at > 0) as u32;
                            self.system_trigger(&n, table, if update { 4 } else { 6 }, &b, None, 4)?;
                            links.push((k.name.clone(), n));
                        }
                    }
                    _ => {}
                }
            }
        }
        for t in cat.triggers.values() {
            let Some(c) = code.triggers.get(&t.name) else { continue };
            self.say(format!("    writing trigger {}", t.name));
            self.o.kind(rec::TRIGGER)?.text(4, &t.name)?;
            if let Some(r) = &t.table {
                self.o.text(5, r)?;
            }
            let kind = sys::trigger_type(&t.events);
            self.o.int(6, t.pos as i64)?.int(if matches!(t.events, TrigEvents::Ddl(..)) { 17 } else { 1 }, kind)?.blr(2, Some(&c.blr))?.src(10, &t.text)?.long(11, &t.comment)?;
            self.o.int(8, 0)?.int(9, !t.active as i64)?.int(12, 1)?.int(13, 1)?.blr(14, Some(&c.debug))?;
            if let Some(d) = t.definer {
                self.o.flag(19, d)?;
            }
            self.o.end()?;
        }
        Ok(links)
    }

    /// O índice e as colunas de que depende estão na cópia.
    fn in_file(&self, cat: &Catalog, i: &Index) -> bool {
        self.code.indexes.contains_key(&i.name) && cat.relations.contains_key(&i.table)
    }

    fn objects(&mut self, cat: &Catalog) -> Res<()> {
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
        let code = self.code.clone();
        let list: Vec<_> = cat.table_indexes(&r.name).filter(|i| self.in_file(cat, i)).collect();
        for i in list {
            self.say(format!("    writing index {}", i.name));
            self.o.kind(rec::INDEX)?.text(1, &i.name)?.int(2, i.cols.len() as i64)?.int(3, !i.active as i64)?.int(4, i.unique as i64)?;
            for c in &i.cols {
                self.o.text(5, c)?;
            }
            self.o.long(9, &i.comment)?.int(7, i.desc as i64)?;
            if let Some((e, k)) = code.indexes.get(&i.name) {
                if let (Some(b), Some(t)) = (e, &i.expr) {
                    self.o.src(10, format!("({t})"))?.blr(11, Some(b))?;
                }
                if let (Some(b), Some(t)) = (k, &i.cond) {
                    self.o.src(12, format!("where {t}"))?.blr(13, Some(b))?;
                }
            }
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
        // Cada coluna com o número que tem no arquivo, onde as calculadas também contam.
        let (nums, cols): (Vec<usize>, Vec<&Field>) = self.fields(r).into_iter().enumerate().filter(|f| f.1.computed.is_none()).map(|(i, f)| (i + 1, f)).unzip();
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
                    extra.extend(full.map(|x| (i, &f.desc, x)));
                }
                for v in &vals {
                    b.extend((-(v.is_null() as i32)).to_be_bytes());
                }
                self.o.kind(rec::DATA)?.int(1, len as i64)?.int(17, b.len() as i64)?.raw(&[2])?.packed(&b)?;
                for (i, d, x) in extra {
                    let n = nums[i];
                    if let Ty::Array(a) = d.ty {
                        if !self.array(n, &a, &x)? && odd.insert(n) {
                            self.warn(format!("table {}, column {}: arrays with other bounds were fitted to the column", r.name, cols[i].name));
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

    fn constraints(&mut self, cat: &Catalog, links: Vec<(String, String)>) -> Res<()> {
        let mut after = vec![];
        for r in cat.relations.values() {
            for k in &r.constraints {
                let (kind, index) = match &k.kind {
                    ConType::Primary { index } => ("PRIMARY KEY", Some(index)),
                    ConType::Unique { index } => ("UNIQUE", Some(index)),
                    ConType::Foreign { index, table, ref_index, on_update, on_delete, .. } => {
                        let target = cat.relations.get(table).and_then(|t| {
                            t.constraints.iter().find(|c| matches!(&c.kind, ConType::Primary { index } | ConType::Unique { index } if index == ref_index)).map(|c| c.name.clone())
                        });
                        let Some(target) = target else { return Err(gds("random").s(format!("constraint {} without target", k.name))) };
                        after.push((k.name.clone(), Some((target, *on_update, *on_delete)), None));
                        ("FOREIGN KEY", Some(index))
                    }
                    ConType::NotNull { col } => {
                        after.push((k.name.clone(), None, Some(col.clone())));
                        ("NOT NULL", None)
                    }
                    ConType::Check { .. } if self.code.checks.contains_key(&(r.name.clone(), k.name.clone())) => ("CHECK", None),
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
            if let Some((t, update, delete)) = target {
                let rule = |a: &RefAction| match a {
                    RefAction::NoAction => "RESTRICT",
                    RefAction::Cascade => "CASCADE",
                    RefAction::SetNull => "SET NULL",
                    RefAction::SetDefault => "SET DEFAULT",
                };
                self.o.kind(rec::REFERENCE)?.text(1, n)?.text(2, t)?.text(3, "FULL")?.text(4, rule(update))?.text(5, rule(delete))?.end()?;
            }
        }
        for (n, _, col) in &after {
            if let Some(c) = col {
                self.o.kind(rec::CHECK)?.text(1, n)?.text(2, c)?.end()?;
            }
        }
        for (n, trigger) in links {
            self.o.kind(rec::CHECK)?.text(1, &n)?.text(2, &trigger)?.end()?;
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
        let code = self.code.clone();
        let rels = cat.relations.values().filter(|r| code.has(cat, ObjKind::View, &r.name)).map(|r| (&r.name, &r.owner, "SIUDR", 0));
        let owned: Vec<_> = rels
            .chain(cat.generators.values().filter(|g| !g.system).map(|g| (&g.name, &g.owner, "G", 14)))
            .chain(cat.exceptions.values().map(|x| (&x.name, &x.owner, "G", 7)))
            .chain(cat.domains.values().map(|d| (&d.name, &d.owner, "G", 9)))
            .chain(cat.collations.values().map(|c| (&c.name, &cat.owner, "G", 17)))
            .chain(cat.procedures.iter().filter(|r| r.1.package.is_none() && code.has(cat, ObjKind::Procedure, r.0)).map(|r| (r.0, &r.1.owner, "X", 5)))
            .chain(cat.functions.iter().filter(|r| r.1.package.is_none() && code.has(cat, ObjKind::Function, r.0)).map(|r| (r.0, &r.1.owner, "X", 15)))
            .chain(cat.packages.values().filter(|p| code.packages.contains(&p.name)).map(|p| (&p.name, &p.owner, "X", 18)))
            .map(|(n, o, p, k)| (n.clone(), o.clone(), p, k))
            .collect();
        for (n, o, privs, k) in owned {
            for p in privs.chars() {
                self.o.kind(rec::PRIVILEGE)?.text(1, &o)?.text(2, &o)?.text(3, &p.to_string())?.int(4, 1)?.text(5, &n)?.int(7, 8)?.int(8, k)?.end()?;
            }
        }
        for g in cat.grants.iter().filter(|g| !late_grant(cat, &code, g)) {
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
        let code = self.code.clone();
        // Domínios cujas expressões não citam rotinas nem tabelas; os outros esperam por elas.
        let cites = |t: &str| {
            crate::lexer::lex(t).is_ok_and(|v| {
                v.iter().any(|t| matches!(&t.tok, crate::lexer::Tok::Id(n, _) if cat.functions.contains_key(n) || cat.packages.contains_key(n) || cat.relations.contains_key(n) || cat.procedures.contains_key(n)))
            })
        };
        let mut domains = [vec![], vec![]];
        for d in cat.domains.values() {
            if let Some(t) = d.default.as_ref().filter(|_| !code.domain_default.contains_key(&d.name)) {
                domains[cites(t) as usize].push(format!("ALTER DOMAIN {} SET DEFAULT {t}", q(&d.name)));
            }
            if let Some(t) = d.check.as_ref().filter(|_| !code.domain_check.contains_key(&d.name)) {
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
                    match code.has(cat, ObjKind::View, n) {
                        false => view(&mut s, r),
                        true => computed(&mut s, r, &code),
                    }
                }
                Node::Proc(n) => cat.procedures.get(n).filter(|_| !code.has(cat, ObjKind::Procedure, n)).into_iter().for_each(|r| stub(&mut s, r)),
                Node::Func(n) => cat.functions.get(n).filter(|_| !code.has(cat, ObjKind::Function, n)).into_iter().for_each(|r| stub(&mut s, r)),
                Node::Pack(n) => {
                    let Some(p) = cat.packages.get(n).filter(|_| !code.packages.contains(n)) else { continue };
                    s.add(format!("CREATE OR ALTER PACKAGE {}{} AS\n{}", q(n), security(p.definer), p.header));
                }
            }
        }
        s.cmds.extend(later);
        for r in cat.relations.values().filter(|r| !r.is_view()) {
            for f in &r.fields {
                if let (Some(t), None, false, false) = (&f.default, &f.identity, f.desc.is_array(), code.default.contains_key(&(r.name.clone(), f.name.clone()))) {
                    s.add(format!("ALTER TABLE {} ALTER {} SET DEFAULT {t}", q(&r.name), q(&f.name)));
                }
            }
        }
        for (_, r) in cat.functions.iter().chain(&cat.procedures).filter(|(k, r)| r.package.is_none() && !code.routines.contains_key(&(r.func, (*k).clone()))) {
            s.add(format!("CREATE OR ALTER {} {}", if r.func { "FUNCTION" } else { "PROCEDURE" }, r.text));
        }
        for p in cat.packages.values().filter(|p| !code.packages.contains(&p.name)) {
            if let Some(b) = &p.body {
                s.add(format!("RECREATE PACKAGE BODY {} AS\n{b}", q(&p.name)));
            }
        }
        for r in cat.relations.values() {
            for k in &r.constraints {
                let name = if auto_name(&k.name, "INTEG_") { String::new() } else { format!("CONSTRAINT {} ", q(&k.name)) };
                if let ConType::Check { text, .. } = &k.kind {
                    if !code.checks.contains_key(&(r.name.clone(), k.name.clone())) {
                        s.add(format!("ALTER TABLE {} ADD {name}CHECK ({text})", q(&r.name)));
                    }
                }
            }
        }
        for i in cat.indexes.values().filter(|i| !self.in_file(cat, i)) {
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
            let out = !code.has(cat, ObjKind::View, &r.name);
            if out {
                comment(&mut s, "VIEW", q(&r.name), &r.comment);
            }
            for f in r.fields.iter().filter(|f| out || f.computed.is_some() && !code.computed.contains_key(&(r.name.clone(), f.name.clone()))) {
                comment(&mut s, "COLUMN", format!("{}.{}", q(&r.name), q(&f.name)), &f.comment);
            }
        }
        for (_, r) in cat.functions.iter().chain(&cat.procedures).filter(|(k, r)| !r.private && !code.routines.contains_key(&(r.func, (*k).clone()))) {
            let what = if r.func { "FUNCTION" } else { "PROCEDURE" };
            let n = r.package.as_ref().map_or(String::new(), |p| format!("{}.", q(p))) + &q(&r.name);
            comment(&mut s, what, n.clone(), &r.comment);
            for p in r.ins.iter().chain(&r.outs) {
                comment(&mut s, &format!("{what} PARAMETER"), format!("{n}.{}", q(&p.name)), &p.comment);
            }
        }
        cat.packages.values().filter(|p| !code.packages.contains(&p.name)).for_each(|p| comment(&mut s, "PACKAGE", q(&p.name), &p.comment));
        for i in cat.indexes.values().filter(|i| !self.in_file(cat, i)) {
            comment(&mut s, "INDEX", q(&i.name), &i.comment);
        }
        // Os gatilhos de banco e de DDL ficam por último, para não dispararem com o próprio script.
        let (tables, others): (Vec<_>, Vec<_>) = cat.triggers.values().filter(|t| !code.triggers.contains_key(&t.name)).partition(|t| t.table.is_some());
        for t in &tables {
            trigger(&mut s, t);
            comment(&mut s, "TRIGGER", q(&t.name), &t.comment);
        }
        for g in cat.grants.iter().filter(|g| late_grant(cat, &code, g)) {
            if g.grantee_kind != ObjKind::Trigger || tables.iter().any(|t| t.name == g.grantee) {
                s.cmds.extend(grant(cat, g));
            }
        }
        for t in &others {
            trigger(&mut s, t);
            comment(&mut s, "TRIGGER", q(&t.name), &t.comment);
        }
        for g in cat.grants.iter().filter(|g| late_grant(cat, &code, g) && g.grantee_kind == ObjKind::Trigger && others.iter().any(|t| t.name == g.grantee)) {
            s.cmds.extend(grant(cat, g));
        }
        let owners = cat.relations.values().filter(|r| !code.has(cat, ObjKind::View, &r.name)).map(|r| &r.owner);
        let owners = owners.chain(cat.functions.iter().chain(&cat.procedures).filter(|(k, r)| !code.routines.contains_key(&(r.func, (*k).clone()))).map(|r| &r.1.owner));
        let owners: BTreeSet<_> = owners.chain(cat.packages.values().filter(|p| !code.packages.contains(&p.name)).map(|p| &p.owner)).collect();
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
/// Privilégios sobre objetos do script, ou dados a eles.
fn late_grant(cat: &Catalog, code: &Code, g: &Grant) -> bool {
    !g.object.is_empty() && !code.has(cat, g.kind, &g.object) || !code.has(cat, g.grantee_kind, &g.grantee)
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
fn computed(s: &mut Script, r: &Relation, code: &Code) {
    let mut v: Vec<(usize, &Field)> = r.fields.iter().enumerate().filter(|f| f.1.computed.is_some() && !code.computed.contains_key(&(r.name.clone(), f.1.name.clone()))).collect();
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

/// Grava em `file` uma cópia do banco de `a` e, se preciso, o script que a completa. Com `script`,
/// tudo o que precisa de compilação vai nele. Devolve as
/// mensagens. Os arquivos só recebem o nome final quando estão completos.
pub fn backup(a: &Att, file: &Path, meta_only: bool, script: bool) -> Res<String> {
    a.admin.set(true);
    a.no_triggers.set(true);
    a.tz.set(dt::GMT);
    let tx = Arc::new(a.db.begin(a.id, TX));
    a.enter(&tx);
    let cat = a.catalog();
    let mut colls = HashMap::new();
    let mut used: HashMap<u8, i64> = HashMap::new();
    for c in cat.collations.values() {
        let n = used.entry(c.cs).or_insert(126);
        colls.insert(c.coll.id, *n);
        *n -= 1;
    }
    let code = Arc::new(fbkcode::compile(a, &cat, &colls, script));
    let tmp = suffixed(file, ".tmp");
    let mut b = Backup {
        a, c: Ctx::new(&tx), cat, o: Out(BufWriter::with_capacity(1 << 20, File::create(&tmp)?), 0), s: Script::default(), log: String::new(), warnings: 0, meta_only, colls, code, implicit: vec![], source: HashMap::new(), checks: BTreeSet::new(),
        classes: 0,
    };
    for (what, why) in &b.code.clone().left {
        b.warn(format!("{what} goes to the script: {}", why.replace('\n', ", ")));
    }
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
        b.warn(format!("after restoring this backup, run the script {} to create what was left out of it", sql.display()));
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
