//! Restauração de cópias `.fbk` feitas pelo `gbak` do Firebird.
//!
//! O arquivo é uma sequência de registros: um byte de tipo e atributos (etiqueta, tamanho e
//! valor) até a etiqueta zero. As definições são recriadas a partir do código-fonte guardado na
//! cópia, já que o RSQL não executa BLR. O que não tem equivalente aqui vira um aviso.

use crate::ast::*;
use crate::catalog::*;
use crate::charset;
use crate::datetime as dt;
use crate::ddl::D;
use crate::decimal::Dec;
use crate::error::*;
use crate::exec::{Att, Ctx};
use crate::extfile;
use crate::store::{DdlEffect, TxMode};
use crate::value::*;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs::File;
use std::io::{BufRead, BufReader, Read};
use std::path::Path;
use std::sync::Arc;

/// Maior versão do formato conhecida, a do Firebird 5.
const FORMAT: i64 = 11;
const TX: TxMode = TxMode { read_only: false, timeout: Some(10), read_committed: true, opts: 0 };
/// Registros e bytes gravados por transação.
const BATCH: (usize, usize) = (20_000, 32 << 20);
/// Tamanho que nenhum atributo ou registro legítimo alcança.
const HUGE: usize = 1 << 30;

pub(crate) mod rec {
    pub const DATABASE: u8 = 1;
    pub const DOMAIN: u8 = 2;
    pub const RELATION: u8 = 3;
    pub const FIELD: u8 = 4;
    pub const INDEX: u8 = 5;
    pub const DATA: u8 = 6;
    pub const BLOB: u8 = 7;
    pub const RELATION_DATA: u8 = 8;
    pub const RELATION_END: u8 = 9;
    pub const END: u8 = 10;
    pub const VIEW_SOURCE: u8 = 11;
    pub const TRIGGER: u8 = 13;
    pub const PHYSICAL: u8 = 14;
    pub const FUNCTION: u8 = 15;
    pub const ARGUMENT: u8 = 16;
    pub const FUNCTION_END: u8 = 17;
    pub const FILTER: u8 = 20;
    pub const PRIVILEGE: u8 = 22;
    pub const ARRAY: u8 = 23;
    pub const DIMENSION: u8 = 24;
    pub const GENERATOR: u8 = 26;
    pub const PROCEDURE: u8 = 27;
    pub const PARAMETER: u8 = 28;
    pub const PROCEDURE_END: u8 = 29;
    pub const EXCEPTION: u8 = 30;
    pub const CONSTRAINT: u8 = 31;
    pub const REFERENCE: u8 = 32;
    pub const CHECK: u8 = 33;
    pub const CHARSET: u8 = 34;
    pub const COLLATION: u8 = 35;
    pub const ROLE: u8 = 36;
    pub const MAPPING: u8 = 37;
    pub const PACKAGE: u8 = 38;
}

fn bad(m: impl std::fmt::Display) -> Error {
    gds("random").s(format!("invalid Firebird backup: {m}"))
}

/// Linha e coluna da primeira instrução, segundo as informações de depuração do código compilado.
fn first_line(b: &[u8]) -> Option<(u32, u32)> {
    let (&[1, v @ 1..=2], mut b) = b.split_at_checked(2)? else { return None };
    let n = if v == 1 { 2 } else { 4 };
    let int = |b: &[u8]| b.iter().rev().fold(0u32, |a, x| a << 8 | u32::from(*x));
    loop {
        let (&tag, r) = b.split_first()?;
        // Bytes antes do nome que cada item traz.
        let skip = match tag {
            2 => return Some((int(r.get(..n)?), int(r.get(n..2 * n)?))).filter(|p| p.0 > 0 && p.1 > 0),
            3 | 7 => 2,
            4 => 3,
            5 | 6 => 0,
            8 => n,
            _ => return None,
        };
        let mut end = skip + 1 + usize::from(*r.get(skip)?);
        if matches!(tag, 5 | 6) {
            end = end.checked_add(4 + int(r.get(end..end + 4)?) as usize)?;
        }
        b = r.get(end..)?;
    }
}
fn start_of(b: &crate::ast::Block) -> Option<(u32, u32)> {
    b.stmts.first().map(|s| (s.line, s.col)).filter(|s| s.0 > 0)
}
/// Origem de um texto cuja instrução em `at` ficava em `to` no comando original.
fn base(at: (u32, u32), to: (u32, u32)) -> (u32, u32) {
    let col = if at.0 == 1 { (to.1 + 1).saturating_sub(at.1).max(1) } else { 1 };
    ((to.0 + 1).saturating_sub(at.0).max(1), col)
}

/// Atributos cujo valor é um blob, com tamanho de 4 bytes depois do inteiro de costume.
fn is_long(kind: u8, tag: u8) -> bool {
    let t: &[u8] = match kind {
        rec::DATABASE | rec::PHYSICAL => &[6, 10],
        rec::DOMAIN => &[7, 15, 16, 17, 18, 19, 20, 21, 30, 35, 36, 37, 39, 40],
        rec::FIELD => &[7, 15, 16, 18, 19, 20, 21, 35, 37, 39],
        rec::RELATION => &[2, 3, 9, 11, 13, 14, 15],
        rec::INDEX => &[6, 9, 10, 11, 12, 13],
        12 => &[12, 13, 19],
        rec::TRIGGER => &[2, 3, 7, 10, 11, 14],
        rec::FUNCTION => &[2, 9, 13, 14, 16],
        rec::ARGUMENT => &[13, 14, 20],
        19 => &[4, 13],
        rec::FILTER => &[7, 12],
        rec::GENERATOR => &[4],
        rec::PROCEDURE => &[4, 5, 6, 7, 8, 13],
        rec::PARAMETER => &[5, 6, 7, 8],
        rec::EXCEPTION => &[3, 4],
        rec::CHARSET => &[7],
        rec::COLLATION => &[7, 10],
        rec::ROLE => &[3],
        rec::MAPPING => &[10],
        rec::PACKAGE => &[2, 3, 7],
        _ => &[],
    };
    t.contains(&tag)
}

/// Um registro da cópia.
#[derive(Debug, Default, Clone)]
struct Rec {
    kind: u8,
    at: Vec<(u8, Vec<u8>)>,
}
impl Rec {
    fn get(&self, tag: u8) -> Option<&[u8]> {
        self.at.iter().find(|a| a.0 == tag).map(|a| &*a.1)
    }
    /// Texto, sem o zero final dos blobs. Nomes e fontes estão em UTF-8.
    fn text(&self, tag: u8) -> Option<String> {
        let b = self.get(tag)?;
        let b = b.strip_suffix(&[0]).unwrap_or(b);
        Some(String::from_utf8(b.to_vec()).unwrap_or_else(|e| e.as_bytes().iter().map(|&c| c as char).collect())).filter(|s| !s.is_empty())
    }
    fn name(&self, tag: u8) -> Res<String> {
        self.text(tag).map(|s| s.trim_end().to_string()).ok_or_else(|| bad(format!("record {} without attribute {tag}", self.kind)))
    }
    fn int(&self, tag: u8) -> Option<i64> {
        self.get(tag).map(le)
    }
    fn n(&self, tag: u8) -> i64 {
        self.int(tag).unwrap_or(0)
    }
    fn definer(&self, tag: u8) -> Option<bool> {
        self.int(tag).map(|v| v != 0)
    }
}
/// Inteiro little-endian com sinal, de qualquer tamanho.
fn le(b: &[u8]) -> i64 {
    let mut x = [if b.last().is_some_and(|c| c & 0x80 != 0) { 0xFF } else { 0 }; 8];
    let n = b.len().min(8);
    x[..n].copy_from_slice(&b[..n]);
    i64::from_le_bytes(x)
}

/// Descompacta `gbak -zip`. O gbak não encerra o fluxo e completa o arquivo com zeros, o que os
/// leitores comuns tratam como erro, perdendo o que já tinham lido. Aqui o erro só aparece se
/// ainda faltar algo.
struct Unzip {
    r: BufReader<Box<dyn Read>>,
    z: flate2::Decompress,
}
impl Read for Unzip {
    fn read(&mut self, o: &mut [u8]) -> std::io::Result<usize> {
        loop {
            let b = self.r.fill_buf()?;
            let eof = b.is_empty();
            let (i, t) = (self.z.total_in(), self.z.total_out());
            let e = self.z.decompress(b, o, flate2::FlushDecompress::None);
            let used = (self.z.total_in() - i) as usize;
            self.r.consume(used);
            let n = (self.z.total_out() - t) as usize;
            if n > 0 || o.is_empty() {
                return Ok(n);
            }
            if eof || matches!(e, Ok(flate2::Status::StreamEnd)) || used == 0 && e.is_ok() {
                return Ok(0);
            }
            e.map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))?;
        }
    }
}

struct Input {
    r: Box<dyn Read>,
}
impl Input {
    fn take(&mut self, n: usize) -> Res<Vec<u8>> {
        if n > HUGE {
            return Err(bad("absurd length"));
        }
        // Cresce conforme lê: um tamanho falso não reserva memória à toa.
        let mut b = Vec::with_capacity(n.min(1 << 16));
        let got = (&mut self.r).take(n as u64).read_to_end(&mut b).map_err(|e| bad(e))?;
        if got < n { Err(bad("unexpected end of file")) } else { Ok(b) }
    }
    fn u8(&mut self) -> Res<u8> {
        let mut b = [0];
        self.r.read_exact(&mut b).map_err(|_| bad("unexpected end of file"))?;
        Ok(b[0])
    }
    fn len(&mut self) -> Res<usize> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap_or_default()) as usize)
    }
    fn short(&mut self) -> Res<Vec<u8>> {
        let n = self.u8()? as usize;
        self.take(n)
    }
    /// Atributos de um registro comum.
    fn record(&mut self, kind: u8) -> Res<Rec> {
        let mut at = vec![];
        loop {
            let tag = self.u8()?;
            if tag == 0 {
                return Ok(Rec { kind, at });
            }
            // Mensagens longas de exceções têm tamanho de 2 bytes.
            let v = if kind == rec::EXCEPTION && tag == 5 {
                let n = le(&self.take(2)?) as u16 as usize;
                self.take(n)?
            } else {
                let v = self.short()?;
                if is_long(kind, tag) { self.take(le(&v).max(0) as usize)? } else { v }
            };
            at.push((tag, v));
        }
    }
    /// Bytes compactados: uma contagem positiva precede literais, e uma negativa, um byte repetido.
    fn packed(&mut self, n: usize) -> Res<Vec<u8>> {
        if n > HUGE {
            return Err(bad("absurd length"));
        }
        let mut o = vec![];
        while o.len() < n {
            match self.u8()? as i8 {
                0 => return Err(bad("empty run")),
                c @ 1.. => o.extend(self.take(c as usize)?),
                c => {
                    let v = self.u8()?;
                    o.resize(o.len() + -(c as isize) as usize, v);
                }
            }
        }
        if o.len() == n { Ok(o) } else { Err(bad("record overrun")) }
    }
}

/// Leitor dos valores em formato portátil (XDR).
struct Xdr<'a>(&'a [u8]);
impl Xdr<'_> {
    fn raw(&mut self, n: usize) -> Res<&[u8]> {
        if n > self.0.len() {
            return Err(bad("short record"));
        }
        let (a, b) = self.0.split_at(n);
        self.0 = b;
        Ok(a)
    }
    fn u32(&mut self) -> Res<u32> {
        Ok(u32::from_be_bytes(self.raw(4)?.try_into().unwrap_or_default()))
    }
    fn u64(&mut self) -> Res<u64> {
        Ok((self.u32()? as u64) << 32 | self.u32()? as u64)
    }
    fn opaque(&mut self, n: usize) -> Res<Vec<u8>> {
        Ok(self.raw(n.next_multiple_of(4))?[..n].to_vec())
    }
    fn value(&mut self, d: &Desc) -> Res<Value> {
        Ok(match d.ty {
            Ty::Text(_) => extfile::get(&self.opaque(d.byte_len() as usize)?, d)?,
            Ty::Varying(_) => {
                let n = self.u32()? as usize;
                if n > d.byte_len() as usize {
                    return Err(bad("string longer than declared"));
                }
                let mut b = (n as u16).to_le_bytes().to_vec();
                b.extend(self.opaque(n)?);
                extfile::get(&b, d)?
            }
            Ty::Short | Ty::Long => Value::Int(self.u32()? as i32 as i128, d.scale),
            Ty::Int64 => Value::Int(self.u64()? as i64 as i128, d.scale),
            Ty::Int128 => Value::Int((self.u64()? as i64 as i128) << 64 | self.u64()? as i128, d.scale),
            Ty::Float => Value::Double(f32::from_bits(self.u32()?) as f64),
            Ty::Double => Value::Double(f64::from_bits(self.u64()?)),
            Ty::Dec16 => Value::Dec(Dec::decode(self.raw(8)?)),
            Ty::Dec34 => Value::Dec(Dec::decode(self.raw(16)?)),
            Ty::Date => Value::Date(self.u32()? as i32),
            Ty::Time => Value::Time(self.u32()?),
            Ty::Timestamp => Value::Ts(self.u32()? as i32, self.u32()?),
            Ty::TimeTz => Value::TimeTz(self.u32()?, self.u32()? as u16),
            Ty::TimestampTz => Value::TsTz(self.u32()? as i32, self.u32()?, self.u32()? as u16),
            Ty::Bool => Value::Bool(self.opaque(1)?[0] != 0),
            Ty::Blob(_) | Ty::Array(_) => {
                self.raw(8)?;
                Value::Null
            }
            Ty::Null => Value::Null,
        })
    }
}
/// O mesmo, no formato da máquina que fez a cópia (`gbak -nt`), a partir de `at`.
fn native(b: &[u8], at: &mut usize, d: &Desc, aligned: bool) -> Res<Value> {
    let (n, align) = match d.ty {
        Ty::Blob(_) | Ty::Array(_) | Ty::TimeTz => (8, 4),
        Ty::TimestampTz => (12, 4),
        _ => extfile::size(d),
    };
    if aligned {
        *at = at.next_multiple_of(align);
    }
    let v = b.get(*at..*at + n).ok_or_else(|| bad("short record"))?;
    *at += n;
    if d.is_blob() || d.is_array() {
        return Ok(Value::Null);
    }
    // Nos arrays, um VARCHAR termina em zero em vez de começar pelo tamanho.
    if let (false, Ty::Varying(_)) = (aligned, d.ty) {
        let n = v.iter().position(|c| *c == 0).unwrap_or(v.len() - 2);
        return extfile::get(&[&(n as u16).to_le_bytes(), &v[..n]].concat(), d);
    }
    extfile::get(v, d)
}

/// Se o arquivo começa como uma cópia do `gbak`.
pub fn is_backup(p: &Path) -> bool {
    let mut b = [0u8; 3];
    // Registro inicial, atributo de versão, inteiro de 4 bytes.
    File::open(p).and_then(|mut f| f.read_exact(&mut b)).is_ok() && b == [0, 2, 4]
}

fn quote(n: &str) -> String {
    format!("\"{}\"", n.replace('"', "\"\""))
}
/// Domínio criado pelo próprio banco para uma coluna ou parâmetro sem domínio.
fn is_implicit(n: &str) -> bool {
    n.strip_prefix("RDB$").is_some_and(|r| !r.is_empty() && r.bytes().all(|c| c.is_ascii_digit()))
}
/// Tira palavras iniciais e os parênteses externos de um fonte.
fn inner(s: &str, words: &[&str]) -> String {
    let mut s = s.trim();
    for w in words {
        if s.get(..w.len()).is_some_and(|p| p.eq_ignore_ascii_case(w)) {
            s = s[w.len()..].trim_start();
        }
    }
    // Só se o primeiro parêntese fecha no fim.
    if s.starts_with('(') && s.ends_with(')') {
        let (mut depth, mut quote) = (0, None);
        for (i, c) in s.char_indices() {
            match (quote, c) {
                (Some(q), c) if c == q => quote = None,
                (Some(_), _) => {}
                (None, '\'' | '"') => quote = Some(c),
                (None, '(') => depth += 1,
                (None, ')') => {
                    depth -= 1;
                    if depth == 0 && i + 1 < s.len() {
                        return s.into();
                    }
                }
                _ => {}
            }
        }
        if depth == 0 {
            return s[1..s.len() - 1].trim().into();
        }
    }
    s.into()
}

/// Coluna como está nos registros da cópia.
struct Slot {
    /// Número da coluna no Firebird, citado pelos blobs.
    number: i64,
    /// Posição no registro do RSQL.
    id: usize,
    desc: Desc,
}

#[derive(Default)]
struct Meta {
    db: Rec,
    domains: BTreeMap<String, Rec>,
    dims: HashMap<String, Vec<(i64, i32, i32)>>,
    /// Tabelas e visões, com as colunas.
    relations: Vec<(Rec, Vec<Rec>)>,
    generators: Vec<Rec>,
    exceptions: Vec<Rec>,
    /// Rotinas, com os parâmetros.
    routines: Vec<(Rec, Vec<Rec>)>,
    packages: Vec<Rec>,
    collations: Vec<Rec>,
    charsets: Vec<Rec>,
    /// O que vem depois dos dados.
    indexes: Vec<(String, Rec)>,
    triggers: Vec<Rec>,
    grants: Vec<Rec>,
    constraints: Vec<Rec>,
    references: HashMap<String, Rec>,
    checks: Vec<Rec>,
    roles: Vec<Rec>,
    mappings: Vec<Rec>,
}

pub struct Restore<'a> {
    a: &'a Att,
    /// Mensagens no estilo do gbak.
    pub log: String,
    pub warnings: usize,
    m: Meta,
    colls: HashMap<(u8, u16), (String, charset::Coll)>,
    slots: HashMap<String, Vec<Slot>>,
    /// Só as definições, sem os dados.
    pub meta_only: bool,
    /// Deixa os índices que não são de restrições inativos.
    pub idle_indexes: bool,
}

impl<'a> Restore<'a> {
    /// `a` é uma conexão administrativa com um banco recém-criado e vazio.
    pub fn new(a: &'a Att) -> Restore<'a> {
        Restore { a, log: String::new(), warnings: 0, m: Meta::default(), colls: HashMap::new(), slots: HashMap::new(), meta_only: false, idle_indexes: false }
    }
    fn say(&mut self, m: impl std::fmt::Display) {
        self.log += &format!("gbak:{m}\n");
    }
    fn warn(&mut self, m: impl std::fmt::Display) {
        self.warnings += 1;
        self.log += &format!("gbak: WARNING:{m}\n");
    }

    pub fn run(&mut self, file: &Path) -> Res<()> {
        let mut r = Input { r: Box::new(BufReader::with_capacity(1 << 20, File::open(file)?)) };
        if r.u8()? != 0 {
            return Err(bad("not a gbak file"));
        }
        let head = r.record(0)?;
        let f = head.n(2);
        if f > FORMAT {
            return Err(bad(format!("format {f} is newer than Firebird 5")));
        }
        if head.at.iter().any(|a| a.0 > 10) {
            return Err(bad("encrypted backups are not supported"));
        }
        if head.n(8) > 1 {
            return Err(bad("not the first volume"));
        }
        if head.n(10) != 0 {
            r.r = Box::new(BufReader::with_capacity(1 << 18, Unzip { r: BufReader::with_capacity(1 << 18, r.r), z: flate2::Decompress::new(true) }));
        }
        let (packed, portable) = (head.n(4) != 0, head.n(5) != 0);
        let mut ready = false;
        loop {
            let kind = r.u8()?;
            match kind {
                rec::END => break,
                rec::RELATION => {
                    let x = r.record(kind)?;
                    self.m.relations.push((x, vec![]));
                    loop {
                        match r.u8()? {
                            rec::RELATION_END => break,
                            k => {
                                let f = r.record(k)?;
                                if k == rec::FIELD {
                                    self.m.relations.last_mut().ok_or_else(|| bad("lost column"))?.1.push(f);
                                }
                            }
                        }
                    }
                }
                rec::FUNCTION | rec::PROCEDURE => {
                    let x = r.record(kind)?;
                    let mut p = vec![];
                    loop {
                        match r.u8()? {
                            rec::FUNCTION_END | rec::PROCEDURE_END => break,
                            k => p.push(r.record(k)?),
                        }
                    }
                    self.m.routines.push((x, p));
                }
                rec::RELATION_DATA => {
                    if !ready {
                        self.define()?;
                        ready = true;
                    }
                    let x = r.record(kind)?;
                    self.data(&mut r, &x.name(1)?, packed, portable)?;
                }
                k => {
                    let x = r.record(k)?;
                    let m = &mut self.m;
                    match k {
                        rec::DATABASE => m.db = x,
                        rec::DOMAIN => {
                            m.domains.insert(x.name(1)?, x);
                        }
                        rec::DIMENSION => m.dims.entry(x.name(1)?).or_default().push((x.n(29), x.n(32) as i32, x.n(33) as i32)),
                        rec::GENERATOR => m.generators.push(x),
                        rec::EXCEPTION => m.exceptions.push(x),
                        rec::PACKAGE => m.packages.push(x),
                        rec::COLLATION => m.collations.push(x),
                        rec::CHARSET => m.charsets.push(x),
                        rec::TRIGGER => m.triggers.push(x),
                        rec::PRIVILEGE => m.grants.push(x),
                        rec::CONSTRAINT => m.constraints.push(x),
                        rec::REFERENCE => {
                            m.references.insert(x.name(1)?, x);
                        }
                        rec::CHECK => m.checks.push(x),
                        rec::ROLE => m.roles.push(x),
                        rec::MAPPING => m.mappings.push(x),
                        rec::FILTER => {
                            let n = x.name(6)?;
                            self.warn(format!("filter {n} skipped, blob filters are not supported"));
                        }
                        rec::PHYSICAL if x.n(14) == 1 => self.warn("dialect 1 database, restored as dialect 3"),
                        _ => {}
                    }
                }
            }
        }
        if !ready {
            self.define()?;
        }
        self.finish()
    }

    fn with_tx<T>(&mut self, f: impl FnOnce(&mut Self, &Ctx) -> Res<T>) -> Res<T> {
        let tx = Arc::new(self.a.db.begin(self.a.id, TX));
        self.a.enter(&tx);
        let r = f(self, &Ctx::new(&tx));
        match r {
            Ok(v) => {
                tx.commit()?;
                *self.a.cat.borrow_mut() = self.a.db.catalog();
                Ok(v)
            }
            Err(e) => {
                tx.rollback();
                Err(e)
            }
        }
    }

    // ------------------------------------------------------------ tipos

    fn coll(&self, cs: u8, id: u16) -> charset::Coll {
        self.colls.get(&(cs, id)).map_or_else(|| charset::coll_by_id(cs, id), |c| c.1)
    }
    fn coll_name(&self, cs: u8, id: u16) -> Option<String> {
        self.colls.get(&(cs, id)).map(|c| c.0.clone()).or_else(|| charset::collations().iter().find(|c| c.cs == cs && c.id == id).map(|c| c.name.into()))
    }
    /// Tipo descrito por um domínio ou, se `dims` não vier, por uma coluna.
    fn desc(&self, x: &Rec, dims: Option<&str>) -> Res<Desc> {
        let cs = x.n(42) as u8;
        let len = x.n(10).max(0) as u32;
        let chars = || x.int(41).filter(|n| *n > 0).map_or(len / charset::bpc(cs).max(1), |n| n as u32);
        let sub = x.n(9) as i16;
        let ty = match x.n(8) {
            7 => Ty::Short,
            8 => Ty::Long,
            16 => Ty::Int64,
            26 => Ty::Int128,
            10 => Ty::Float,
            11 | 27 => Ty::Double,
            24 => Ty::Dec16,
            25 => Ty::Dec34,
            23 => Ty::Bool,
            12 => Ty::Date,
            13 => Ty::Time,
            35 => Ty::Timestamp,
            28 => Ty::TimeTz,
            29 => Ty::TimestampTz,
            14 => Ty::Text(chars()),
            37 | 40 => Ty::Varying(chars()),
            261 => Ty::Blob(sub),
            t => return Err(bad(format!("data type {t} not understood"))),
        };
        let mut d = Desc::new(ty);
        if d.is_exact() {
            d.scale = x.n(11) as i8;
            d.sub = if d.scale != 0 && sub == 0 { 1 } else { sub };
            d.precision = match (x.n(44) as u8, d.sub) {
                (0, 1..) => match ty { Ty::Short => 4, Ty::Long => 9, Ty::Int64 => 18, _ => 38 },
                (p, _) => p,
            };
        }
        if d.is_text() || ty == Ty::Blob(1) {
            d.cs = cs;
            d.coll = self.coll(cs, x.n(43) as u16);
        }
        if let (Some(n), true) = (dims, x.n(29) > 0) {
            let mut v = self.m.dims.get(n).cloned().unwrap_or_default();
            v.sort();
            if v.len() as i64 != x.n(29) {
                return Err(bad(format!("array {n} without dimensions")));
            }
            d = Desc::new(Ty::Array(crate::array::ArrayTy::new(d, v.iter().map(|v| (v.1, v.2)).collect())));
        }
        Ok(d)
    }
    /// Tipo de um domínio, explícito ou não.
    fn domain(&self, n: &str) -> Res<Desc> {
        self.desc(self.m.domains.get(n).ok_or_else(|| bad(format!("domain {n} missing")))?, Some(n))
    }
    fn sql_type(&self, d: &Desc) -> String {
        let mut s = d.name();
        if d.is_text() || d.ty == Ty::Blob(1) {
            s += &format!(" CHARACTER SET {}", charset::by_id(d.cs).name);
        }
        if let (true, Some(c)) = (d.is_text() && d.coll.id != 0, self.coll_name(d.cs, d.coll.id).or_else(|| self.colls.values().find(|c| c.1.id == d.coll.id).map(|c| c.0.clone()))) {
            s += &format!(" COLLATE {}", quote(&c));
        }
        s
    }

    // ------------------------------------------------------------ definições anteriores aos dados

    fn define(&mut self) -> Res<()> {
        self.with_tx(|s, c| {
            let d = D { sql: "", a: s.a, c };
            s.basics(&d)?;
            s.relations(&d)
        })?;
        self.with_tx(|s, c| {
            let x = std::mem::take(&mut s.m.packages);
            for p in x {
                s.package(c, &p)?;
            }
            let x = std::mem::take(&mut s.m.routines);
            for (r, p) in &x {
                s.routine(c, r, p)?;
            }
            Ok(())
        })
    }

    fn basics(&mut self, d: &D) -> Res<()> {
        let db = std::mem::take(&mut self.m.db);
        let cs = db.text(11).map_or(Some(charset::NONE), |n| charset::by_name(n.trim())).ok_or_else(|| bad("unknown default character set"))?;
        if db.n(19) != 0 {
            self.warn("the default SQL SECURITY of the database is not kept for new objects");
        }
        for x in std::mem::take(&mut self.m.collations) {
            let (n, cs, id) = (x.name(1)?, x.n(3) as u8, x.n(2) as u16);
            if x.n(6) != 0 {
                continue;
            }
            let base = x.text(9);
            let from = base.as_ref().and_then(|b| charset::coll_by_name(cs, b)).unwrap_or(charset::Coll { ling: true, ..Default::default() });
            // Atributos: 1 completa com espaços, 2 ignora caixa, 4 ignora acentos.
            let (ci, ai) = (x.n(4) & 2 != 0, x.n(4) & 4 != 0);
            let coll = d.alter(|c| {
                let k = c.collations.values().map(|c| c.coll.id).max().unwrap_or(255).max(255) + 1;
                let coll = charset::Coll { id: k, ci: ci || from.ci, ai: ai || from.ai, ling: from.ling };
                c.collations.insert(n.clone(), Collation { name: n.clone(), cs, base, coll });
                Ok(coll)
            })?;
            self.colls.insert((cs, id), (n, coll));
        }
        let charsets = std::mem::take(&mut self.m.charsets);
        d.alter(|c| {
            c.charset = cs;
            c.comment = db.text(10);
            c.linger = db.n(16) as i32;
            for x in &charsets {
                if let (Some(id), Some(k)) = (x.text(1).and_then(|n| charset::by_name(&n)), x.text(4)) {
                    if k != charset::by_id(id).name {
                        c.default_colls.insert(id, k);
                    }
                }
            }
            Ok(())
        })?;
        for x in self.m.domains.values().filter(|x| x.text(1).is_some_and(|n| !is_implicit(&n))).cloned().collect::<Vec<_>>() {
            let n = x.name(1)?;
            self.say(format!("    restoring domain {n}"));
            let desc = self.domain(&n)?;
            let e = match desc.ty { Ty::Array(a) => a.elem, _ => desc };
            let std = d.cat().default_colls.get(&e.cs).cloned();
            let collate = self.coll_name(e.cs, x.n(43) as u16).filter(|c| e.is_text() && (x.n(43) != 0 || std.is_some_and(|s| s != *c)));
            let y = Domain {
                name: n.clone(), desc, not_null: x.n(38) != 0, default: x.text(39).map(|s| inner(&s, &["default"])), check: x.text(36).or(x.text(21)).map(|s| inner(&s, &["check"])),
                owner: x.text(45).unwrap_or_else(|| self.a.user.clone()), comment: x.text(35).or(x.text(16)), collate,
            };
            if x.get(20).is_some() && y.check.is_none() {
                self.warn(format!("domain {n}: the CHECK has no source and was dropped"));
            }
            d.alter(|c| Ok(c.domains.insert(n, Arc::new(y))))?;
        }
        for x in std::mem::take(&mut self.m.generators) {
            let n = x.name(1)?;
            self.say(format!("    restoring generator {n} value: {}", x.n(3)));
            let id = d.alter(|c| {
                let id = c.new_id();
                c.generators.insert(n.clone(), Arc::new(Generator {
                    id, name: n.clone(), initial: x.n(8), increment: x.int(9).filter(|i| *i != 0).unwrap_or(1), owner: x.text(6).unwrap_or_else(|| self.a.user.clone()), system: x.n(7) == 6,
                    comment: x.text(4),
                }));
                Ok(id)
            })?;
            d.c.tx.effect(DdlEffect::CreatedGen(id));
            self.a.db.gen_set(id, x.int(3).unwrap_or_else(|| x.n(2)));
        }
        for x in std::mem::take(&mut self.m.exceptions) {
            let n = x.name(1)?;
            self.say(format!("    restoring exception {n}"));
            d.alter(|c| {
                let id = c.exceptions.values().map(|e| e.id).max().unwrap_or(0) + 1;
                c.exceptions.insert(n.clone(), Arc::new(Exception {
                    id, name: n.clone(), msg: x.text(5).or(x.text(2)).unwrap_or_default(), owner: x.text(7).unwrap_or_else(|| self.a.user.clone()), comment: x.text(4).or(x.text(3)),
                }));
                Ok(())
            })?;
        }
        Ok(())
    }

    fn relations(&mut self, d: &D) -> Res<()> {
        for (x, cols) in std::mem::take(&mut self.m.relations) {
            let name = x.name(1)?;
            let src = x.text(14).or(x.text(9));
            let kind = match x.n(18) {
                _ if x.get(2).is_some() || src.is_some() => RelKind::View,
                0 => RelKind::Table,
                1 => RelKind::View,
                2 => RelKind::External,
                4 => RelKind::GttPreserve,
                5 => RelKind::GttDelete,
                t => return Err(bad(format!("relation type {t} of {name}"))),
            };
            self.say(format!("    restoring {} {name}", if kind == RelKind::View { "view" } else { "table" }));
            // Ordem de declaração; a dos dados é a dos registros da cópia.
            let mut order: Vec<usize> = (0..cols.len()).collect();
            order.sort_by_key(|i| cols[*i].n(13));
            let mut fields = vec![];
            let mut slots: Vec<Option<Slot>> = cols.iter().map(|_| None).collect();
            for (id, i) in order.into_iter().enumerate() {
                let f = &cols[i];
                let n = f.name(1)?;
                let source = f.name(2)?;
                let dom = self.m.domains.get(&source).cloned();
                let mut desc = if dom.is_some() { self.domain(&source)? } else { self.desc(f, None)? };
                // COLLATE declarado na própria coluna.
                let mut collate = None;
                if let (Some(c), true) = (f.int(43), desc.is_text() && kind != RelKind::View) {
                    desc.coll = self.coll(desc.cs, c as u16);
                    collate = self.coll_name(desc.cs, c as u16);
                }
                let implicit = is_implicit(&source);
                let computed = dom.as_ref().and_then(|d| d.text(37).or(d.text(19))).map(|s| inner(&s, &[]));
                let is_computed = kind != RelKind::View && dom.as_ref().is_some_and(|d| d.get(18).is_some());
                if is_computed && computed.is_none() {
                    return Err(bad(format!("computed column {name}.{n} has no source")));
                }
                if kind != RelKind::View && !is_computed {
                    slots[i] = Some(Slot { number: f.n(22), id, desc });
                }
                fields.push(Field {
                    name: n, id, desc, domain: Some(source).filter(|_| !implicit && dom.is_some()), not_null: kind != RelKind::View && (f.n(38) != 0 || dom.as_ref().is_some_and(|d| d.n(38) != 0)),
                    default: f.text(39).map(|s| inner_default(&s)), computed: computed.filter(|_| is_computed),
                    identity: f.text(46).map(|g| Identity { always: f.n(47) == 0, generator: g }), retyped: false, comment: f.text(35).or(f.text(16)), collate,
                });
            }
            let view = match (kind, src) {
                (RelKind::View, Some(s)) => match crate::parser::parse(&format!("create view x as {s}")) {
                    Ok((Stmt::Ddl(v), _)) => match v {
                        Ddl::View { query, check, .. } => Some(ViewDef { text: query.text, check, trig: 0, cols: fields.iter().map(|f| f.name.clone()).collect() }),
                        _ => None,
                    },
                    Ok(_) => None,
                    Err(e) => return Err(bad(format!("view {name}: {}", e.message()))),
                },
                (RelKind::View, None) => return Err(bad(format!("view {name} has no source"))),
                _ => None,
            };
            let r = Relation {
                id: 0, name: name.clone(), kind, next_field: fields.len(), fields, constraints: vec![], view, owner: x.text(12).unwrap_or_else(|| self.a.user.clone()), definer: x.definer(20),
                comment: x.text(13).or(x.text(3)), file: x.text(17).or(x.text(10)).filter(|_| kind == RelKind::External),
            };
            let id = d.alter(|c| {
                let id = c.new_id();
                c.relations.insert(name.clone(), Arc::new(Relation { id, ..r }));
                Ok(id)
            })?;
            if kind == RelKind::Table {
                self.a.db.create_table(id);
                d.c.tx.effect(DdlEffect::CreatedTable(id));
            }
            self.slots.insert(name, slots.into_iter().flatten().collect());
        }
        Ok(())
    }

    /// Parâmetro como se escreve em SQL. `t` são as etiquetas de domínio, padrão, nulo, mecanismo, coluna e tabela.
    fn param(&self, x: &Rec, name: Option<&str>, t: [u8; 6]) -> Res<String> {
        let source = x.name(t[0])?;
        let mut s = name.map(|n| format!("{} ", quote(n))).unwrap_or_default();
        let coll = x.int(if t[0] == 4 { 9 } else { 15 });
        match (x.text(t[5]), x.text(t[4])) {
            (Some(r), Some(c)) => s += &format!("TYPE OF COLUMN {}.{}", quote(&r), quote(&c)),
            _ if is_implicit(&source) || !self.m.domains.contains_key(&source) => {
                let mut d = self.domain(&source)?;
                if let Some(c) = coll {
                    d.coll = self.coll(d.cs, c as u16);
                }
                s += &self.sql_type(&d);
            }
            _ => s += &format!("{}{}", if x.n(t[3]) == 1 { "TYPE OF " } else { "" }, quote(&source)),
        }
        if x.n(t[2]) != 0 {
            s += " NOT NULL";
        }
        if let Some(d) = x.text(t[1]) {
            s += &format!(" = {}", inner_default(&d));
        }
        Ok(s)
    }

    fn routine(&mut self, c: &Ctx, x: &Rec, ps: &[Rec]) -> Res<()> {
        let func = x.kind == rec::FUNCTION;
        let name = x.name(1)?;
        let what = if func { "function" } else { "stored procedure" };
        // As etiquetas dos comentários e das demais propriedades diferem entre os dois tipos.
        let t: [u8; 6] = if func { [12, 14, 16, 17, 18, 19] } else { [4, 8, 10, 11, 12, 13] };
        let (pkg, src, owner, definer) = if func { (11, 14, 18, 22) } else { (16, 7, 10, 19) };
        let comment = if func { x.text(9).or(x.text(2)) } else { x.text(5).or(x.text(4)) };
        let pname = |p: &Rec| p.text(if func { 11 } else { 1 });
        let notes: Vec<(String, String)> = ps.iter().filter_map(|p| Some((pname(p)?, if func { p.text(20) } else { p.text(6).or(p.text(5)) }?))).collect();
        let apply = |r: &mut Routine| {
            r.comment = comment.clone();
            for (n, t) in &notes {
                r.ins.iter_mut().chain(&mut r.outs).filter(|p| p.name == *n).for_each(|p| p.comment = Some(t.clone()));
            }
            r.selectable = !func && x.int(11).map_or(!r.outs.is_empty(), |t| t == 1);
        };
        let first = first_line(x.get(if func { 16 } else { 13 }).unwrap_or_default());
        let place = |r: &mut Routine| {
            let def = first.and_then(|_| crate::parser_ddl::parse_routine(&r.text, func).ok());
            if let (Some(to), Some(at)) = (first, def.as_ref().and_then(|d| d.body.as_ref()).and_then(start_of)) {
                (r.line, r.col) = base(at, to);
            }
        };
        let d = D { sql: "", a: self.a, c };
        if let Some(p) = x.text(pkg) {
            // O corpo já veio com o pacote.
            let key = format!("{p}.{name}");
            return d.alter(|c| {
                if let Some(r) = if func { c.functions.get_mut(&key) } else { c.procedures.get_mut(&key) } {
                    let r = Arc::make_mut(r);
                    apply(r);
                    place(r);
                }
                Ok(())
            });
        }
        if x.get(if func { 10 } else { 14 }).is_some_and(|e| !e.is_empty()) || func && x.get(4).is_some_and(|m| !m.is_empty()) {
            self.warn(format!("{what} {name} skipped, external routines are not supported"));
            return Ok(());
        }
        let Some(body) = x.text(src) else {
            self.warn(format!("{what} {name} skipped, it has no source"));
            return Ok(());
        };
        self.say(format!("    restoring {what} {name}"));
        let list = |keep: &dyn Fn(&Rec) -> bool, pos: u8| -> Res<String> {
            let mut v: Vec<&Rec> = ps.iter().filter(|p| keep(p)).collect();
            v.sort_by_key(|p| p.n(pos));
            Ok(v.into_iter().map(|p| self.param(p, pname(p).as_deref(), t)).collect::<Res<Vec<_>>>()?.join(", "))
        };
        let mut sql = format!("create {} {}", if func { "function" } else { "procedure" }, quote(&name));
        let ins = if func { list(&|p| p.n(2) != x.n(6), 2)? } else { list(&|p| p.n(3) == 0, 2)? };
        if !ins.is_empty() {
            sql += &format!(" ({ins})");
        }
        let outs = if func { list(&|p| p.n(2) == x.n(6), 2)? } else { list(&|p| p.n(3) != 0, 2)? };
        if !outs.is_empty() {
            sql += &if func { format!(" returns {outs}") } else { format!(" returns ({outs})") };
        }
        if func && x.n(20) != 0 {
            sql += " deterministic";
        }
        if let Some(d) = x.definer(definer) {
            sql += if d { " sql security definer" } else { " sql security invoker" };
        }
        sql += &format!(" as{}{body}", if first.is_some() { ' ' } else { '\n' });
        let def = match crate::parser::parse(&sql) {
            Ok((Stmt::Ddl(v), _)) => match v {
                Ddl::Procedure { def, .. } | Ddl::Function { def, .. } => def,
                _ => return Err(bad(format!("{what} {name}"))),
            },
            Ok(_) => return Err(bad(format!("{what} {name}"))),
            Err(e) => {
                self.warn(format!("{what} {name} skipped: {}", e.message()));
                return Ok(());
            }
        };
        match (D { sql: &sql, a: self.a, c }).stored_routine(&def, func, x.text(owner)) {
            Ok(mut r) => {
                apply(&mut r);
                place(&mut r);
                d.put_routine(name, r)
            }
            Err(e) => {
                self.warn(format!("{what} {name} skipped: {}", e.message()));
                Ok(())
            }
        }
    }

    fn package(&mut self, c: &Ctx, x: &Rec) -> Res<()> {
        let n = x.name(1)?;
        self.say(format!("    restoring package {n}"));
        let head = x.text(2).unwrap_or_default();
        let sql = format!("create package {} as\n{head}", quote(&n));
        let fail = |e: Error| bad(format!("package {n}: {}", e.message()));
        let d = D { sql: &sql, a: self.a, c };
        let ddl = |s: &str| match crate::parser::parse(s) {
            Ok((Stmt::Ddl(v), _)) => Ok(v),
            Ok(_) => Err(bad(&n)),
            Err(e) => Err(fail(e)),
        };
        if let Ddl::Package { items, src, .. } = ddl(&sql)? {
            d.package(Mode::Create, &n, x.definer(9), &items, &src).map_err(fail)?;
        }
        if let Some(b) = x.text(3) {
            let sql = format!("create package body {} as\n{b}", quote(&n));
            if let Ddl::PackageBody { items, src, .. } = ddl(&sql)? {
                D { sql: &sql, a: self.a, c }.package_body(Mode::Create, &n, &items, &src, false).map_err(fail)?;
            }
        }
        d.alter(|c| {
            let owner = x.text(6);
            if let Some(p) = c.packages.get_mut(&n) {
                let p = Arc::make_mut(p);
                p.comment = x.text(7);
                p.owner = owner.clone().unwrap_or(p.owner.clone());
            }
            for r in c.procedures.values_mut().chain(c.functions.values_mut()).filter(|r| r.package.as_ref() == Some(&n)) {
                let r = Arc::make_mut(r);
                r.owner = owner.clone().unwrap_or(r.owner.clone());
            }
            Ok(())
        })
    }

    // ------------------------------------------------------------ dados

    fn data(&mut self, r: &mut Input, name: &str, packed: bool, portable: bool) -> Res<()> {
        let rel = self.a.db.catalog().relations.get(name).cloned().ok_or_else(|| bad(format!("data of unknown table {name}")))?;
        let slots = self.slots.remove(name).unwrap_or_default();
        let store = rel.kind == RelKind::Table && !self.meta_only;
        if store {
            self.say(format!("restoring data for table {name}"));
        }
        let table = if store { self.a.db.table(rel.id) } else { None };
        let mut tx = Arc::new(self.a.db.begin(self.a.id, TX));
        let (mut count, mut batch, mut size) = (0u64, 0, 0);
        let mut kind = r.u8()?;
        loop {
            match kind {
                rec::RELATION_END => break,
                rec::INDEX => {
                    let x = r.record(kind)?;
                    self.m.indexes.push((name.into(), x));
                    kind = r.u8()?;
                }
                rec::DATA => {
                    let (mut len, mut xlen) = (0, 0);
                    let bytes = loop {
                        let tag = r.u8()?;
                        match tag {
                            2 => break if packed { r.packed(if portable { xlen } else { len })? } else { r.take(if portable { xlen } else { len })? },
                            1 => len = le(&r.short()?).max(0) as usize,
                            17 => xlen = le(&r.short()?).max(0) as usize,
                            t => return Err(bad(format!("attribute {t} in a row of {name}"))),
                        }
                    };
                    let (mut row, nulls) = decode_row(&slots, &bytes, rel.next_field, portable).map_err(|e| gds("random").s(format!("table {name}, row {}", count + 1)).chain(&e))?;
                    size += bytes.len();
                    let mut have = HashSet::new();
                    loop {
                        kind = r.u8()?;
                        let (number, v) = match kind {
                            rec::BLOB => self.blob(r, &slots)?,
                            rec::ARRAY => array(r, &slots, portable)?,
                            _ => break,
                        };
                        let Some(s) = slots.iter().find(|s| s.number == number) else { return Err(bad(format!("blob of unknown column in {name}"))) };
                        if let Value::Blob(b) = &v {
                            size += b.len();
                        }
                        row[s.id] = v;
                        have.insert(s.id);
                    }
                    // Um blob que o gbak não trouxe estava vazio.
                    for (s, null) in slots.iter().zip(&nulls) {
                        if let (false, Ty::Blob(sub), false) = (*null, s.desc.ty, have.contains(&s.id)) {
                            row[s.id] = Value::Blob(Blob::make(sub, s.desc.cs, vec![]));
                        }
                    }
                    count += 1;
                    if let Some(t) = &table {
                        let n = self.a.write(&Ctx::new(&tx), t, || t.insert(&self.a.db, tx.id, row.clone().into()))?.unwrap_or(0);
                        tx.log(t, n);
                        batch += 1;
                        if batch >= BATCH.0 || size >= BATCH.1 {
                            tx.commit()?;
                            tx = Arc::new(self.a.db.begin(self.a.id, TX));
                            (batch, size) = (0, 0);
                            self.a.check_cancel()?;
                        }
                    }
                }
                k => {
                    r.record(k)?;
                    kind = r.u8()?;
                }
            }
        }
        tx.commit()?;
        if store {
            self.say(format!("    {count} records restored"));
        }
        Ok(())
    }

    fn blob(&self, r: &mut Input, slots: &[Slot]) -> Res<(i64, Value)> {
        let (mut number, mut segs) = (0, 0);
        loop {
            match r.u8()? {
                7 => break,
                3 => number = le(&r.short()?),
                5 => segs = le(&r.short()?),
                0 => return Err(bad("blob without data")),
                _ => {
                    r.short()?;
                }
            }
        }
        let mut b = vec![];
        for _ in 0..segs {
            let n = le(&r.take(2)?) as u16 as usize;
            b.extend(r.take(n)?);
        }
        let d = slots.iter().find(|s| s.number == number).map_or(Desc::new(Ty::Blob(0)), |s| s.desc);
        let Ty::Blob(sub) = d.ty else { return Err(bad("blob in a column of another type")) };
        Ok((number, Value::Blob(Blob::make(sub, d.cs, b))))
    }

    // ------------------------------------------------------------ definições posteriores aos dados

    fn finish(&mut self) -> Res<()> {
        self.with_tx(|s, c| {
            let d = D { sql: "", a: s.a, c };
            s.indexes(&d)?;
            s.constraints(&d)?;
            s.triggers(&d)?;
            s.roles(&d)?;
            s.counters(&d)
        })?;
        self.verify()
    }

    fn indexes(&mut self, d: &D) -> Res<()> {
        let used: HashSet<String> = self.m.constraints.iter().filter_map(|c| c.text(6)).collect();
        for (table, x) in std::mem::take(&mut self.m.indexes) {
            let n = x.name(1)?;
            let of_con = used.contains(&n);
            let (expr, cond) = (x.text(10), x.text(12).map(|s| inner(&s, &["where"])));
            if x.get(11).is_some() && expr.is_none() || x.get(13).is_some() && cond.is_none() {
                self.warn(format!("index {n} skipped, its expression has no source"));
                continue;
            }
            let mut i = Index {
                id: 0, name: n.clone(), table, cols: x.at.iter().filter(|a| a.0 == 5).map(|a| String::from_utf8_lossy(&a.1).trim_end().to_string()).collect(),
                expr: expr.map(|s| inner(&s, &[])), cond, unique: x.n(4) != 0, desc: x.n(7) == 1, active: x.n(3) == 0 && (of_con || !self.idle_indexes), comment: x.text(9).or(x.text(6)),
            };
            if !i.active {
                self.say(format!("    restoring index {n} (inactive)"));
                d.alter(|c| {
                    i.id = c.new_id();
                    c.indexes.insert(n, Arc::new(i));
                    Ok(())
                })?;
                continue;
            }
            self.say(format!("    activating and creating index {n}"));
            if let Err(e) = d.create_index(i.clone()) {
                // Sem o índice, uma chave não seria conferida; os outros podem ficar para depois.
                if of_con {
                    return Err(e);
                }
                self.warn(format!("index {n} left inactive: {}", e.message()));
                i.active = false;
                d.alter(|c| {
                    i.id = c.new_id();
                    c.indexes.insert(n, Arc::new(i));
                    Ok(())
                })?;
            }
        }
        Ok(())
    }

    fn constraints(&mut self, d: &D) -> Res<()> {
        let mut checks: HashMap<String, Vec<String>> = HashMap::new();
        for x in &self.m.checks {
            checks.entry(x.name(1)?).or_default().push(x.name(2)?);
        }
        let list = std::mem::take(&mut self.m.constraints);
        let trig = |n: &str| {
            let v = checks.get(n).into_iter().flatten().filter_map(|t| t.strip_prefix("CHECK_")?.parse::<u32>().ok());
            v.min().unwrap_or(0)
        };
        let mut foreign = vec![];
        for x in &list {
            let (n, table) = (x.name(1)?, x.name(3)?);
            let index = || x.name(6);
            let kind = match x.name(2)?.as_str() {
                "PRIMARY KEY" => ConType::Primary { index: index()? },
                "UNIQUE" => ConType::Unique { index: index()? },
                "NOT NULL" => ConType::NotNull { col: checks.get(&n).and_then(|v| v.first().cloned()).ok_or_else(|| bad(format!("constraint {n} without column")))? },
                "CHECK" => {
                    let names = checks.get(&n).cloned().unwrap_or_default();
                    let src = self.m.triggers.iter().find(|t| t.text(4).is_some_and(|t| names.contains(&t))).and_then(|t| t.text(10).or(t.text(3)));
                    let Some(src) = src else {
                        self.warn(format!("constraint {n} skipped, it has no source"));
                        continue;
                    };
                    ConType::Check { text: inner(&src, &["check"]), trig: trig(&n) }
                }
                "FOREIGN KEY" => {
                    let r = self.m.references.get(&n).ok_or_else(|| bad(format!("constraint {n} without reference")))?;
                    let target = r.name(2)?;
                    let t = list.iter().find(|c| c.text(1).as_ref() == Some(&target)).ok_or_else(|| bad(format!("constraint {target} missing")))?;
                    let rule = |tag| match r.text(tag).as_deref() {
                        Some("CASCADE") => RefAction::Cascade,
                        Some("SET NULL") => RefAction::SetNull,
                        Some("SET DEFAULT") => RefAction::SetDefault,
                        _ => RefAction::NoAction,
                    };
                    foreign.push(table.clone());
                    ConType::Foreign { trig: trig(&n), index: index()?, table: t.name(3)?, ref_index: t.name(6)?, on_update: rule(4), on_delete: rule(5) }
                }
                k => return Err(bad(format!("constraint type {k}"))),
            };
            d.update_rel(&table, |r| {
                r.constraints.push(Constraint { name: n.clone(), kind });
                Ok(())
            })?;
        }
        if self.meta_only {
            return Ok(());
        }
        foreign.sort();
        foreign.dedup();
        for t in foreign {
            let rel = d.cat().relations[&t].clone();
            if rel.kind == RelKind::Table {
                self.say(format!("    checking foreign keys of table {t}"));
                self.a.check_existing(d.c, &rel)?;
            }
        }
        Ok(())
    }

    fn triggers(&mut self, d: &D) -> Res<()> {
        for x in std::mem::take(&mut self.m.triggers) {
            let n = x.name(4)?;
            if x.n(8) != 0 {
                // Os gatilhos das restrições são implícitos aqui. Só o número dos das visões interessa.
                let (Some(t), Some(k)) = (x.text(5), n.strip_prefix("CHECK_").and_then(|k| k.parse::<u32>().ok())) else { continue };
                if x.n(8) == 5 && d.cat().relations.contains_key(&t) {
                    d.update_rel(&t, |r| {
                        if let Some(v) = &mut r.view {
                            v.trig = if v.trig == 0 { k } else { v.trig.min(k) };
                        }
                        Ok(())
                    })?;
                }
                continue;
            }
            let Some(text) = x.text(10).or(x.text(3)) else {
                self.warn(format!("trigger {n} skipped, it has no source"));
                continue;
            };
            let events = crate::sys::trigger_events(x.int(17).unwrap_or(x.n(1))).ok_or_else(|| bad(format!("type of trigger {n}")))?;
            self.say(format!("    restoring trigger {n}"));
            let table = x.text(5);
            let cat = d.cat();
            let owner = table.as_ref().and_then(|t| cat.relations.get(t)).map_or(self.a.user.clone(), |r| r.owner.clone());
            let at = crate::parser_ddl::parse_trigger_body(&text).ok().as_ref().and_then(start_of);
            let (line, col) = at.zip(first_line(x.get(14).unwrap_or_default())).map_or((1, 1), |(at, to)| base(at, to));
            let t = Trigger {
                name: n.clone(), table, events, active: x.n(9) == 0, pos: x.n(6) as i32, text, line, col, owner, definer: x.definer(19), comment: x.text(11).or(x.text(7)),
            };
            d.alter(|c| Ok(c.triggers.insert(n, Arc::new(t))))?;
        }
        Ok(())
    }

    fn roles(&mut self, d: &D) -> Res<()> {
        let user = self.a.user.clone();
        for x in std::mem::take(&mut self.m.roles) {
            let n = x.name(1)?;
            let r = Role { owner: x.text(2).unwrap_or_else(|| user.clone()), comment: x.text(3) };
            self.say(format!("    restoring SQL role: {n}"));
            d.alter(|c| Ok(c.roles.insert(n, r)))?;
        }
        for x in std::mem::take(&mut self.m.mappings) {
            let n = x.name(1)?;
            let m = crate::mapping::Mapping {
                using: x.text(2).and_then(|s| s.chars().next()).unwrap_or('*'), plugin: x.text(3), db: x.text(4), from_type: x.text(6).unwrap_or_default(), from: x.text(7).unwrap_or_default(),
                to_role: x.n(8) == 1, to: x.text(9), comment: x.text(10),
            };
            self.say(format!("    restoring mapping for {n}"));
            d.alter(|c| Ok(c.mappings.insert(n, m)))?;
        }
        let mut out = vec![];
        let cat = d.cat();
        let mut lost = 0;
        for x in std::mem::take(&mut self.m.grants) {
            let kind = |k: i64| {
                Some(match k {
                    0 => ObjKind::Table,
                    1 => ObjKind::View,
                    2 => ObjKind::Trigger,
                    5 => ObjKind::Procedure,
                    7 => ObjKind::Exception,
                    8 => ObjKind::User,
                    9 => ObjKind::Domain,
                    11 => ObjKind::CharSet,
                    13 => ObjKind::Role,
                    14 => ObjKind::Generator,
                    15 => ObjKind::Function,
                    16 => ObjKind::Filter,
                    17 => ObjKind::Collation,
                    18 => ObjKind::Package,
                    // Privilégios de DDL, sobre um tipo de objeto e não sobre um objeto.
                    21 => ObjKind::Database,
                    22 => ObjKind::Table,
                    23 => ObjKind::View,
                    24 => ObjKind::Procedure,
                    25 => ObjKind::Function,
                    26 => ObjKind::Package,
                    27 => ObjKind::Generator,
                    28 => ObjKind::Domain,
                    29 => ObjKind::Exception,
                    30 => ObjKind::Role,
                    31 => ObjKind::CharSet,
                    32 => ObjKind::Collation,
                    33 => ObjKind::Filter,
                    _ => return None,
                })
            };
            let (Some(mut k), Some(gk)) = (kind(x.n(8)), kind(x.n(7))) else {
                lost += 1;
                continue;
            };
            let ddl = x.n(8) >= 21;
            let object = if ddl { String::new() } else { x.name(5)? };
            let grantee = x.name(1)?;
            let owner = match k {
                ObjKind::Table => cat.relations.get(&object).map(|r| {
                    if r.is_view() {
                        k = ObjKind::View;
                    }
                    &r.owner
                }),
                ObjKind::Procedure => cat.procedures.get(&object).map(|r| &r.owner),
                ObjKind::Function => cat.functions.get(&object).map(|r| &r.owner),
                ObjKind::Package => cat.packages.get(&object).map(|r| &r.owner),
                ObjKind::Generator => cat.generators.get(&object).map(|r| &r.owner),
                ObjKind::Exception => cat.exceptions.get(&object).map(|r| &r.owner),
                ObjKind::Domain => cat.domains.get(&object).map(|r| &r.owner),
                ObjKind::Role => cat.roles.get(&object).map(|r| &r.owner),
                // Charsets e collations podem ser usados por todos.
                _ => None,
            };
            // O dono já pode tudo; o Firebird grava isso como privilégios dele.
            let own = gk == ObjKind::User && owner == Some(&grantee) && x.text(3).as_deref() != Some("M");
            if own || !ddl && owner.is_none() {
                continue;
            }
            out.push(Grant {
                grantee, grantee_kind: gk, privilege: x.text(3).and_then(|p| p.chars().next()).ok_or_else(|| bad("privilege without type"))?, object, kind: k, field: x.text(6),
                option: x.n(4) != 0, grantor: x.text(2).unwrap_or_else(|| user.clone()),
            });
        }
        if lost > 0 {
            self.warn(format!("{lost} privileges of unknown kind skipped"));
        }
        d.alter(|c| {
            c.grants.extend(out);
            Ok(())
        })
    }

    /// Os nomes automáticos continuam depois dos que vieram na cópia.
    fn counters(&mut self, d: &D) -> Res<()> {
        d.alter(|c| {
            let mut top: HashMap<&str, u32> = HashMap::new();
            let mut see = |k: &'static str, n: &str, prefix: &str| {
                if let Some(v) = n.strip_prefix(prefix).and_then(|n| n.parse::<u32>().ok()) {
                    let t = top.entry(k).or_default();
                    *t = v.max(*t);
                }
            };
            for r in c.relations.values() {
                for k in &r.constraints {
                    see("INTEG_", &k.name, "INTEG_");
                    if let ConType::Check { trig, .. } | ConType::Foreign { trig, .. } = &k.kind {
                        see("CHECK_", &(trig + 1).to_string(), "");
                    }
                }
                if let Some(v) = &r.view {
                    see("CHECK_", &(v.trig + 1).to_string(), "");
                }
            }
            for n in c.indexes.keys() {
                ["RDB$PRIMARY", "RDB$FOREIGN", "RDB$"].iter().for_each(|p| see("INDEX", n, p));
            }
            c.generators.keys().for_each(|n| see("IDENTITY", n, "RDB$"));
            for (k, v) in top {
                c.counters.insert(k.into(), v);
            }
            Ok(())
        })
    }

    /// Compila o que tem código, para avisar já do que não vai funcionar.
    fn verify(&mut self) -> Res<()> {
        self.with_tx(|s, _| {
            let cat = s.a.catalog();
            let mut bad = vec![];
            for (k, m, what) in [(ObjKind::Function, &cat.functions, "function"), (ObjKind::Procedure, &cat.procedures, "stored procedure")] {
                for n in m.keys() {
                    if let Err(e) = s.a.compile_stored(k, n) {
                        bad.push((what, n, e));
                    }
                }
            }
            for n in cat.triggers.keys() {
                if let Err(e) = s.a.compile_stored(ObjKind::Trigger, n) {
                    bad.push(("trigger", n, e));
                }
            }
            for (n, r) in &cat.relations {
                let e = match r.is_view() {
                    true => crate::parser::parse_query(&format!("select * from {}", quote(n))).and_then(|q| crate::compile::Compiler::new(s.a, cat.clone(), "").query(&q).map(|_| ())),
                    false => s.a.rel_c(n).map(|_| ()),
                };
                if let Err(e) = e {
                    bad.push((if r.is_view() { "view" } else { "table" }, n, e));
                }
            }
            for (w, n, e) in bad {
                s.warn(format!("{w} {n} is not valid here: {}", e.message().replace('\n', " ")));
            }
            Ok(())
        })
    }
}

/// `default 5` ou `= 5`, sem tirar parênteses que façam parte da expressão.
fn inner_default(s: &str) -> String {
    let s = s.trim();
    if let Some(r) = s.strip_prefix('=') {
        return r.trim().into();
    }
    match s.get(..7) {
        Some(p) if p.eq_ignore_ascii_case("default") => s[7..].trim().into(),
        _ => s.into(),
    }
}

/// Valores e indicadores de nulo de um registro. Os indicadores vêm depois dos valores.
fn decode_row(slots: &[Slot], b: &[u8], width: usize, portable: bool) -> Res<(Vec<Value>, Vec<bool>)> {
    let mut row = vec![Value::Null; width];
    let mut nulls = Vec::with_capacity(slots.len());
    let mut vals = Vec::with_capacity(slots.len());
    if portable {
        let mut x = Xdr(b);
        for s in slots {
            vals.push(x.value(&s.desc));
            // Depois de um erro não há como achar o próximo valor, salvo nos textos inválidos, já consumidos.
            if vals.last().is_some_and(|v| v.as_ref().is_err_and(|e| !e.is("malformed_string"))) {
                break;
            }
        }
        for _ in slots.iter().take(vals.len()) {
            nulls.push(x.u32()? != 0);
        }
    } else {
        let mut at = 0;
        for s in slots {
            vals.push(native(b, &mut at, &s.desc, true));
        }
        at = at.next_multiple_of(2);
        for i in 0..slots.len() {
            nulls.push(b.get(at + 2 * i..at + 2 * i + 2).ok_or_else(|| bad("short record"))? != [0, 0]);
        }
    }
    for ((s, v), null) in slots.iter().zip(vals).zip(&nulls) {
        if !null {
            row[s.id] = v?;
        }
    }
    Ok((row, nulls))
}

fn array(r: &mut Input, slots: &[Slot], portable: bool) -> Res<(i64, Value)> {
    let (mut number, mut len, mut low) = (0, 0, 0);
    let mut dims = vec![];
    let data = loop {
        match r.u8()? {
            3 => number = le(&r.short()?),
            15 => low = le(&r.short()?) as i32,
            16 => dims.push((low, le(&r.short()?) as i32)),
            7 => {
                len = r.len()?;
                if !portable {
                    break r.take(len)?;
                }
            }
            18 => {
                let n = r.len()?;
                break r.take(n)?;
            }
            0 => return Err(bad("array without data")),
            _ => {
                r.short()?;
            }
        }
    };
    let Some(Ty::Array(t)) = slots.iter().find(|s| s.number == number).map(|s| s.desc.ty) else { return Err(bad("array in a column of another type")) };
    let count = crate::array::count(&t.dims);
    if dims != t.dims || count > crate::array::MAX_ELEMENTS {
        return Err(bad("array dimensions do not match the column"));
    }
    let mut v = vec![];
    if portable {
        let mut x = Xdr(&data);
        if x.u32()? as usize != len {
            return Err(bad("array size"));
        }
        for _ in 0..count {
            v.push(crate::array::unpad(x.value(&t.elem)?, &t.elem));
        }
    } else {
        let mut at = 0;
        for _ in 0..count {
            v.push(crate::array::unpad(native(&data, &mut at, &t.elem, false)?, &t.elem));
        }
    }
    Ok((number, Value::Blob(crate::array::encode(&t.dims, &v)?)))
}

/// Restaura `file` no banco vazio de `a`. Devolve as mensagens e o número de avisos.
pub fn restore(a: &Att, file: &Path, meta_only: bool, idle_indexes: bool) -> Res<(String, usize)> {
    a.admin.set(true);
    a.no_triggers.set(true);
    a.tz.set(dt::GMT);
    let mut r = Restore::new(a);
    (r.meta_only, r.idle_indexes) = (meta_only, idle_indexes);
    r.run(file)?;
    Ok((r.log, r.warnings))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn fontes() {
        assert_eq!(inner("check (value <> ')' or (a))", &["check"]), "value <> ')' or (a)");
        assert_eq!(inner("(a) + (b)", &[]), "(a) + (b)");
        assert_eq!(inner("WHERE i > 5", &["where"]), "i > 5");
        assert_eq!(inner_default("default (1)"), "(1)");
        assert_eq!(inner_default("= 'x'"), "'x'");
        assert_eq!(le(&[0xFE, 0xFF]), -2);
        assert!(is_implicit("RDB$12") && !is_implicit("RDB$USER"));
    }
    #[test]
    fn compactacao() {
        let mut i = Input { r: Box::new(&[0xFDu8, 7, 2, 1, 2][..]) };
        assert_eq!(i.packed(5).unwrap(), [7, 7, 7, 1, 2]);
        // Uma contagem que passa do fim e um arquivo cortado são erros, não travamentos.
        assert!(Input { r: Box::new(&[0xFDu8, 7][..]) }.packed(2).is_err());
        assert!(Input { r: Box::new(&[5u8, 7][..]) }.packed(5).is_err());
    }
}
