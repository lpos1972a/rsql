//! Tabelas externas: `CREATE TABLE ... EXTERNAL FILE`.
//!
//! O arquivo é uma sequência de registros de tamanho fixo, na mesma disposição que o Firebird usa
//! em máquinas little-endian. Não há transações: o que se insere aparece para todos na hora, e só
//! é possível ler e acrescentar.

use crate::catalog::*;
use crate::charset;
use crate::decimal::Dec;
use crate::error::*;
use crate::exec::Att;
use crate::store::lock;
use crate::value::*;
use std::fs::{File, OpenOptions};
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

/// Uma escrita por vez, para que um registro cortado por falta de espaço possa ser retirado.
static WRITING: Mutex<()> = Mutex::new(());
const CHUNK: usize = 256 << 10;

/// Posição de cada coluna no registro.
pub struct Layout {
    /// Identificador, tipo e posição no arquivo.
    cols: Vec<(usize, Desc, usize)>,
    /// Tamanho do registro no arquivo.
    len: usize,
    /// Bytes de indicadores de nulo no começo, presentes só quando a primeira coluna criada já não existe.
    flags: usize,
    width: usize,
}
/// Tamanho em memória e alinhamento.
pub(crate) fn size(d: &Desc) -> (usize, usize) {
    match d.ty {
        Ty::Text(_) => (d.byte_len() as usize, 1),
        Ty::Varying(_) => (d.byte_len() as usize + 2, 2),
        Ty::Short => (2, 2),
        Ty::Long | Ty::Float | Ty::Date | Ty::Time => (4, 4),
        Ty::Timestamp => (8, 4),
        Ty::Int64 | Ty::Double | Ty::Dec16 | Ty::TimeTz => (8, 8),
        Ty::TimestampTz => (12, 8),
        Ty::Int128 | Ty::Dec34 => (16, 8),
        Ty::Bool => (1, 1),
        Ty::Null | Ty::Blob(_) | Ty::Array(_) => (0, 1),
    }
}
impl Layout {
    pub fn new(rel: &Relation) -> Layout {
        let mut f: Vec<&Field> = rel.fields.iter().filter(|f| f.computed.is_none()).collect();
        f.sort_by_key(|f| f.id);
        // O registro em memória começa com um bit de nulo por coluna, em palavras de 32 bits.
        let flags = rel.next_field.div_ceil(32) * 4;
        let mut at = flags;
        let mut cols = vec![];
        for f in f {
            let (n, align) = size(&f.desc);
            at = at.next_multiple_of(align);
            cols.push((f.id, f.desc, at));
            at += n;
        }
        // O arquivo guarda o registro a partir da coluna de identificador zero.
        let start = cols.first().filter(|c| c.0 == 0).map_or(0, |c| c.2);
        cols.iter_mut().for_each(|c| c.2 -= start);
        Layout { cols, len: at - start, flags: if start == 0 { flags } else { 0 }, width: rel.next_field }
    }
    fn encode(&self, row: &[Value]) -> Res<Vec<u8>> {
        let mut b = vec![0; self.len];
        if self.flags > 0 {
            b[..self.width.div_ceil(8)].fill(0xFF);
        }
        for (id, d, at) in &self.cols {
            let v = row.get(*id).unwrap_or(&Value::Null);
            if self.flags > 0 && !v.is_null() {
                b[id / 8] &= !(1 << (id % 8));
            }
            put(&mut b[*at..*at + size(d).0], d, v)?;
        }
        Ok(b)
    }
    fn decode(&self, b: &[u8]) -> Res<Vec<Value>> {
        let mut row = vec![Value::Null; self.width];
        for (id, d, at) in &self.cols {
            row[*id] = get(&b[*at..*at + size(d).0], d)?;
        }
        Ok(row)
    }
}

/// Grava um valor. Um nulo vira espaços nos textos fixos e zeros no resto.
pub(crate) fn put(o: &mut [u8], d: &Desc, v: &Value) -> Res<()> {
    let text = |v: &Value, max: usize| -> Res<Vec<u8>> {
        let mut b = match v {
            Value::Bytes(b) => b.to_vec(),
            Value::Str(s) => charset::encode(d.cs, s).ok_or_else(|| gds("arith_except").gds("transliteration_failed"))?,
            _ => return Err(gds("convert_error").s("BLOB")),
        };
        if b.len() > max && !b[max..].iter().all(|c| *c == b' ') {
            return Err(truncation(max, b.len()));
        }
        b.truncate(max);
        Ok(b)
    };
    let mut set = |b: &[u8]| o[..b.len()].copy_from_slice(b);
    let zone = |z: u16| (z as i16 as i32).to_le_bytes();
    match (d.ty, v) {
        (Ty::Text(_), Value::Null) => o.fill(b' '),
        (Ty::Text(_), v) => {
            let b = text(v, o.len())?;
            o.fill(if d.cs == charset::OCTETS { 0 } else { b' ' });
            o[..b.len()].copy_from_slice(&b);
        }
        (_, Value::Null) => {}
        (Ty::Varying(_), v) => {
            let b = text(v, o.len() - 2)?;
            o[..2].copy_from_slice(&(b.len() as u16).to_le_bytes());
            o[2..2 + b.len()].copy_from_slice(&b);
        }
        (Ty::Short, Value::Int(v, _)) => set(&(*v as i16).to_le_bytes()),
        (Ty::Long, Value::Int(v, _)) => set(&(*v as i32).to_le_bytes()),
        (Ty::Int64, Value::Int(v, _)) => set(&(*v as i64).to_le_bytes()),
        (Ty::Int128, Value::Int(v, _)) => set(&v.to_le_bytes()),
        (Ty::Float, Value::Double(v)) => set(&(*v as f32).to_le_bytes()),
        (Ty::Double, Value::Double(v)) => set(&v.to_le_bytes()),
        (Ty::Dec16 | Ty::Dec34, Value::Dec(v)) => {
            let mut b = v.encode(if d.ty == Ty::Dec16 { 8 } else { 16 });
            b.reverse();
            set(&b);
        }
        (Ty::Date, Value::Date(v)) => set(&v.to_le_bytes()),
        (Ty::Time, Value::Time(v)) => set(&v.to_le_bytes()),
        (Ty::Timestamp, Value::Ts(a, b)) => set(&[a.to_le_bytes(), b.to_le_bytes()].concat()),
        (Ty::TimeTz, Value::TimeTz(t, z)) => set(&[t.to_le_bytes(), zone(*z)].concat()),
        (Ty::TimestampTz, Value::TsTz(a, t, z)) => set(&[a.to_le_bytes(), t.to_le_bytes(), zone(*z)].concat()),
        (Ty::Bool, Value::Bool(v)) => set(&[*v as u8]),
        _ => return Err(gds("wish_list")),
    }
    Ok(())
}
/// Representação binária de um valor que não é texto nem blob.
pub fn native(d: &Desc, v: &Value) -> Vec<u8> {
    let mut b = vec![0; d.byte_len() as usize];
    if put(&mut b, d, v).is_err() {
        return v.bytes(&Sess::default());
    }
    // O fuso ocupa 16 bits; o arquivo externo estende o sinal, aqui o resto é zero.
    if matches!(d.ty, Ty::TimeTz | Ty::TimestampTz) {
        let n = b.len();
        b[n - 2..].fill(0);
    }
    b
}
/// Lê um valor. O arquivo não guarda nulos.
pub(crate) fn get(b: &[u8], d: &Desc) -> Res<Value> {
    fn a<const N: usize>(b: &[u8], at: usize) -> [u8; N] {
        std::array::from_fn(|i| b[at + i])
    }
    let text = |b: &[u8], n: u32| -> Res<Value> {
        if d.cs == charset::OCTETS {
            return Ok(Value::Bytes(b.into()));
        }
        let mut s = charset::decode(d.cs, b).ok_or_else(|| gds("malformed_string"))?;
        if let Some((i, _)) = s.char_indices().nth(n as usize) {
            s.truncate(i);
        }
        Ok(Value::Str(s.into()))
    };
    Ok(match d.ty {
        Ty::Text(n) => text(b, n)?,
        Ty::Varying(n) => {
            let len = (u16::from_le_bytes(a(b, 0)) as usize).min(b.len() - 2);
            text(&b[2..2 + len], n)?
        }
        Ty::Short => Value::Int(i16::from_le_bytes(a(b, 0)) as i128, d.scale),
        Ty::Long => Value::Int(i32::from_le_bytes(a(b, 0)) as i128, d.scale),
        Ty::Int64 => Value::Int(i64::from_le_bytes(a(b, 0)) as i128, d.scale),
        Ty::Int128 => Value::Int(i128::from_le_bytes(a(b, 0)), d.scale),
        Ty::Float => Value::Double(f32::from_le_bytes(a(b, 0)) as f64),
        Ty::Double => Value::Double(f64::from_le_bytes(a(b, 0))),
        Ty::Dec16 | Ty::Dec34 => Value::Dec(Dec::decode(&b.iter().rev().copied().collect::<Vec<_>>())),
        Ty::Date => Value::Date(i32::from_le_bytes(a(b, 0))),
        Ty::Time => Value::Time(u32::from_le_bytes(a(b, 0))),
        Ty::Timestamp => Value::Ts(i32::from_le_bytes(a(b, 0)), u32::from_le_bytes(a(b, 4))),
        Ty::TimeTz => Value::TimeTz(u32::from_le_bytes(a(b, 0)), u16::from_le_bytes(a(b, 4))),
        Ty::TimestampTz => Value::TsTz(i32::from_le_bytes(a(b, 0)), u32::from_le_bytes(a(b, 4)), u16::from_le_bytes(a(b, 8))),
        Ty::Bool => Value::Bool(b[0] != 0),
        Ty::Null | Ty::Blob(_) | Ty::Array(_) => Value::Null,
    })
}

// ---------------------------------------------------------------- arquivos

fn io_err(op: &str, name: &str, code: &'static str, e: &io::Error) -> Error {
    let e = match e.kind() {
        io::ErrorKind::NotFound => "No such file or directory".to_string(),
        _ => e.to_string(),
    };
    gds("io_error").s(op).s(name).gds(code).gds("random").s(e)
}
/// Caminho real de um arquivo, se ele estiver em um dos diretórios permitidos.
fn locate(name: &str, dirs: &[PathBuf]) -> Res<PathBuf> {
    let deny = || gds("conf_access_denied").s("external file").s(name);
    let asked = Path::new(name);
    if name.contains('\0') || asked.file_name().is_none() {
        return Err(deny());
    }
    // Um nome relativo é procurado em todos os diretórios e, se for novo, fica no primeiro.
    let first = dirs.first().ok_or_else(deny)?;
    let p = if asked.is_absolute() { asked.to_path_buf() } else { dirs.iter().map(|d| d.join(name)).find(|p| p.exists()).unwrap_or_else(|| first.join(name)) };
    let inside = |p: &Path| dirs.iter().any(|d| p.starts_with(d));
    // Resolver o caminho impede sair do diretório por `..` ou por um atalho.
    let dir = p.parent().ok_or_else(deny)?;
    let dir = match dir.canonicalize() {
        Ok(d) => d,
        Err(e) if inside(dir) && !name.contains("..") => return Err(io_err("open", name, "io_open_err", &e)),
        Err(_) => return Err(deny()),
    };
    let full = dir.join(p.file_name().ok_or_else(deny)?);
    let full = match full.canonicalize() {
        Ok(f) => f,
        // Um atalho quebrado criaria o arquivo no lugar para onde aponta.
        Err(_) if full.is_symlink() => return Err(deny()),
        Err(_) => full,
    };
    if inside(&full) { Ok(full) } else { Err(deny()) }
}

/// Arquivo aberto para acrescentar, aproveitado enquanto durar a instrução.
pub struct Writer {
    rel: Arc<Relation>,
    layout: Layout,
    file: File,
}

fn name(rel: &Relation) -> &str {
    rel.file.as_deref().unwrap_or("")
}
impl Att {
    fn ext_path(&self, rel: &Relation) -> Res<PathBuf> {
        let srv = self.server.borrow().upgrade();
        locate(name(rel), srv.as_ref().map_or(&[], |s| &s.cfg.external))
    }
    /// Quantos registros a tabela externa parece ter.
    pub fn ext_len(&self, rel: &Relation) -> usize {
        let n = self.ext_path(rel).ok().and_then(|p| p.metadata().ok()).map_or(0, |m| m.len());
        (n / Layout::new(rel).len.max(1) as u64) as usize
    }
    /// Acrescenta um registro e devolve o seu número.
    pub fn ext_insert(&self, rel: &Arc<Relation>, row: &[Value]) -> Res<u64> {
        let fail = |e: io::Error| io_err("insert", name(rel), "io_write_err", &e).gds("ext_readonly_err");
        let mut w = self.ext_file.borrow_mut();
        if !w.as_ref().is_some_and(|w| Arc::ptr_eq(&w.rel, rel)) {
            let p = self.ext_path(rel)?;
            // Abrir um dispositivo ou um pipe poderia bloquear o servidor.
            if p.metadata().is_ok_and(|m| !m.is_file()) {
                return Err(fail(io::Error::other("Not a regular file")));
            }
            let file = OpenOptions::new().append(true).create(true).open(p).map_err(fail)?;
            *w = Some(Writer { rel: rel.clone(), layout: Layout::new(rel), file });
        }
        let Some(Writer { layout, file, .. }) = &mut *w else { return Err(gds("wish_list")) };
        let b = layout.encode(row)?;
        let _one = lock(&WRITING);
        let at = file.metadata().map_err(fail)?.len();
        if let Err(e) = file.write_all(&b) {
            let _ = file.set_len(at);
            return Err(fail(e));
        }
        Ok(at / b.len().max(1) as u64 + 1)
    }
    pub fn ext_scan(&self, rel: &Relation) -> Res<Scan> {
        let p = self.ext_path(rel)?;
        let fail = |e: io::Error| io_err("open", name(rel), "io_open_err", &e);
        let layout = Layout::new(rel);
        let file = match p.metadata() {
            // O arquivo só nasce na primeira escrita.
            Err(e) if e.kind() == io::ErrorKind::NotFound => None,
            Err(e) => return Err(fail(e)),
            Ok(m) if !m.is_file() => return Err(fail(io::Error::other("Not a regular file"))),
            Ok(_) => Some(File::open(p).map_err(fail)?),
        };
        // O tamanho é fixado aqui: a leitura não alcança o que a própria instrução acrescentar.
        let end = file.as_ref().map_or(Ok(0), |f| f.metadata().map(|m| m.len())).map_err(fail)? / layout.len.max(1) as u64;
        Ok(Scan { file, name: name(rel).into(), layout, next: 0, end, buf: vec![], pos: 0 })
    }
}

/// Leitura sequencial; um resto menor que um registro no fim do arquivo é ignorado.
pub struct Scan {
    file: Option<File>,
    name: String,
    layout: Layout,
    next: u64,
    end: u64,
    buf: Vec<u8>,
    pos: usize,
}
impl Scan {
    /// Passa a ler só o registro `n`, contado a partir de 1.
    pub fn only(&mut self, n: Option<u64>) -> Res<()> {
        let n = n.filter(|n| (1..=self.end).contains(n));
        (self.next, self.end) = n.map_or((0, 0), |n| (n - 1, n));
        if let (Some(f), true) = (&mut self.file, n.is_some()) {
            f.seek(SeekFrom::Start(self.next * self.layout.len as u64)).map_err(|e| io_err("read", &self.name, "io_read_err", &e))?;
        }
        Ok(())
    }
    pub fn next(&mut self) -> Res<Option<(u64, Vec<Value>)>> {
        let len = self.layout.len;
        if self.next >= self.end {
            return Ok(None);
        }
        if self.pos >= self.buf.len() {
            let Some(f) = &mut self.file else { return Ok(None) };
            let n = ((CHUNK / len.max(1)).max(1) as u64).min(self.end - self.next) as usize;
            self.buf.resize(n * len, 0);
            f.read_exact(&mut self.buf).map_err(|e| io_err("read", &self.name, "io_read_err", &e))?;
            self.pos = 0;
        }
        let row = self.layout.decode(&self.buf[self.pos..self.pos + len])?;
        self.pos += len;
        self.next += 1;
        Ok(Some((self.next, row)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn paths_stay_inside() {
        let base = std::env::temp_dir().join(format!("rsql-ext-{}", std::process::id()));
        let (ok, out) = (base.join("ok"), base.join("fora"));
        std::fs::create_dir_all(&ok).unwrap();
        std::fs::create_dir_all(&out).unwrap();
        std::fs::write(out.join("x"), "x").unwrap();
        #[cfg(unix)]
        for (to, n) in [(out.join("x"), "atalho"), (out.join("novo"), "quebrado"), (out.clone(), "dir")] {
            std::os::unix::fs::symlink(to, ok.join(n)).unwrap();
        }
        let dirs = [ok.canonicalize().unwrap()];
        let at = |n: &str| locate(n, &dirs);
        assert_eq!(at("a.dat").unwrap(), dirs[0].join("a.dat"));
        assert_eq!(at(dirs[0].join("a.dat").to_str().unwrap()).unwrap(), dirs[0].join("a.dat"));
        for n in ["../fora/x", "atalho", "quebrado", "dir/novo", "/etc/passwd", "", "..", "nada/../../fora/x"] {
            assert!(at(n).unwrap_err().is("conf_access_denied"), "{n}");
        }
        assert!(at("nada/x").unwrap_err().is("io_error"));
        assert!(locate("a.dat", &[]).unwrap_err().is("conf_access_denied"));
        std::fs::remove_dir_all(base).unwrap();
    }
}
