//! Protocolo de rede do Firebird: XDR, cifras, formatos BLR e leitura de pacotes.

use flate2::{Compress, Compression, Decompress, FlushCompress, FlushDecompress};
use crate::decimal::Dec;
use crate::value::*;
use sha2::{Digest, Sha256};
use std::collections::HashMap;
use std::io::{self, Read, Write};
use std::net::TcpStream;

// ---------------------------------------------------------------- cifras

pub enum Cipher {
    Arc4 { s: [u8; 256], i: u8, j: u8 },
    ChaCha { st: [u32; 16], buf: [u8; 64], pos: usize, wide: bool },
}
impl Cipher {
    /// `iv`: 8 bytes para ChaCha64; 16 (12 de nonce e 4 de contador) para ChaCha.
    pub fn new(plugin: &str, key: &[u8], iv: &[u8]) -> Option<Cipher> {
        match plugin {
            "Arc4" => {
                let mut s = [0u8; 256];
                s.iter_mut().enumerate().for_each(|(i, x)| *x = i as u8);
                let mut j = 0u8;
                for i in 0..256 {
                    j = j.wrapping_add(s[i]).wrapping_add(key[i % key.len()]);
                    s.swap(i, j as usize);
                }
                Some(Cipher::Arc4 { s, i: 0, j: 0 })
            }
            "ChaCha" | "ChaCha64" => {
                let k = Sha256::digest(key);
                let w = |b: &[u8], i: usize| u32::from_le_bytes([b[i * 4], b[i * 4 + 1], b[i * 4 + 2], b[i * 4 + 3]]);
                let mut st = [0u32; 16];
                st[..4].copy_from_slice(&[0x61707865, 0x3320646e, 0x79622d32, 0x6b206574]);
                for i in 0..8 {
                    st[4 + i] = w(&k, i);
                }
                let wide = plugin == "ChaCha64";
                if wide {
                    (st[14], st[15]) = (w(iv, 0), w(iv, 1));
                } else {
                    for i in 0..3 {
                        st[13 + i] = w(iv, i);
                    }
                    st[12] = u32::from_be_bytes([iv[12], iv[13], iv[14], iv[15]]);
                }
                Some(Cipher::ChaCha { st, buf: [0; 64], pos: 64, wide })
            }
            _ => None,
        }
    }
    pub fn apply(&mut self, data: &mut [u8]) {
        match self {
            Cipher::Arc4 { s, i, j } => {
                for b in data {
                    *i = i.wrapping_add(1);
                    *j = j.wrapping_add(s[*i as usize]);
                    s.swap(*i as usize, *j as usize);
                    *b ^= s[s[*i as usize].wrapping_add(s[*j as usize]) as usize];
                }
            }
            Cipher::ChaCha { st, buf, pos, wide } => {
                for b in data {
                    if *pos == 64 {
                        *buf = block(st);
                        *pos = 0;
                        st[12] = st[12].wrapping_add(1);
                        if *wide && st[12] == 0 {
                            st[13] = st[13].wrapping_add(1);
                        }
                    }
                    *b ^= buf[*pos];
                    *pos += 1;
                }
            }
        }
    }
}
fn block(st: &[u32; 16]) -> [u8; 64] {
    let mut x = *st;
    let mut q = |a: usize, b: usize, c: usize, d: usize| {
        x[a] = x[a].wrapping_add(x[b]);
        x[d] = (x[d] ^ x[a]).rotate_left(16);
        x[c] = x[c].wrapping_add(x[d]);
        x[b] = (x[b] ^ x[c]).rotate_left(12);
        x[a] = x[a].wrapping_add(x[b]);
        x[d] = (x[d] ^ x[a]).rotate_left(8);
        x[c] = x[c].wrapping_add(x[d]);
        x[b] = (x[b] ^ x[c]).rotate_left(7);
    };
    for _ in 0..10 {
        q(0, 4, 8, 12);
        q(1, 5, 9, 13);
        q(2, 6, 10, 14);
        q(3, 7, 11, 15);
        q(0, 5, 10, 15);
        q(1, 6, 11, 12);
        q(2, 7, 8, 13);
        q(3, 4, 9, 14);
    }
    let mut o = [0u8; 64];
    for i in 0..16 {
        o[i * 4..i * 4 + 4].copy_from_slice(&x[i].wrapping_add(st[i]).to_le_bytes());
    }
    o
}

// ---------------------------------------------------------------- entrada e saída

fn bad(m: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, m)
}

pub struct In {
    s: TcpStream,
    buf: Vec<u8>,
    pos: usize,
    pub cipher: Option<Cipher>,
    inflate: Option<Decompress>,
    /// Bytes decifrados ainda por descomprimir.
    packed: Vec<u8>,
    /// Nas conexões que este servidor abre: interrompe a espera se a sessão for cancelada.
    pub stop: Option<crate::external::Stop>,
    /// Maior campo aceito; pequeno até a autenticação.
    pub limit: usize,
}
impl In {
    pub fn new(s: TcpStream) -> In {
        In { s, buf: vec![], pos: 0, cipher: None, inflate: None, packed: vec![], stop: None, limit: 64 << 10 }
    }
    /// Passa a decifrar, inclusive o que já foi lido mas não consumido.
    pub fn encrypt(&mut self, mut c: Cipher) {
        if self.inflate.is_some() {
            c.apply(&mut self.packed);
        } else {
            c.apply(&mut self.buf[self.pos..]);
        }
        self.cipher = Some(c);
    }
    /// Passa a descomprimir tudo o que vier a seguir.
    pub fn compress(&mut self) {
        self.packed = self.buf.split_off(self.pos);
        self.inflate = Some(Decompress::new(true));
    }
    /// Devolve um código de operação já lido.
    pub fn unread(&mut self, op: i32) {
        let rest = self.buf.split_off(self.pos);
        self.buf = op.to_be_bytes().to_vec();
        self.buf.extend(rest);
        self.pos = 0;
    }
    fn fill(&mut self) -> io::Result<()> {
        if self.inflate.is_none() {
            return self.receive();
        }
        loop {
            if self.packed.is_empty() {
                self.receive()?;
                self.packed = std::mem::take(&mut self.buf);
            }
            let Some(z) = &mut self.inflate else { return Err(bad("no decompressor")) };
            self.buf.resize(32 << 10, 0);
            self.pos = 0;
            let (i, o) = (z.total_in(), z.total_out());
            z.decompress(&self.packed, &mut self.buf, FlushDecompress::Sync).map_err(|_| bad("invalid compressed data"))?;
            let (i, o) = ((z.total_in() - i) as usize, (z.total_out() - o) as usize);
            self.packed.drain(..i);
            self.buf.truncate(o);
            if o > 0 {
                return Ok(());
            }
            if i == 0 {
                self.packed.clear();
            }
        }
    }
    fn receive(&mut self) -> io::Result<()> {
        self.buf.resize(32 << 10, 0);
        let n = loop {
            match self.s.read(&mut self.buf) {
                Err(e) if matches!(e.kind(), io::ErrorKind::WouldBlock | io::ErrorKind::TimedOut | io::ErrorKind::Interrupted) && self.stop.as_mut().is_some_and(|s| s.wait()) => {}
                r => break r?,
            }
        };
        self.buf.truncate(n);
        self.pos = 0;
        if n == 0 {
            return Err(io::ErrorKind::UnexpectedEof.into());
        }
        if let Some(c) = &mut self.cipher {
            c.apply(&mut self.buf);
        }
        Ok(())
    }
    pub fn raw(&mut self, n: usize) -> io::Result<Vec<u8>> {
        if n > self.limit {
            return Err(bad("field too long"));
        }
        let mut v = Vec::with_capacity(n);
        while v.len() < n {
            if self.pos == self.buf.len() {
                self.fill()?;
            }
            let k = (n - v.len()).min(self.buf.len() - self.pos);
            v.extend_from_slice(&self.buf[self.pos..self.pos + k]);
            self.pos += k;
        }
        Ok(v)
    }
    /// Bytes com preenchimento até múltiplo de quatro.
    pub fn opaque(&mut self, n: usize) -> io::Result<Vec<u8>> {
        let v = self.raw(n)?;
        self.raw((4 - n % 4) % 4)?;
        Ok(v)
    }
    pub fn int(&mut self) -> io::Result<i32> {
        let b = self.raw(4)?;
        Ok(i32::from_be_bytes([b[0], b[1], b[2], b[3]]))
    }
    pub fn uint(&mut self) -> io::Result<u32> {
        Ok(self.int()? as u32)
    }
    pub fn bytes(&mut self) -> io::Result<Vec<u8>> {
        let n = self.uint()? as usize;
        self.opaque(n)
    }
    pub fn text(&mut self) -> io::Result<String> {
        Ok(String::from_utf8_lossy(&self.bytes()?).into_owned())
    }
    pub fn hyper(&mut self) -> io::Result<u64> {
        let b = self.raw(8)?;
        Ok(b.iter().fold(0, |a, x| a << 8 | *x as u64))
    }
}

/// Buffer de resposta.
#[derive(Default)]
pub struct Out {
    pub b: Vec<u8>,
}
impl Out {
    pub fn int(&mut self, v: i32) -> &mut Self {
        self.b.extend(v.to_be_bytes());
        self
    }
    pub fn hyper(&mut self, v: u64) -> &mut Self {
        self.b.extend(v.to_be_bytes());
        self
    }
    pub fn opaque(&mut self, v: &[u8]) -> &mut Self {
        self.b.extend_from_slice(v);
        self.b.extend(std::iter::repeat_n(0, (4 - v.len() % 4) % 4));
        self
    }
    pub fn bytes(&mut self, v: &[u8]) -> &mut Self {
        self.int(v.len() as i32).opaque(v)
    }
}

pub struct Sender {
    pub s: TcpStream,
    pub cipher: Option<Cipher>,
    pub deflate: Option<Compress>,
}
impl Sender {
    pub fn compress(&mut self) {
        self.deflate = Some(Compress::new(Compression::fast(), true));
    }
    pub fn send(&mut self, o: &mut Out) -> io::Result<()> {
        if let Some(z) = &mut self.deflate {
            let mut v = Vec::with_capacity(o.b.len() / 2 + 64);
            let start = z.total_in();
            // Termina quando tudo foi consumido e a saída não encheu o buffer.
            loop {
                v.reserve(4096);
                let used = (z.total_in() - start) as usize;
                z.compress_vec(&o.b[used..], &mut v, FlushCompress::Sync).map_err(|_| bad("compression failed"))?;
                if (z.total_in() - start) as usize == o.b.len() && v.len() < v.capacity() {
                    break;
                }
            }
            o.b = v;
        }
        if let Some(c) = &mut self.cipher {
            c.apply(&mut o.b);
        }
        let r = self.s.write_all(&o.b);
        o.b.clear();
        r
    }
}

// ---------------------------------------------------------------- formatos

/// Campo de mensagem no formato pedido pelo cliente.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Fmt {
    pub blr: u8,
    pub len: usize,
    pub scale: i8,
    pub cs: u8,
}
impl Fmt {
    pub fn is_text(&self) -> bool {
        matches!(self.blr, 14 | 15 | 37 | 38 | 40 | 41)
    }
    pub fn desc(&self) -> Desc {
        let t = match self.blr {
            7 => Ty::Short,
            8 => Ty::Long,
            16 => Ty::Int64,
            26 => Ty::Int128,
            10 => Ty::Float,
            27 | 11 => Ty::Double,
            24 => Ty::Dec16,
            25 => Ty::Dec34,
            12 => Ty::Date,
            13 => Ty::Time,
            35 => Ty::Timestamp,
            28 | 30 => Ty::TimeTz,
            29 | 31 => Ty::TimestampTz,
            23 => Ty::Bool,
            9 | 17 => Ty::Blob(0),
            37 | 38 | 40 | 41 => return Desc::text(self.len as u32, self.cs),
            _ => return Desc { ty: Ty::Text(self.len as u32), cs: self.cs, ..Desc::new(Ty::Null) },
        };
        Desc { scale: self.scale, ..Desc::new(t) }
    }
}

pub fn parse_blr(b: &[u8]) -> Option<Vec<Fmt>> {
    if b.is_empty() {
        return Some(vec![]);
    }
    let mut p = 0;
    let mut get = |n: usize| -> Option<u32> {
        let s = b.get(p..p + n)?;
        p += n;
        Some(s.iter().rev().fold(0, |a, x| a << 8 | *x as u32))
    };
    if !matches!(get(1)?, 4 | 5) || get(1)? != 2 {
        return None;
    }
    let mut v = vec![];
    if get(1)? != 4 {
        return Some(v);
    }
    get(1)?;
    let n = get(2)?;
    for i in 0..n {
        let blr = get(1)? as u8;
        let mut f = Fmt { blr, len: 0, scale: 0, cs: 0 };
        match blr {
            14 | 37 | 40 => f.len = get(2)? as usize,
            15 | 38 | 41 => {
                f.cs = get(2)? as u8;
                f.len = get(2)? as usize;
            }
            7 | 8 | 9 | 16 | 26 => f.scale = get(1)? as i8,
            17 => {
                get(4)?;
            }
            10..=13 | 23..=25 | 27..=31 | 35 => {}
            _ => return None,
        }
        // Os campos ímpares são os indicadores de nulo.
        if i % 2 == 0 {
            v.push(f);
        }
    }
    Some(v)
}

/// Lê uma mensagem compacta: mapa de nulos e os campos não nulos.
pub fn read_message(r: &mut In, f: &[Fmt]) -> io::Result<Vec<Value>> {
    let nulls = if f.is_empty() { vec![] } else { r.opaque(f.len().div_ceil(8))? };
    read_fields(r, f, &nulls)
}
/// Campos em sequência; as mensagens de requisições BLR não têm mapa de nulos.
fn read_fields(r: &mut In, f: &[Fmt], nulls: &[u8]) -> io::Result<Vec<Value>> {
    let mut v = Vec::with_capacity(f.len());
    for (i, x) in f.iter().enumerate() {
        if nulls.get(i / 8).is_some_and(|b| b >> (i % 8) & 1 == 1) {
            v.push(Value::Null);
            continue;
        }
        v.push(match x.blr {
            14 | 15 => Value::Bytes(r.opaque(x.len)?.into()),
            37 | 38 | 40 | 41 => {
                let n = r.uint()? as usize;
                if n > x.len {
                    return Err(bad("string longer than declared"));
                }
                Value::Bytes(r.opaque(n)?.into())
            }
            7 | 8 => Value::Int(r.int()? as i128, x.scale),
            16 => Value::Int(r.hyper()? as i64 as i128, x.scale),
            26 => {
                let hi = r.hyper()? as i64 as i128;
                Value::Int(hi << 64 | r.hyper()? as i128, x.scale)
            }
            9 | 17 => Value::Int(r.hyper()? as i128, 0),
            10 => Value::Double(f32::from_bits(r.uint()?) as f64),
            27 | 11 => Value::Double(f64::from_bits(r.hyper()?)),
            24 => Value::Dec(Dec::decode(&r.raw(8)?)),
            25 => Value::Dec(Dec::decode(&r.raw(16)?)),
            12 => Value::Date(r.int()?),
            13 => Value::Time(r.uint()?),
            35 => {
                let d = r.int()?;
                Value::Ts(d, r.uint()?)
            }
            28 | 30 => {
                let t = r.uint()?;
                let z = r.uint()? as u16;
                if x.blr == 30 {
                    r.int()?;
                }
                Value::TimeTz(t, z)
            }
            29 | 31 => {
                let (d, t) = (r.int()?, r.uint()?);
                let z = r.uint()? as u16;
                if x.blr == 31 {
                    r.int()?;
                }
                Value::TsTz(d, t, z)
            }
            23 => Value::Bool(r.opaque(1)?[0] != 0),
            _ => return Err(bad("unknown field type")),
        });
    }
    Ok(v)
}

// ---------------------------------------------------------------- pacotes

#[derive(Debug)]
pub struct Exec {
    pub stmt: u32,
    pub tx: u32,
    pub fmt: Vec<Fmt>,
    pub args: Option<Vec<Value>>,
    /// `Some` em op_execute2: formato da linha de saída.
    pub out: Option<Vec<Fmt>>,
    pub timeout: u32,
    pub scroll: bool,
}

#[derive(Debug)]
pub enum Packet {
    Disconnect,
    Attach { create: bool, path: String, dpb: Vec<u8> },
    ServiceAttach { spb: Vec<u8> },
    Detach,
    DropDb,
    ServiceDetach,
    ServiceInfo { send: Vec<u8>, items: Vec<u8>, len: usize },
    ServiceStart(Vec<u8>),
    Transaction(Vec<u8>),
    Commit(u32),
    Rollback(u32),
    CommitRetain(u32),
    RollbackRetain(u32),
    /// Primeira fase de commit em duas fases.
    PrepareTx(u32, Vec<u8>),
    Reconnect(u64),
    AllocStmt,
    Prepare { tx: u32, stmt: u32, sql: Vec<u8>, items: Vec<u8>, len: usize },
    Execute(Exec),
    ExecImmediate { x: Exec, sql: Vec<u8> },
    Fetch { stmt: u32, fmt: Option<Vec<Fmt>>, n: usize, op: i32, pos: i32 },
    FreeStmt(u32, i32),
    SetCursor(u32, String),
    InfoSql { stmt: u32, items: Vec<u8>, len: usize },
    InfoCursor { stmt: u32, items: Vec<u8>, len: usize },
    InfoDb { items: Vec<u8>, len: usize },
    InfoTx { tx: u32, items: Vec<u8>, len: usize },
    InfoBlob { blob: u32, items: Vec<u8>, len: usize },
    CreateBlob { bpb: Vec<u8>, tx: u32 },
    OpenBlob { bpb: Vec<u8>, id: u64 },
    GetSegment(u32, usize),
    PutSegment(u32, Vec<u8>, bool),
    SeekBlob(u32, i32, i32),
    CloseBlob(u32),
    CancelBlob(u32),
    ConnectRequest,
    QueEvents { events: Vec<u8>, id: u32 },
    CancelEvents(u32),
    BatchCreate { stmt: u32, fmt: Vec<Fmt>, pb: Vec<u8> },
    BatchMsg { stmt: u32, rows: Vec<Vec<Value>> },
    BatchExec { stmt: u32, tx: u32 },
    BatchFree(u32),
    BatchCancel(u32),
    BatchRegBlob { stmt: u32, exist: u64, id: u64 },
    BatchBpb,
    BatchInfo { stmt: u32, items: Vec<u8>, len: usize },
    Sync,
    /// Requisições BLR: compilar, iniciar/enviar/receber, parar e liberar.
    Compile(Vec<u8>),
    Request { op: i32, req: u32, tx: u32, args: Option<Vec<Value>> },
    Unwind(u32),
    Release(u32),
    /// Lê ou grava elementos de um array.
    GetSlice { tx: u32, id: u64, len: usize, sdl: Vec<u8> },
    PutSlice { tx: u32, id: u64, sdl: Box<crate::array::Sdl>, data: Vec<Value> },
    /// Reconhecido, mas sem suporte: a mensagem diz o quê.
    Unsupported(&'static str),
}

pub const LAST: u32 = 0xFFFF;

/// Leitor de pacotes após a autenticação.
pub struct Reader {
    pub r: In,
    pub proto: u16,
    /// Formato dos lotes em aberto, por instrução.
    batches: HashMap<u32, Vec<Fmt>>,
    pub requests: Requests,
}
/// Mensagens de cada requisição BLR compilada, partilhadas entre a leitura e a execução.
pub type Requests = std::sync::Arc<std::sync::Mutex<HashMap<u32, HashMap<u8, Vec<Fmt>>>>>;

impl Reader {
    pub fn new(r: In, proto: u16) -> Reader {
        Reader { r, proto, batches: HashMap::new(), requests: Default::default() }
    }
    fn blr(&mut self) -> io::Result<(Vec<Fmt>, bool)> {
        let b = self.r.bytes()?;
        Ok((parse_blr(&b).ok_or_else(|| bad("invalid message format"))?, b.is_empty()))
    }
    fn message(&mut self) -> io::Result<(Vec<Fmt>, Option<Vec<Value>>)> {
        let (fmt, _) = self.blr()?;
        self.r.int()?;
        let n = self.r.int()?;
        let v = if n > 0 { Some(read_message(&mut self.r, &fmt)?) } else { None };
        Ok((fmt, v))
    }
    fn info(&mut self) -> io::Result<(u32, Vec<u8>, usize)> {
        let o = self.r.uint()?;
        self.r.int()?;
        let items = self.r.bytes()?;
        Ok((o, items, (self.r.uint()? as usize).min(1 << 20)))
    }

    /// Próximo pacote. `cancel` é chamado de imediato para op_cancel.
    pub fn next(&mut self, cancel: &mut dyn FnMut(i32)) -> io::Result<Packet> {
        use Packet::*;
        loop {
            let op = self.r.int()?;
            let r = &mut self.r;
            return Ok(match op {
                71 => continue,
                91 => {
                    let k = r.int()?;
                    cancel(k);
                    continue;
                }
                2 | 6 => Disconnect,
                19 | 20 => {
                    r.int()?;
                    let path = r.text()?;
                    Attach { create: op == 20, path, dpb: r.bytes()? }
                }
                82 => {
                    r.int()?;
                    r.bytes()?;
                    ServiceAttach { spb: r.bytes()? }
                }
                21 => {
                    r.int()?;
                    Detach
                }
                81 => {
                    r.int()?;
                    DropDb
                }
                83 => {
                    r.int()?;
                    ServiceDetach
                }
                84 => {
                    r.int()?;
                    r.int()?;
                    let send = r.bytes()?;
                    let items = r.bytes()?;
                    ServiceInfo { send, items, len: r.uint()? as usize }
                }
                85 => {
                    r.int()?;
                    r.int()?;
                    ServiceStart(r.bytes()?)
                }
                29 => {
                    r.int()?;
                    Transaction(r.bytes()?)
                }
                30 => Commit(r.uint()?),
                31 => Rollback(r.uint()?),
                50 => CommitRetain(r.uint()?),
                86 => RollbackRetain(r.uint()?),
                32 => PrepareTx(r.uint()?, vec![]),
                51 => {
                    let t = r.uint()?;
                    PrepareTx(t, r.bytes()?)
                }
                33 => {
                    r.int()?;
                    Reconnect(r.bytes()?.iter().take(8).rev().fold(0, |a, x| a << 8 | *x as u64))
                }
                62 => {
                    r.int()?;
                    AllocStmt
                }
                68 => {
                    let (tx, stmt) = (r.uint()?, r.uint()?);
                    r.int()?;
                    let sql = r.bytes()?;
                    let items = r.bytes()?;
                    Prepare { tx, stmt, sql, items, len: r.uint()? as usize }
                }
                63 | 76 => {
                    let (stmt, tx) = (r.uint()?, r.uint()?);
                    let (fmt, args) = self.message()?;
                    let mut out = None;
                    if op == 76 {
                        out = Some(self.blr()?.0);
                        self.r.int()?;
                    }
                    let timeout = if self.proto >= 16 { self.r.uint()? } else { 0 };
                    let scroll = self.proto >= 18 && self.r.uint()? & 1 != 0;
                    Execute(Exec { stmt, tx, fmt, args, out, timeout, scroll })
                }
                64 | 75 => {
                    let mut x = Exec { stmt: 0, tx: 0, fmt: vec![], args: None, out: None, timeout: 0, scroll: false };
                    if op == 75 {
                        (x.fmt, x.args) = self.message()?;
                        x.out = Some(self.blr()?.0);
                        self.r.int()?;
                    }
                    let r = &mut self.r;
                    x.tx = r.uint()?;
                    r.int()?;
                    r.int()?;
                    let sql = r.bytes()?;
                    r.bytes()?;
                    r.int()?;
                    ExecImmediate { x, sql }
                }
                65 | 112 => {
                    let stmt = r.uint()?;
                    let (fmt, empty) = self.blr()?;
                    let r = &mut self.r;
                    r.int()?;
                    let n = r.uint()? as usize;
                    let (op, pos) = if op == 112 { (r.int()?, r.int()?) } else { (0, 0) };
                    Fetch { stmt, fmt: (!empty).then_some(fmt), n, op, pos }
                }
                67 => FreeStmt(r.uint()?, r.int()?),
                69 => {
                    let s = r.uint()?;
                    let n = r.text()?;
                    r.int()?;
                    SetCursor(s, n.trim_end_matches('\0').trim_end().to_string())
                }
                40 => {
                    let (_, items, len) = self.info()?;
                    InfoDb { items, len }
                }
                42 => {
                    let (tx, items, len) = self.info()?;
                    InfoTx { tx, items, len }
                }
                43 => {
                    let (blob, items, len) = self.info()?;
                    InfoBlob { blob, items, len }
                }
                70 => {
                    let (stmt, items, len) = self.info()?;
                    InfoSql { stmt, items, len }
                }
                111 => {
                    let (stmt, items, len) = self.info()?;
                    BatchInfo { stmt, items, len }
                }
                113 => {
                    let (stmt, items, len) = self.info()?;
                    InfoCursor { stmt, items, len }
                }
                34 | 57 => {
                    let bpb = if op == 57 { r.bytes()? } else { vec![] };
                    let tx = r.uint()?;
                    r.hyper()?;
                    CreateBlob { bpb, tx }
                }
                35 | 56 => {
                    let bpb = if op == 56 { r.bytes()? } else { vec![] };
                    r.uint()?;
                    OpenBlob { bpb, id: r.hyper()? }
                }
                36 => {
                    let b = r.uint()?;
                    // O tamanho viaja como inteiro de 16 bits, às vezes com o sinal estendido.
                    let n = r.uint()? as u16 as usize;
                    r.bytes()?;
                    GetSegment(b, n)
                }
                37 | 44 => {
                    let b = r.uint()?;
                    r.int()?;
                    PutSegment(b, r.bytes()?, op == 44)
                }
                61 => SeekBlob(r.uint()?, r.int()?, r.int()?),
                38 => CancelBlob(r.uint()?),
                39 => CloseBlob(r.uint()?),
                53 => {
                    r.int()?;
                    r.int()?;
                    r.int()?;
                    ConnectRequest
                }
                48 => {
                    r.int()?;
                    let events = r.bytes()?;
                    r.int()?;
                    r.int()?;
                    QueEvents { events, id: r.uint()? }
                }
                49 => {
                    r.int()?;
                    CancelEvents(r.uint()?)
                }
                93 | 110 => Sync,
                99 => {
                    let stmt = r.uint()?;
                    let (fmt, _) = self.blr()?;
                    self.r.int()?;
                    let pb = self.r.bytes()?;
                    self.batches.insert(stmt, fmt.clone());
                    BatchCreate { stmt, fmt, pb }
                }
                100 => {
                    let stmt = r.uint()?;
                    let n = r.uint()? as usize;
                    let f = self.batches.get(&stmt).cloned().ok_or_else(|| bad("unknown batch"))?;
                    let mut rows = vec![];
                    for _ in 0..n {
                        rows.push(read_message(&mut self.r, &f)?);
                    }
                    BatchMsg { stmt, rows }
                }
                101 => BatchExec { stmt: r.uint()?, tx: r.uint()? },
                102 => {
                    let s = r.uint()?;
                    self.batches.remove(&s);
                    BatchFree(s)
                }
                109 => BatchCancel(r.uint()?),
                104 => BatchRegBlob { stmt: r.uint()?, exist: r.hyper()?, id: r.hyper()? },
                106 => {
                    r.uint()?;
                    r.bytes()?;
                    BatchBpb
                }
                22 => {
                    r.int()?;
                    Compile(r.bytes()?)
                }
                23..=26 | 73 | 74 => {
                    let req = r.uint()?;
                    r.int()?;
                    let tx = r.uint()?;
                    let msg = r.int()? as u8;
                    r.int()?;
                    let args = if matches!(op, 24 | 25 | 74) {
                        let f = crate::store::lock(&self.requests).get(&req).and_then(|m| m.get(&msg)).cloned().ok_or_else(|| bad("unknown request"))?;
                        Some(read_fields(&mut self.r, &f, &[])?)
                    } else {
                        None
                    };
                    Request { op, req, tx, args }
                }
                27 => Unwind(r.uint()?),
                28 => Release(r.uint()?),
                55 => {
                    r.int()?;
                    r.int()?;
                    r.bytes()?;
                    Unsupported("dynamic DDL (isc_ddl)")
                }
                58 => {
                    let (tx, id, len, sdl) = (r.uint()?, r.hyper()?, r.uint()? as usize, r.bytes()?);
                    r.bytes()?;
                    r.uint()?;
                    GetSlice { tx, id, len, sdl }
                }
                59 => {
                    let (tx, id) = (r.uint()?, r.hyper()?);
                    r.uint()?;
                    let sdl = r.bytes()?;
                    r.bytes()?;
                    let len = r.uint()? as usize;
                    // Sem entender o formato não há como saber onde o pacote termina.
                    let sdl = crate::array::Sdl::parse(&sdl).map_err(|_| bad("invalid slice description"))?;
                    let n = len / sdl.stride();
                    if n > crate::array::MAX_ELEMENTS as usize {
                        return Err(bad("array slice too big"));
                    }
                    let mut data = vec![];
                    for _ in 0..n {
                        data.append(&mut read_fields(r, &[sdl.fmt], &[])?);
                    }
                    PutSlice { tx, id, sdl: Box::new(sdl), data }
                }
                _ => return Err(bad(&format!("unexpected operation {op}"))),
            });
        }
    }
}
