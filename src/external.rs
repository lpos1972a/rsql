//! `EXECUTE STATEMENT ... ON EXTERNAL`: cliente do protocolo do Firebird e conexões externas.
//!
//! Um banco em outro servidor é alcançado por TCP, com autenticação SRP e cifra. Um banco deste
//! servidor usa o mesmo cliente sobre um par de sockets locais, já autenticado.

use crate::charset::{self, UTF8};
use crate::error::*;
use crate::exec::Att;
use crate::server::Server;
use crate::srp;
use crate::store::lock;
use crate::store::TxMode;
use crate::value::*;
use crate::wire::{Cipher, Fmt, In, Out, Sender, parse_blr, read_message};
use std::cell::RefCell;
use std::collections::VecDeque;
use std::io;
use std::net::{TcpStream, ToSocketAddrs};
use std::rc::Rc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

const CONNECT_WAIT: Duration = Duration::from_secs(20);
/// Intervalo em que uma espera pela rede confere se o cliente cancelou.
const POLL: Duration = Duration::from_millis(200);
/// Quanto esperar por um servidor que recebeu um pedido de cancelamento.
const CANCEL_WAIT: Duration = Duration::from_secs(10);
const ROWS_PER_FETCH: i32 = 200;

/// Onde está o banco externo.
#[derive(Debug, PartialEq)]
enum Place {
    Local(String),
    Net { host: String, port: u16, path: String },
}
/// Entende `host/porta:caminho`, `inet://host:porta/caminho` e caminhos locais, com ou sem provedor.
fn place(s: &str) -> Res<Place> {
    let mut s = s.trim();
    if let Some((p, rest)) = s.split_once("::") {
        if !p.is_empty() && p.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
            if !p.eq_ignore_ascii_case("firebird") {
                return Err(gds("eds_provider_not_found").s(p));
            }
            s = rest;
        }
    }
    let bad = || gds("network_error").s(s).gds("net_connect_err");
    let url = ["inet://", "inet4://", "inet6://"].iter().find_map(|p| s.get(..p.len()).filter(|h| h.eq_ignore_ascii_case(p)).map(|_| &s[p.len()..]));
    let (addr, path, sep) = if let Some(u) = url {
        let (a, p) = u.split_once('/').ok_or_else(bad)?;
        (if a.is_empty() { "localhost" } else { a }, p, ':')
    } else {
        // Um IPv6 vem entre colchetes; uma letra só antes de `:` é uma unidade de disco.
        let from = if s.starts_with('[') { s.find(']').ok_or_else(bad)? } else { 0 };
        match s[from..].find(':').map(|i| i + from) {
            Some(i) if i > 1 && !s[..i].starts_with(['/', '\\', '.']) => (&s[..i], &s[i + 1..], '/'),
            _ => return Ok(Place::Local(s.into())),
        }
    };
    let (host, port) = match addr.strip_prefix('[') {
        Some(r) => {
            let (h, p) = r.split_once(']').ok_or_else(bad)?;
            (h, p.strip_prefix(sep))
        }
        None => addr.split_once(sep).map_or((addr, None), |(h, p)| (h, Some(p))),
    };
    let port = match port {
        None | Some("gds_db") => 3050,
        Some(p) => p.parse().map_err(|_| bad())?,
    };
    Ok(Place::Net { host: host.into(), port, path: path.into() })
}

// ---------------------------------------------------------------- cliente

struct Client {
    r: In,
    w: Arc<Mutex<Sender>>,
    o: Out,
    timeouts: bool,
    broken: bool,
}
type Answer = (u32, u64, Vec<u8>);

fn lost(e: &io::Error) -> Error {
    match e.kind() {
        io::ErrorKind::InvalidData => gds("net_read_err").gds("random").s(e.to_string()),
        _ => gds("net_read_err"),
    }
}
impl Client {
    fn over(s: TcpStream) -> io::Result<Client> {
        s.set_nodelay(true)?;
        let mut r = In::new(s.try_clone()?);
        r.limit = 512 << 20;
        Ok(Client { r, w: Arc::new(Mutex::new(Sender { s, cipher: None, deflate: None })), o: Out::default(), timeouts: false, broken: false })
    }
    fn connect(host: &str, port: u16, path: &str, user: &str, password: &str, stop: &Stop) -> Res<Client> {
        let fail = || gds("network_error").s(host).gds("net_connect_err");
        let mut s = None;
        for a in (host, port).to_socket_addrs().map_err(|_| fail())? {
            s = TcpStream::connect_timeout(&a, CONNECT_WAIT).ok();
            if s.is_some() {
                break;
            }
        }
        let mut c = Client::over(s.ok_or_else(fail)?).map_err(|_| fail())?;
        c.r.stop = Some(stop.clone());
        c.r.limit = 1 << 20;
        c.login(path, user, password)?;
        c.r.limit = 512 << 20;
        Ok(c)
    }
    /// Passa a obedecer aos cancelamentos da instrução corrente.
    fn watch(&mut self, a: &Att) {
        self.r.stop = Some(Stop { wire: Some(self.w.clone()), ..Stop::of(a) });
    }
    fn io<T>(&mut self, r: io::Result<T>) -> Res<T> {
        r.map_err(|e| {
            self.broken = true;
            lost(&e)
        })
    }
    fn send(&mut self) -> Res<()> {
        let r = lock(&self.w).send(&mut self.o);
        self.io(r)
    }
    fn login(&mut self, path: &str, user: &str, password: &str) -> Res<()> {
        let auth = srp::Client::new();
        let key = auth.public();
        let list = "Srp256,Srp512,Srp384,Srp224,Srp";
        let mut id = vec![];
        let mut put = |t: u8, v: &[u8]| {
            id.extend([t, v.len() as u8]);
            id.extend_from_slice(v);
        };
        put(9, user.get(..255).unwrap_or(user).as_bytes());
        put(8, b"Srp256");
        put(10, list.as_bytes());
        for (i, k) in key.as_bytes().chunks(254).enumerate() {
            put(7, &[&[i as u8], k].concat());
        }
        put(11, &1i32.to_le_bytes());
        put(1, b"rsql");
        put(6, b"");
        self.o.int(1).int(19).int(3).int(1).bytes(path.as_bytes()).int(2).bytes(&id);
        for v in [13, 16] {
            // Até 4: com o tipo 5 o servidor pode adiar respostas que aqui são esperadas.
            self.o.int((0xFFFF_8000u32 | v) as i32).int(1).int(0).int(4).int(v as i32);
        }
        self.send()?;
        let r = self.accept();
        let (kind, proto, mut data, mut plugin, mut done) = self.io(r)?;
        self.timeouts = proto >= 16;
        let denied = || gds("login");
        match kind {
            94 | 98 => {}
            9 => {
                self.answer()?;
                return Err(gds("connect_reject"));
            }
            _ => return Err(gds("connect_reject")),
        }
        let name = crate::stmt::ident_case(user);
        let mut session = vec![];
        for _ in 0..8 {
            if done {
                break;
            }
            let send = if data.is_empty() {
                key.clone()
            } else {
                let (proof, k) = auth.proof(&plugin, &name, password, &data).ok_or_else(denied)?;
                session = k;
                proof
            };
            self.o.int(92).bytes(send.as_bytes()).bytes(plugin.as_bytes()).bytes(list.as_bytes()).bytes(b"");
            self.send()?;
            let r = self.op();
            match self.io(r)? {
                92 => {
                    let r = (|| Ok((self.r.bytes()?, self.r.text()?, self.r.bytes()?, self.r.bytes()?)))();
                    let (d, p, ..) = self.io(r)?;
                    (data, plugin) = (d, p);
                }
                9 => {
                    let (_, _, keys) = self.answer()?;
                    done = true;
                    self.encrypt(&keys, &session)?;
                }
                _ => {
                    self.broken = true;
                    return Err(gds("net_read_err"));
                }
            }
        }
        if done { Ok(()) } else { Err(denied()) }
    }
    #[allow(clippy::type_complexity)]
    fn accept(&mut self) -> io::Result<(i32, u32, Vec<u8>, String, bool)> {
        let op = self.op()?;
        if !matches!(op, 3 | 94 | 98) {
            return Ok((op, 0, vec![], String::new(), false));
        }
        let v = self.r.uint()? & 0x7FFF;
        self.r.int()?;
        self.r.int()?;
        if op == 3 {
            return Ok((op, v, vec![], String::new(), false));
        }
        let (d, p) = (self.r.bytes()?, self.r.text()?);
        let ok = self.r.int()? != 0;
        self.r.bytes()?;
        Ok((op, v, d, p, ok))
    }
    /// Passa a cifrar com a melhor cifra oferecida pelo servidor.
    fn encrypt(&mut self, keys: &[u8], session: &[u8]) -> Res<()> {
        let (mut offered, mut ivs, mut i) = (String::new(), vec![], 0);
        while let Some(v) = keys.get(i).zip(keys.get(i + 1)).and_then(|(t, n)| Some((*t, keys.get(i + 2..i + 2 + *n as usize)?))) {
            match v.0 {
                1 => offered = String::from_utf8_lossy(v.1).into_owned(),
                3 => ivs.push(v.1),
                _ => {}
            }
            i += 2 + v.1.len();
        }
        let has = |p: &str| offered.split([' ', ',', ';']).any(|x| x == p);
        for (p, n) in [("ChaCha64", 8), ("ChaCha", 16), ("Arc4", 0)] {
            let iv = ivs.iter().find_map(|v| v.strip_prefix(p.as_bytes())?.strip_prefix(&[0]));
            let iv = if n == 0 { &[] } else { iv.filter(|v| v.len() >= n).unwrap_or_default() };
            if !has(p) || iv.len() < n || session.is_empty() {
                continue;
            }
            let (Some(a), Some(b)) = (Cipher::new(p, session, iv), Cipher::new(p, session, iv)) else { continue };
            self.o.int(96).bytes(p.as_bytes()).bytes(b"Symmetric");
            self.send()?;
            self.r.encrypt(a);
            lock(&self.w).cipher = Some(b);
            return self.call().map(|_| ());
        }
        Ok(())
    }
    fn op(&mut self) -> io::Result<i32> {
        loop {
            match self.r.int()? {
                71 => {}
                op => return Ok(op),
            }
        }
    }
    /// Corpo de um op_response já identificado.
    fn answer(&mut self) -> Res<Answer> {
        let r = self.read_answer();
        let (a, e) = self.io(r)?;
        e.map_or(Ok(a), Err)
    }
    fn read_answer(&mut self) -> io::Result<(Answer, Option<Error>)> {
        let r = &mut self.r;
        let a = (r.uint()?, r.hyper()?, r.bytes()?);
        let mut e = Error(Box::default());
        loop {
            let arg = match r.int()? {
                0 => break,
                1 => match r.uint()? {
                    0 => continue,
                    c => Arg::Gds(c),
                },
                2 | 3 | 5 => Arg::Str(r.text()?),
                4 => Arg::Num(r.int()?),
                // Avisos não interrompem.
                18 => {
                    r.int()?;
                    continue;
                }
                // SQLSTATE do erro anterior.
                19 => {
                    r.text()?;
                    continue;
                }
                _ => Arg::Num(r.int()?),
            };
            e.0.args.push(arg);
        }
        // Sobras de um aviso, sem código antes, não são erro.
        let failed = matches!(e.0.args.first(), Some(Arg::Gds(_)));
        Ok((a, failed.then_some(e)))
    }
    /// Envia o que está no buffer e espera a resposta simples.
    fn call(&mut self) -> Res<Answer> {
        self.send()?;
        self.response()
    }
    fn response(&mut self) -> Res<Answer> {
        let r = self.op();
        match self.io(r)? {
            9 => self.answer(),
            _ => {
                self.broken = true;
                Err(gds("net_read_err"))
            }
        }
    }

    fn attach(&mut self, path: &str, role: &str, tz: &str) -> Res<()> {
        // Itens com tamanho de quatro bytes, para que nenhum texto precise ser cortado.
        let mut dpb = vec![2];
        let mut put = |t: u8, v: &[u8]| {
            dpb.push(t);
            dpb.extend((v.len() as u32).to_le_bytes());
            dpb.extend_from_slice(v);
        };
        put(48, b"UTF8");
        put(63, &3i32.to_le_bytes());
        put(77, &[]);
        put(74, b"rsql");
        put(71, &std::process::id().to_le_bytes());
        if !role.is_empty() {
            put(60, role.as_bytes());
        }
        if !tz.is_empty() {
            put(91, tz.as_bytes());
        }
        self.o.int(19).int(0).bytes(path.as_bytes()).bytes(&dpb);
        self.call().map(|_| ())
    }
    fn begin(&mut self, m: &TxMode) -> Res<u32> {
        let mut t = vec![3, if m.read_only { 8 } else { 9 }];
        match m {
            TxMode { read_committed: true, .. } => t.extend([15, 17]),
            TxMode { opts: 1, .. } => t.push(1),
            _ => t.push(2),
        }
        match m.timeout {
            Some(0) => t.push(7),
            Some(n) => {
                t.extend([6, 21, 4]);
                t.extend(n.to_le_bytes());
            }
            None => t.push(6),
        }
        self.o.int(29).int(0).bytes(&t);
        Ok(self.call()?.0)
    }
    fn end(&mut self, tx: u32, commit: bool) -> Res<()> {
        self.o.int(if commit { 30 } else { 31 }).int(tx as i32);
        self.call().map(|_| ())
    }
    /// Prepara e devolve o tipo da instrução e a descrição de entradas e saídas.
    fn prepare(&mut self, stmt: u32, tx: u32, sql: &str) -> Res<(u32, Vec<Desc>, Vec<Desc>)> {
        const VARS: [u8; 7] = [7, 9, 11, 12, 13, 14, 8];
        const MAX: i32 = 65535;
        self.o.int(68).int(tx as i32).int(stmt as i32).int(3).bytes(sql.as_bytes()).bytes(&[&[21, 5], &VARS[..], &[4], &VARS[..]].concat()).int(MAX);
        let mut b = self.call()?.2;
        let mut d = Described::default();
        // Uma descrição grande vem em partes, retomadas a partir da última variável completa.
        for _ in 0..10_000 {
            let before = (d.ins.len(), d.outs.len());
            if d.read(&b) {
                return Ok((d.kind, d.ins, d.outs));
            }
            if d.asked && before == (d.ins.len(), d.outs.len()) {
                break;
            }
            d.asked = true;
            let from = |n: usize| {
                let n = (n + 1) as u16;
                [20, 2, n as u8, (n >> 8) as u8]
            };
            let items = [&from(d.ins.len())[..], &[5], &VARS, &from(d.outs.len()), &[4], &VARS].concat();
            self.o.int(70).int(stmt as i32).int(0).bytes(&items).int(MAX);
            b = self.call()?.2;
        }
        Err(gds("net_read_err").gds("random").s("incomplete statement description"))
    }
    fn blob_new(&mut self, tx: u32, sub: i16, data: &[u8]) -> Res<u64> {
        let bpb: &[u8] = if sub == 1 { &[1, 1, 1, 1, 2, 1, 1, 4, 1, UTF8, 5, 1, UTF8] } else { &[] };
        self.o.int(57).bytes(bpb).int(tx as i32).hyper(0);
        let (h, id, _) = self.call()?;
        for c in data.chunks(32 << 10) {
            self.o.int(37).int(h as i32).int(c.len() as i32).bytes(c);
            self.call()?;
        }
        self.o.int(39).int(h as i32);
        self.call()?;
        Ok(id)
    }
    fn blob_read(&mut self, tx: u32, id: u64) -> Res<Vec<u8>> {
        self.o.int(56).bytes(&[]).int(tx as i32).hyper(id);
        let h = self.call()?.0;
        let mut v = vec![];
        loop {
            self.o.int(36).int(h as i32).int(65535).int(0);
            let (st, _, d) = self.call()?;
            let mut i = 0;
            while let Some(n) = d.get(i..i + 2) {
                let n = u16::from_le_bytes([n[0], n[1]]) as usize;
                v.extend(d.get(i + 2..i + 2 + n).unwrap_or_default());
                i += 2 + n;
            }
            if st == 2 {
                break;
            }
        }
        self.o.int(39).int(h as i32);
        self.call()?;
        Ok(v)
    }
}
impl Drop for Client {
    fn drop(&mut self) {
        if !self.broken {
            // Espera o servidor soltar o banco, mas não por muito tempo.
            self.r.stop = None;
            let _ = lock(&self.w).s.set_read_timeout(Some(Duration::from_secs(5)));
            self.o.int(21).int(0);
            let _ = self.call();
        }
        let _ = lock(&self.w).s.shutdown(std::net::Shutdown::Both);
    }
}

#[derive(Default)]
struct Described {
    kind: u32,
    ins: Vec<Desc>,
    outs: Vec<Desc>,
    asked: bool,
}
impl Described {
    /// Interpreta um bloco de informações; `false` se ele foi cortado por falta de espaço.
    fn read(&mut self, b: &[u8]) -> bool {
        let (mut i, mut out) = (0, false);
        let (mut seq, mut v) = (0usize, [0i32; 4]);
        while let Some(&t) = b.get(i) {
            i += 1;
            match t {
                1 => return true,
                2 => return false,
                4 | 5 => out = t == 4,
                8 => {
                    let l = if out { &mut self.outs } else { &mut self.ins };
                    if seq == l.len() + 1 {
                        l.push(desc_of(v));
                    }
                }
                _ => {
                    let Some(n) = b.get(i..i + 2).map(|n| u16::from_le_bytes([n[0], n[1]]) as usize) else { return false };
                    let Some(d) = b.get(i + 2..i + 2 + n) else { return false };
                    i += 2 + n;
                    let x = d.iter().rev().fold(0i64, |a, x| a << 8 | *x as i64) as i32;
                    match t {
                        21 => self.kind = x as u32,
                        9 => (seq, v) = (x as usize, [0; 4]),
                        11..=14 => v[t as usize - 11] = x,
                        _ => {}
                    }
                }
            }
        }
        true
    }
}
/// Tipo a partir de SQLTYPE, subtipo, escala e tamanho.
fn desc_of([ty, sub, scale, len]: [i32; 4]) -> Desc {
    let cs = sub as u8;
    let n = || len.max(0) as u32 / charset::bpc(cs).max(1);
    let d = match ty & !1 {
        452 => return Desc::chars(n(), cs),
        448 => return Desc::text(n(), cs),
        500 => Ty::Short,
        496 => Ty::Long,
        580 => Ty::Int64,
        32752 => Ty::Int128,
        482 => Ty::Float,
        480 | 530 => Ty::Double,
        32760 => Ty::Dec16,
        32762 => Ty::Dec34,
        570 => Ty::Date,
        560 => Ty::Time,
        510 => Ty::Timestamp,
        32756 | 32750 => Ty::TimeTz,
        32754 | 32748 => Ty::TimestampTz,
        32764 => Ty::Bool,
        520 => return Desc::new(Ty::Blob(sub as i16)).with_cs(if sub == 1 { scale as u8 } else { 0 }),
        540 | 550 => return Desc::new(Ty::Array(crate::array::ArrayTy::new(Desc::new(Ty::Null), vec![]))),
        _ => Ty::Null,
    };
    Desc { sub: sub as i16, ..Desc::scaled(d, scale as i8) }
}
/// Formato da mensagem para essas colunas.
fn message(d: &[Desc]) -> Vec<u8> {
    let mut b = vec![5, 2, 4, 0];
    b.extend((d.len() as u16 * 2).to_le_bytes());
    for x in d {
        let text = |b: &mut Vec<u8>, t: u8| {
            b.extend([t, x.cs, 0]);
            b.extend((x.byte_len() as u16).to_le_bytes());
        };
        match x.ty {
            Ty::Text(_) | Ty::Null => text(&mut b, 15),
            Ty::Varying(_) => text(&mut b, 38),
            Ty::Short => b.extend([7, x.scale as u8]),
            Ty::Long => b.extend([8, x.scale as u8]),
            Ty::Int64 => b.extend([16, x.scale as u8]),
            Ty::Int128 => b.extend([26, x.scale as u8]),
            Ty::Float => b.push(10),
            Ty::Double => b.push(27),
            Ty::Dec16 => b.push(24),
            Ty::Dec34 => b.push(25),
            Ty::Date => b.push(12),
            Ty::Time => b.push(13),
            Ty::Timestamp => b.push(35),
            Ty::TimeTz => b.push(28),
            Ty::TimestampTz => b.push(29),
            Ty::Bool => b.push(23),
            Ty::Blob(s) => {
                b.push(17);
                b.extend(s.to_le_bytes());
                b.extend([x.cs, 0]);
            }
            Ty::Array(_) => b.extend([9, 0]),
        }
        b.extend([7, 0]);
    }
    b.extend([255, 76]);
    b
}

// ---------------------------------------------------------------- conexões da sessão

/// Cancelamento da sessão que chamou, repassado ao servidor externo.
#[derive(Clone)]
pub struct Stop {
    flag: Arc<AtomicBool>,
    deadline: Option<Instant>,
    /// Por onde pedir o cancelamento; sem ela, a espera só é abandonada.
    wire: Option<Arc<Mutex<Sender>>>,
    asked: Option<Instant>,
}
impl Stop {
    fn of(a: &Att) -> Stop {
        Stop { flag: a.cancel.clone(), deadline: a.deadline.get(), wire: None, asked: None }
    }
    /// Chamado de tempos em tempos durante uma leitura; `false` manda desistir dela.
    pub fn wait(&mut self) -> bool {
        // O outro lado conhece o mesmo prazo e costuma encerrar antes.
        let slack = if self.wire.is_some() { Duration::from_millis(500) } else { Duration::ZERO };
        if !self.flag.load(Ordering::Relaxed) && !self.deadline.is_some_and(|d| Instant::now() >= d + slack) {
            return true;
        }
        match (self.asked, &self.wire) {
            (Some(t), _) => t.elapsed() < CANCEL_WAIT,
            (None, Some(w)) => {
                self.asked = Some(Instant::now());
                let mut o = Out::default();
                o.int(91).int(3);
                lock(w).send(&mut o).is_ok()
            }
            (None, None) => false,
        }
    }
}

pub struct ExtConn {
    key: [String; 4],
    c: Client,
    /// Transação local e a que a acompanha do outro lado.
    txs: Vec<(u64, u32)>,
}
pub type ExtConns = RefCell<Vec<Rc<RefCell<ExtConn>>>>;

/// Destino de uma instrução externa.
pub struct Target<'a> {
    pub source: &'a str,
    pub user: &'a str,
    pub password: &'a str,
    pub role: &'a str,
}
/// Nome do destino nas mensagens.
fn shown(s: &str) -> String {
    if s.contains("::") { s.into() } else { format!("Firebird::{s}") }
}
/// Itens de um erro remoto como o Firebird os mostra: `código : texto`, um por linha.
fn listed(e: &Error) -> String {
    e.lines().into_iter().map(|(c, t)| format!("{c} : {t}\n")).collect()
}
fn conn_err(at: &str, src: &str, e: &Error) -> Error {
    // Neste mesmo banco, com outro usuário, o erro chega como está.
    if src.is_empty() { e.clone() } else { gds("eds_connection").s(at).s(listed(e)).s(src) }
}

impl Att {
    /// Se o destino é a própria conexão, a instrução corre nela.
    pub fn is_here(&self, t: &Target) -> Res<bool> {
        if !t.user.is_empty() || !t.password.is_empty() {
            let u = crate::stmt::ident_case(t.user);
            let local = t.source.is_empty();
            if local && !self.sec.check(&u, t.password) {
                return Err(gds("login"));
            }
            if u != self.login {
                return Ok(false);
            }
        }
        if !t.role.is_empty() && crate::stmt::ident_case(t.role) != *self.role.borrow() {
            return Ok(false);
        }
        Ok(t.source.is_empty() || matches!(place(t.source)?, Place::Local(p) if self.host()?.same(&p, &self.db.path)))
    }
    fn host(&self) -> Res<Arc<Server>> {
        self.server.borrow().upgrade().map_or_else(|| unsupported("external connections without a server"), Ok)
    }
    /// Falha de rede: se foi por cancelamento, é esse o erro.
    fn ext_fail(&self, e: Error) -> Error {
        if e.is("net_read_err") || e.is("cancelled") && self.cancel.load(Ordering::Relaxed) { self.check_cancel().err().unwrap_or(e) } else { e }
    }
    fn ext_open(&self, t: &Target) -> Res<Client> {
        let stop = Stop::of(self);
        let tz = crate::datetime::zone_name(self.tz.get());
        let (mut c, path) = match place(if t.source.is_empty() { self.db.path.to_str().unwrap_or("") } else { t.source })? {
            Place::Net { host, port, path } => (Client::connect(&host, port, &path, t.user, t.password, &stop)?, path),
            Place::Local(path) => {
                let u = crate::stmt::ident_case(t.user);
                if !(u.is_empty() && t.password.is_empty() || self.sec.check(&u, t.password)) {
                    return Err(gds("login"));
                }
                let u = if u.is_empty() { self.login.clone() } else { u };
                let s = self.host()?.inner(&u, &self.client)?;
                let mut c = Client::over(s)?;
                c.timeouts = true;
                (c, path)
            }
        };
        c.r.stop = Some(stop);
        lock(&c.w).s.set_read_timeout(Some(POLL))?;
        c.attach(&path, t.role, &tz)?;
        Ok(c)
    }
    /// Executa em outra conexão. `None` quando a instrução não devolve linhas.
    #[allow(clippy::too_many_arguments)]
    pub fn external(&self, t: &Target, sql: &str, names: Option<&[String]>, excess: &[String], vals: Vec<Value>, tx: (u64, &TxMode), auto: bool) -> Res<Option<RemoteCur>> {
        let shown = if t.source.is_empty() { String::new() } else { shown(t.source) };
        let (text, order) = match names {
            Some(n) => positional(sql, n, excess)?,
            None => (sql.to_string(), (0..vals.len()).collect()),
        };
        let key = [t.source, t.user, t.password, t.role].map(str::to_string);
        self.ext.borrow_mut().retain(|c| !c.borrow().c.broken);
        let found = self.ext.borrow().iter().find(|c| c.borrow().key == key).cloned();
        let conn = match found {
            Some(c) => c,
            None => {
                let local = matches!(place(t.source), Ok(Place::Local(_)));
                // A senha de um usuário deste servidor é conferida aqui mesmo.
                let c = self.ext_open(t).map_err(|e| if local && e.is("login") { e } else { conn_err("attach", &shown, &self.ext_fail(e)) })?;
                let c = Rc::new(RefCell::new(ExtConn { key, c, txs: vec![] }));
                self.ext.borrow_mut().push(c.clone());
                c
            }
        };
        conn.borrow_mut().c.watch(self);
        let r = self.ext_run(&conn, &shown, sql, &text, order, vals, tx, auto);
        if r.is_err() || matches!(r, Ok(None)) {
            self.ext_release();
        }
        r
    }
    #[allow(clippy::too_many_arguments)]
    fn ext_run(&self, conn: &Rc<RefCell<ExtConn>>, shown: &str, sql: &str, text: &str, order: Vec<usize>, vals: Vec<Value>, tx: (u64, &TxMode), auto: bool) -> Res<Option<RemoteCur>> {
        let old = if auto { None } else { conn.borrow().txs.iter().find(|x| x.0 == tx.0).map(|x| x.1) };
        let h = match old {
            Some(h) => h,
            None => {
                let h = conn.borrow_mut().c.begin(tx.1).map_err(|e| conn_err("transaction start", shown, &self.ext_fail(e)))?;
                if !auto {
                    conn.borrow_mut().txs.push((tx.0, h));
                }
                h
            }
        };
        let mut cur = RemoteCur {
            conn: conn.clone(), shown: shown.into(), sql: sql.into(), tx: h, auto, stmt: 0, descs: vec![], blr: vec![], fmt: vec![], rows: VecDeque::new(), more: false, begun: false,
        };
        match cur.start(self, text, order, vals) {
            Ok(()) if cur.descs.is_empty() => {
                cur.close(self, true)?;
                Ok(None)
            }
            Ok(()) => Ok(Some(cur)),
            Err(e) => {
                let _ = cur.close(self, false);
                Err(e)
            }
        }
    }
    /// Encerra o que acompanhava uma transação local nas conexões externas.
    pub fn end_external(&self, tx: u64, commit: bool) -> Res<()> {
        if self.ext.borrow().is_empty() {
            return Ok(());
        }
        let name = |c: &ExtConn| if c.key[0].is_empty() { String::new() } else { shown(&c.key[0]) };
        let mut res = Ok(());
        for c in self.ext.borrow().iter() {
            let mut c = c.borrow_mut();
            c.c.watch(self);
            while let Some(i) = c.txs.iter().position(|x| x.0 == tx) {
                if c.c.broken {
                    // O outro lado já desfez; um commit não pode fingir que deu certo.
                    c.txs.remove(i);
                    if commit && res.is_ok() {
                        res = Err(conn_err("transaction commit", &name(&c), &gds("net_read_err")));
                    }
                    continue;
                }
                let h = c.txs[i].1;
                // Se uma falhar, as demais são desfeitas com a transação local.
                let ok = commit && res.is_ok();
                let r = c.c.end(h, ok);
                if ok && r.is_err() && !c.c.broken {
                    let _ = c.c.end(h, false);
                }
                c.txs.remove(i);
                if let (true, Err(e)) = (ok, r) {
                    res = Err(conn_err("transaction commit", &name(&c), &self.ext_fail(e)));
                }
            }
        }
        self.ext_release();
        res
    }
    /// Fecha as conexões sem transação nem cursor.
    fn ext_release(&self) {
        let idle: Vec<_> = {
            let mut v = self.ext.borrow_mut();
            let (idle, keep) = std::mem::take(&mut *v).into_iter().partition(|c| Rc::strong_count(c) == 1 && c.borrow().txs.is_empty());
            *v = keep;
            idle
        };
        drop(idle);
    }
}

/// Resultado de uma instrução externa.
pub struct RemoteCur {
    conn: Rc<RefCell<ExtConn>>,
    shown: String,
    sql: String,
    tx: u32,
    auto: bool,
    stmt: u32,
    pub descs: Vec<Desc>,
    blr: Vec<u8>,
    fmt: Vec<Fmt>,
    rows: VecDeque<Vec<Value>>,
    more: bool,
    begun: bool,
}
impl RemoteCur {
    fn err(&self, a: &Att, at: &str, e: Error) -> Error {
        let e = a.ext_fail(e);
        if self.shown.is_empty() { e } else { gds("eds_statement").s(at).s(listed(&e)).s(self.sql.trim_end()).s(&self.shown) }
    }
    pub fn singleton(&self, a: &Att) -> Error {
        self.err(a, "isc_dsql_fetch", gds("sing_select_err"))
    }
    fn start(&mut self, a: &Att, sql: &str, order: Vec<usize>, vals: Vec<Value>) -> Res<()> {
        let conn = self.conn.clone();
        let mut g = conn.borrow_mut();
        let c = &mut g.c;
        c.o.int(62).int(0);
        self.stmt = c.call().map_err(|e| self.err(a, "isc_dsql_allocate_statement", e))?.0;
        self.begun = true;
        let at = "isc_dsql_prepare";
        let (kind, ins, outs) = c.prepare(self.stmt, self.tx, sql).map_err(|e| self.err(a, at, e))?;
        if matches!(kind, 9..=11) {
            return Err(self.err(a, at, gds("eds_expl_tran_ctrl")));
        }
        if ins.len() != order.len() {
            return Err(gds("eds_input_prm_mismatch"));
        }
        if ins.iter().chain(&outs).any(Desc::is_array) {
            return unsupported("ARRAY columns in external statements");
        }
        (self.blr, self.descs) = (message(&outs), outs);
        self.fmt = parse_blr(&self.blr).unwrap_or_default();
        let s = Sess { cs: UTF8, ..a.sess() };
        // Os blobs vão antes, porque a mensagem leva só os identificadores.
        let mut body = Out::default();
        if !ins.is_empty() {
            let mut nulls = vec![0u8; ins.len().div_ceil(8)];
            for (i, k) in order.iter().enumerate() {
                nulls[i / 8] |= (vals[*k].is_null() as u8) << (i % 8);
            }
            body.opaque(&nulls);
            for (d, k) in ins.iter().zip(&order) {
                let v = cast(&vals[*k], &if d.is_blob() { d.with_cs(UTF8) } else { *d }, &s)?;
                if let (Ty::Blob(sub), Value::Blob(b)) = (d.ty, &v) {
                    let data = b.data()?.into_owned();
                    let id = c.blob_new(self.tx, sub, &data).map_err(|e| self.err(a, "isc_put_segment", e))?;
                    body.hyper(id);
                } else {
                    put(&mut body, d, &v)?;
                }
            }
        }
        let cursor = matches!(kind, 1 | 12) && !self.descs.is_empty();
        let single = !cursor && !self.descs.is_empty();
        let at = "isc_dsql_execute2";
        let blr = if ins.is_empty() { vec![] } else { message(&ins) };
        c.o.int(if single { 76 } else { 63 }).int(self.stmt as i32).int(self.tx as i32).bytes(&blr).int(0).int(!ins.is_empty() as i32);
        c.o.b.extend(body.b);
        if single {
            c.o.bytes(&self.blr).int(0);
        }
        if c.timeouts {
            let left = a.deadline.get().map_or(0, |d| d.saturating_duration_since(Instant::now()).as_millis().clamp(1, i32::MAX as u128) as i32);
            c.o.int(left);
        }
        if single {
            let r = (|| {
                c.send()?;
                let r = c.op();
                match c.io(r)? {
                    78 => {
                        let r = c.r.int();
                        if c.io(r)? != 0 {
                            let r = read_message(&mut c.r, &self.fmt);
                            let row = c.io(r)?;
                            self.rows.push_back(row);
                        }
                        c.response().map(|_| ())
                    }
                    9 => c.answer().map(|_| ()),
                    _ => {
                        c.broken = true;
                        Err(gds("net_read_err"))
                    }
                }
            })();
            r.map_err(|e| self.err(a, at, e))?;
            self.convert(a, c)?;
        } else {
            c.call().map_err(|e| self.err(a, at, e))?;
        }
        self.more = cursor;
        Ok(())
    }
    /// Passa as linhas recebidas para a forma interna e busca o conteúdo dos blobs.
    fn convert(&mut self, a: &Att, c: &mut Client) -> Res<()> {
        let mut rows = std::mem::take(&mut self.rows);
        for r in &mut rows {
            for (v, d) in r.iter_mut().zip(&self.descs) {
                *v = match (&*v, d.ty) {
                    (Value::Bytes(b), _) if d.cs != charset::OCTETS => {
                        let mut t = charset::decode(d.cs, b).ok_or_else(|| gds("malformed_string"))?;
                        if let Ty::Text(n) = d.ty {
                            // Em UTF-8 o preenchimento vai até o tamanho em bytes.
                            if let Some((i, _)) = t.char_indices().nth(n as usize) {
                                t.truncate(i);
                            }
                        }
                        Value::Str(t.into())
                    }
                    (Value::Int(0, _), Ty::Blob(sub)) => Value::Blob(Blob::make(sub, UTF8, vec![])),
                    (Value::Int(id, _), Ty::Blob(sub)) => {
                        let b = c.blob_read(self.tx, *id as u64).map_err(|e| self.err(a, "isc_get_segment", e))?;
                        Value::Blob(Blob::make(sub, if sub == 1 { UTF8 } else { 0 }, b))
                    }
                    (v, _) => v.clone(),
                };
            }
        }
        for d in &mut self.descs {
            if d.ty == Ty::Blob(1) {
                d.cs = UTF8;
            }
        }
        self.rows = rows;
        Ok(())
    }
    pub fn next(&mut self, a: &Att) -> Res<Option<Vec<Value>>> {
        if self.rows.is_empty() && self.more {
            let conn = self.conn.clone();
            let mut g = conn.borrow_mut();
            let c = &mut g.c;
            c.watch(a);
            c.o.int(65).int(self.stmt as i32).bytes(&self.blr).int(0).int(ROWS_PER_FETCH);
            let r = self.fetch(c);
            // Linhas que chegaram antes de um erro ainda valem, mas o Firebird também para nele.
            r.map_err(|e| self.err(a, "isc_dsql_fetch", e))?;
            self.convert(a, c)?;
        }
        Ok(self.rows.pop_front())
    }
    fn fetch(&mut self, c: &mut Client) -> Res<()> {
        c.send()?;
        loop {
            let r = c.op();
            match c.io(r)? {
                66 => {
                    let r = c.r.int().and_then(|s| Ok((s, c.r.int()?)));
                    let (st, n) = c.io(r)?;
                    if st == 100 {
                        self.more = false;
                        return Ok(());
                    }
                    if n == 0 {
                        return Ok(());
                    }
                    let r = read_message(&mut c.r, &self.fmt);
                    let row = c.io(r)?;
                    self.rows.push_back(row);
                }
                9 => {
                    self.more = false;
                    return c.answer().map(|_| ());
                }
                _ => {
                    c.broken = true;
                    return Err(gds("net_read_err"));
                }
            }
        }
    }
    /// Libera a instrução e, se a transação era só dela, encerra-a.
    pub fn close(&mut self, a: &Att, commit: bool) -> Res<()> {
        let r = self.finish(commit).map_err(|e| conn_err("transaction commit", &self.shown, &a.ext_fail(e)));
        self.more = false;
        r
    }
    fn finish(&mut self, commit: bool) -> Res<()> {
        let Ok(mut g) = self.conn.try_borrow_mut() else { return Ok(()) };
        let c = &mut g.c;
        if std::mem::take(&mut self.begun) && !c.broken {
            c.o.int(67).int(self.stmt as i32).int(2);
            let _ = c.call();
        }
        if std::mem::take(&mut self.auto) && !c.broken {
            c.end(self.tx, commit)?;
        }
        Ok(())
    }
}
impl Drop for RemoteCur {
    fn drop(&mut self) {
        let _ = self.finish(!std::thread::panicking());
    }
}

/// Codifica um valor não nulo, ou nada se for nulo.
fn put(o: &mut Out, d: &Desc, v: &Value) -> Res<()> {
    match (d.ty, v) {
        (_, Value::Null) => {}
        (Ty::Text(_) | Ty::Varying(_) | Ty::Null, v) => {
            let mut b = match v {
                Value::Bytes(b) => b.to_vec(),
                Value::Str(s) => charset::encode(d.cs, s).unwrap_or_else(|| s.as_bytes().to_vec()),
                _ => return Err(gds("eds_input_prm_mismatch")),
            };
            let max = d.byte_len() as usize;
            if b.len() > max && !b[max..].iter().all(|c| *c == b' ') {
                return Err(truncation(max, b.len()));
            }
            b.truncate(max);
            if matches!(d.ty, Ty::Varying(_)) {
                o.bytes(&b);
            } else {
                b.resize(max, if d.cs == charset::OCTETS { 0 } else { b' ' });
                o.opaque(&b);
            }
        }
        (Ty::Short | Ty::Long, Value::Int(v, _)) => {
            o.int(*v as i32);
        }
        (Ty::Int64, Value::Int(v, _)) => {
            o.hyper(*v as i64 as u64);
        }
        (Ty::Int128, Value::Int(v, _)) => {
            o.hyper((v >> 64) as u64).hyper(*v as u64);
        }
        (Ty::Float, Value::Double(v)) => {
            o.int((*v as f32).to_bits() as i32);
        }
        (Ty::Double, Value::Double(v)) => {
            o.hyper(v.to_bits());
        }
        (Ty::Dec16, Value::Dec(v)) => {
            o.opaque(&v.encode(8));
        }
        (Ty::Dec34, Value::Dec(v)) => {
            o.opaque(&v.encode(16));
        }
        (Ty::Date, Value::Date(v)) => {
            o.int(*v);
        }
        (Ty::Time, Value::Time(v)) => {
            o.int(*v as i32);
        }
        (Ty::Timestamp, Value::Ts(d, t)) => {
            o.int(*d).int(*t as i32);
        }
        (Ty::TimeTz, Value::TimeTz(t, z)) => {
            o.int(*t as i32).int(*z as i16 as i32);
        }
        (Ty::TimestampTz, Value::TsTz(d, t, z)) => {
            o.int(*d).int(*t as i32).int(*z as i16 as i32);
        }
        (Ty::Bool, Value::Bool(b)) => {
            o.opaque(&[*b as u8]);
        }
        _ => return Err(gds("eds_input_prm_mismatch")),
    }
    Ok(())
}

/// Troca `:nome` por `?` e diz qual valor vai em cada posição.
pub fn positional(sql: &str, names: &[String], excess: &[String]) -> Res<(String, Vec<usize>)> {
    let c: Vec<char> = sql.chars().collect();
    let (mut out, mut order, mut i) = (String::with_capacity(sql.len()), vec![], 0);
    let word = |i: usize| c[i..].iter().take_while(|x| x.is_ascii_alphanumeric() || matches!(x, '_' | '$')).collect::<String>();
    let mut words: Vec<String> = vec![];
    let mut missing = None;
    let mut depth = 0;
    let mut code = false;
    while i < c.len() {
        let next = c.get(i + 1).copied();
        let start = i;
        match c[i] {
            q @ ('\'' | '"') => {
                i += 1;
                while i < c.len() && c[i] != q {
                    i += 1;
                }
                i += 1;
            }
            '-' if next == Some('-') => {
                while i < c.len() && c[i] != '\n' {
                    i += 1;
                }
            }
            '/' if next == Some('*') => {
                i += 2;
                while i < c.len() && !(c[i] == '*' && c.get(i + 1) == Some(&'/')) {
                    i += 1;
                }
                if i >= c.len() {
                    return Err(gds("eds_preprocess").gds("eds_unclosed_comment").s(c[start..].iter().take(32).collect::<String>()));
                }
                i += 2;
            }
            ':' if !code && next != Some('=') => {
                let n = word(i + 1).to_uppercase();
                let len = n.len() + 1;
                if n.is_empty() || n.starts_with(|x: char| x.is_ascii_digit()) {
                    return Err(gds("eds_preprocess").gds("eds_prm_name_expected"));
                }
                let k = names.iter().position(|x| *x == n);
                if k.is_none() && missing.is_none() {
                    missing = Some(n);
                }
                order.push(k);
                out.push('?');
                i += len;
                continue;
            }
            x if x.is_ascii_alphabetic() => {
                let w = word(i);
                i += w.len();
                // O corpo de um EXECUTE BLOCK tem as próprias variáveis.
                if words.len() < 2 {
                    words.push(w.to_uppercase());
                } else if words[0] == "EXECUTE" && words[1] == "BLOCK" && depth == 0 && w.eq_ignore_ascii_case("AS") {
                    code = true;
                }
            }
            x if x.is_ascii_digit() => i += word(i).len(),
            x => {
                depth += (x == '(') as i32 - (x == ')') as i32;
                i += 1;
            }
        }
        out.extend(&c[start..i.min(c.len())]);
    }
    if let Some(n) = names.iter().enumerate().find(|(k, n)| !order.contains(&Some(*k)) && !excess.contains(n)) {
        return Err(gds("eds_input_prm_not_used").s(n.1));
    }
    if let Some(n) = missing {
        return Err(gds("eds_input_prm_not_set").s(n));
    }
    Ok((out, order.into_iter().flatten().collect()))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn places() {
        let net = |h: &str, port, p: &str| Place::Net { host: h.into(), port, path: p.into() };
        for (s, w) in [
            ("srv:/a/b.fdb", net("srv", 3050, "/a/b.fdb")), ("srv/3051:C:\\x.fdb", net("srv", 3051, "C:\\x.fdb")), ("Firebird::srv:apelido", net("srv", 3050, "apelido")),
            ("[::1]/3052:x", net("::1", 3052, "x")), ("inet://srv:99//a/b", net("srv", 99, "/a/b")), ("inet://[::1]:5/x", net("::1", 5, "x")), ("inet:///x", net("localhost", 3050, "x")),
            ("/a/b:c.fdb", Place::Local("/a/b:c.fdb".into())), ("C:\\x.fdb", Place::Local("C:\\x.fdb".into())), ("x.fdb", Place::Local("x.fdb".into())),
        ] {
            assert_eq!(place(s).unwrap(), w, "{s}");
        }
        assert!(place("Outro::x").unwrap_err().is("eds_provider_not_found") && place("srv/abc:x").is_err() && place("[::1").is_err());
    }
    #[test]
    fn params() {
        let n = |s: &str| s.split(',').filter(|x| !x.is_empty()).map(str::to_string).collect::<Vec<_>>();
        let ok = |sql, names, out: &str, o: &[usize]| assert_eq!(positional(sql, &n(names), &[]).unwrap(), (out.to_string(), o.to_vec()));
        ok("select :b, ':x', :A /* :c */ from t where x=:B -- :d", "A,B", "select ?, ':x', ? /* :c */ from t where x=? -- :d", &[1, 0, 1]);
        ok("execute block (a int = :x) returns (y int) as begin y = :a; end", "X", "execute block (a int = ?) returns (y int) as begin y = :a; end", &[0]);
        ok("select cast(:x as int) from t", "X", "select cast(? as int) from t", &[0]);
        for (s, m) in [("a :b", "eds_input_prm_not_used"), ("a :a :b", "eds_input_prm_not_set"), ("a : b", "eds_prm_name_expected"), ("a :\"A\"", "eds_prm_name_expected"), ("a /* b", "eds_unclosed_comment"), ("a", "eds_input_prm_not_used")] {
            assert!(positional(s, &n("A"), &[]).unwrap_err().is(m), "{s}");
        }
        assert!(positional("a", &n("A"), &n("A")).is_ok());
    }
}
