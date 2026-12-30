//! Servidor: aceita conexões, autentica e atende os pacotes do protocolo.

use crate::ast::{Isolation, Session, Stmt, TxOpts};
use crate::charset;
use crate::datetime as dt;
use crate::error::*;
use crate::mapping::Mapped;
use crate::exec::{make_key, Att, Client};
use crate::plan::OutCol;
use crate::sec::Security;
use crate::srp;
use crate::stmt::*;
use crate::store::*;
use crate::value::*;
use crate::wire::*;
use std::collections::{HashMap, VecDeque};
use std::io;
use std::net::{IpAddr, TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering as AO};
use std::sync::{mpsc, Arc, Mutex, MutexGuard};
use std::time::Duration;

pub const VERSION: &str = "LI-V5.0.5.0 Firebird 5.0";
const MAX_PROTO: u16 = 18;
/// Pilha das conexões: rotinas recursivas e expressões profundas usam recursão nativa.
const STACK: usize = 512 << 20;
const MAX_CONNECTIONS: usize = 1000;

pub struct Config {
    pub data_dir: PathBuf,
    /// Confina os bancos ao diretório de dados.
    pub restrict: bool,
    /// Diretórios onde tabelas externas podem ter arquivos, já resolvidos. Vazio as desativa.
    pub external: Vec<PathBuf>,
    pub sync: bool,
    /// Recusa clientes que não cifram a conexão.
    pub require_crypt: bool,
    /// Mostra em stderr cada pacote recebido.
    pub trace: bool,
}

struct Open {
    /// Impede que outro processo abra o mesmo banco.
    _lock: std::fs::File,
    db: Arc<Db>,
    atts: usize,
}

pub struct Server {
    pub cfg: Config,
    pub sec: Arc<Security>,
    dbs: Mutex<HashMap<PathBuf, Open>>,
    conns: AtomicUsize,
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}
impl Server {
    pub fn new(cfg: Config, sec: Security) -> Arc<Server> {
        Arc::new(Server { cfg, sec: Arc::new(sec), dbs: Mutex::default(), conns: AtomicUsize::new(0) })
    }
    pub fn serve(self: &Arc<Server>, l: TcpListener) {
        for s in l.incoming() {
            let s = match s {
                Ok(s) => s,
                Err(e) => {
                    eprintln!("accept: {e}");
                    std::thread::sleep(Duration::from_millis(100));
                    continue;
                }
            };
            if self.conns.load(AO::Relaxed) >= MAX_CONNECTIONS {
                continue;
            }
            let me = self.clone();
            self.conns.fetch_add(1, AO::Relaxed);
            let r = std::thread::Builder::new().name("connection".into()).stack_size(STACK).spawn(move || {
                let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| handle(&me, s)));
                me.conns.fetch_sub(1, AO::Relaxed);
                if let Ok(Err(e)) = r {
                    if !matches!(e.kind(), io::ErrorKind::UnexpectedEof | io::ErrorKind::ConnectionReset | io::ErrorKind::BrokenPipe) {
                        eprintln!("connection: {e}");
                    }
                }
            });
            if r.is_err() {
                self.conns.fetch_sub(1, AO::Relaxed);
            }
        }
    }
    /// Conexão deste servidor consigo mesmo, já autenticada como `user`.
    pub fn inner(self: &Arc<Server>, user: &str, from: &Client) -> io::Result<TcpStream> {
        if self.conns.load(AO::Relaxed) >= MAX_CONNECTIONS {
            return Err(io::Error::other("too many connections"));
        }
        let l = TcpListener::bind(("127.0.0.1", 0))?;
        let a = TcpStream::connect(l.local_addr()?)?;
        // Só serve o par criado aqui: outro processo pode ter chegado antes à porta.
        let b = loop {
            let (b, peer) = l.accept()?;
            if peer == a.local_addr()? {
                break b;
            }
        };
        let (me, login) = (self.clone(), Login { user: user.into(), method: "Srp256".into(), proto: 16, client: from.clone() });
        self.conns.fetch_add(1, AO::Relaxed);
        let r = std::thread::Builder::new().name("external".into()).stack_size(STACK).spawn(move || {
            let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| -> io::Result<()> {
                b.set_nodelay(true)?;
                let mut r = In::new(b.try_clone()?);
                r.limit = 512 << 20;
                serve_client(&me, login, r, Sender { s: b.try_clone()?, cipher: None, deflate: None }, b)
            }));
            me.conns.fetch_sub(1, AO::Relaxed);
        });
        if let Err(e) = r {
            self.conns.fetch_sub(1, AO::Relaxed);
            return Err(e);
        }
        Ok(a)
    }
    /// O nome se refere a esse arquivo?
    pub fn same(&self, name: &str, path: &Path) -> bool {
        self.path(name).is_ok_and(|p| p == path)
    }
    /// Grava instantâneos de todos os bancos abertos.
    pub fn shutdown(&self) {
        for o in lock(&self.dbs).values() {
            if let Err(e) = o.db.close() {
                eprintln!("{}: {}", o.db.path.display(), e.message());
            }
        }
    }

    fn path(&self, name: &str) -> Res<PathBuf> {
        let deny = || gds("no_priv").s("ACCESS").s("DATABASE").s(name);
        if name.is_empty() || name.contains('\0') {
            return Err(gds("unavailable"));
        }
        let p = self.cfg.data_dir.join(name);
        // Resolve o diretório, para que nomes diferentes do mesmo arquivo coincidam.
        let dir = p.parent().and_then(|d| d.canonicalize().ok());
        let full = match (dir, p.file_name()) {
            (Some(d), Some(f)) => d.join(f),
            _ => p,
        };
        let full = full.canonicalize().unwrap_or(full);
        if self.cfg.restrict {
            let root = self.cfg.data_dir.canonicalize().map_err(|_| deny())?;
            if !full.starts_with(root) {
                return Err(deny());
            }
        }
        Ok(full)
    }
    fn open(&self, name: &str) -> Res<Arc<Db>> {
        let p = self.path(name)?;
        let mut m = lock(&self.dbs);
        if let Some(o) = m.get_mut(&p) {
            o.atts += 1;
            return Ok(o.db.clone());
        }
        if !p.exists() {
            return Err(gds("io_error").s("open").s(name).gds("io_open_err").gds("random").s("No such file or directory"));
        }
        let lock = own(&p)?;
        let db = Db::open(&p, self.cfg.sync, make_key)?;
        m.insert(p, Open { db: db.clone(), atts: 1, _lock: lock });
        Ok(db)
    }
    fn create(&self, name: &str, cs: u8, owner: &str, overwrite: bool) -> Res<Arc<Db>> {
        let p = self.path(name)?;
        let mut m = lock(&self.dbs);
        if p.exists() {
            if !overwrite {
                return Err(gds("io_error").s("open O_CREAT").s(name).gds("io_create_err").gds("random").s("File exists"));
            }
            if m.get(&p).is_some_and(|o| o.atts > 0) {
                return Err(gds("obj_in_use").s(name));
            }
            if !is_ours(&p) {
                return Err(gds("bad_db_format").s(name));
            }
        }
        m.remove(&p);
        let lock = own(&p)?;
        let db = Db::create(&p, cs, owner, self.cfg.sync)?;
        m.insert(p, Open { db: db.clone(), atts: 1, _lock: lock });
        Ok(db)
    }
    /// Cria um banco a partir de uma cópia feita pelo serviço de backup ou de um `.fbk` do Firebird.
    /// Neste caso `owner` será o dono, e as mensagens da conversão vêm junto.
    pub fn restore(&self, from: &str, to: &str, o: &RestoreOpts, owner: &str) -> Res<(Arc<Db>, String)> {
        let (src, dst) = (self.path(from)?, self.path(to)?);
        std::fs::File::open(&src).map_err(|e| gds("io_error").s("open").s(from).gds("io_open_err").gds("random").s(e.to_string()))?;
        let fbk = crate::fbk::is_backup(&src);
        if !fbk && !is_ours(&src) {
            return Err(gds("random").s(format!("{from} is not an RSQL or Firebird backup")));
        }
        if src == dst {
            return Err(gds("obj_in_use").s(to));
        }
        let free = |m: &HashMap<PathBuf, Open>| -> Res<()> {
            if !dst.exists() {
                return Ok(());
            }
            if !o.replace {
                return Err(gds("random").s(format!("database {to} already exists.  To replace it, use the -REP switch")));
            }
            if m.get(&dst).is_some_and(|o| o.atts > 0) {
                return Err(gds("obj_in_use").s(to));
            }
            if is_ours(&dst) { Ok(()) } else { Err(gds("bad_db_format").s(to)) }
        };
        free(&lock(&self.dbs))?;
        // O banco é montado à parte, para que uma cópia ruim não destrua o atual.
        let mut tmp = dst.clone().into_os_string();
        tmp.push(".restore");
        let tmp = PathBuf::from(tmp);
        let _own = own(&tmp)?;
        let clean = || {
            Db::remove_logs(&tmp);
            let _ = std::fs::remove_file(&tmp);
            let _ = std::fs::remove_file(lock_path(&tmp));
        };
        clean();
        let made = if fbk { self.convert(&src, &tmp, o, owner) } else { copy(&src, &tmp).map(|()| String::new()) };
        let log = made.inspect_err(|_| clean())?;
        {
            let mut m = lock(&self.dbs);
            free(&m).inspect_err(|_| clean())?;
            m.remove(&dst);
            Db::remove_logs(&dst);
            std::fs::rename(&tmp, &dst)?;
        }
        clean();
        Ok((self.open(to)?, log))
    }
    /// Grava uma cópia `.fbk` para o Firebird, com o script que a completa ao lado, se for preciso
    /// ou pedido.
    pub fn export(&self, from: &str, to: &str, meta_only: bool, script: bool, user: &str) -> Res<String> {
        let p = self.path(to)?;
        let s = crate::fbkout::script_path(&p);
        if p.exists() && !is_ours(&p) && !crate::fbk::is_backup(&p) {
            return Err(gds("random").s(format!("{to} exists and is not an RSQL or Firebird backup")));
        }
        // Só se sobrescreve o script se a cópia ao lado também é uma, isto é, se veio daqui.
        if s.exists() && !p.exists() {
            return Err(gds("random").s(format!("{} already exists", s.display())));
        }
        let db = self.open(from)?;
        let r = if db.path == p {
            Err(gds("random").s("cannot back up a database onto itself"))
        } else if lock(&self.dbs).contains_key(&p) {
            Err(gds("obj_in_use").s(to))
        } else {
            let a = Att::new(db.clone(), user, "", charset::UTF8, Client::default(), self.sec.clone());
            crate::fbkout::backup(&a, &p, meta_only, script)
        };
        self.release(&db);
        r
    }
    fn convert(&self, src: &Path, tmp: &Path, o: &RestoreOpts, owner: &str) -> Res<String> {
        // Se cair no meio, o arquivo incompleto é descartado; não é preciso esperar o disco a cada commit.
        let db = Db::create(tmp, charset::NONE, owner, false)?;
        let a = Att::new(db.clone(), owner, "", charset::UTF8, Client::default(), self.sec.clone());
        let r = crate::fbk::restore(&a, src, o.meta_only, o.idle_indexes);
        let r = r.and_then(|(log, _)| db.checkpoint().map(|()| log));
        db.shutdown();
        let log = r?;
        std::fs::File::open(tmp)?.sync_all()?;
        Ok(log)
    }
    fn release(&self, db: &Arc<Db>) {
        let mut m = lock(&self.dbs);
        let Some(o) = m.get_mut(&db.path) else { return };
        o.atts -= 1;
        if o.atts == 0 && !db.closed.load(AO::Acquire) {
            if let Err(e) = db.close() {
                eprintln!("{}: {}", db.path.display(), e.message());
            }
            // Sem conexões, solta o arquivo, que pode então ser copiado ou trocado por fora.
            db.shutdown();
            m.remove(&db.path);
        }
    }
    fn drop_db(&self, db: &Arc<Db>) -> Res<()> {
        let mut m = lock(&self.dbs);
        if m.get(&db.path).is_some_and(|o| o.atts > 1) {
            return Err(gds("no_meta_update").gds("obj_in_use").s(db.path.display().to_string()));
        }
        db.drop_files()?;
        m.remove(&db.path);
        let _ = std::fs::remove_file(lock_path(&db.path));
        Ok(())
    }
}
#[derive(Default)]
pub struct RestoreOpts {
    pub replace: bool,
    pub meta_only: bool,
    pub idle_indexes: bool,
}
/// Copia um backup do RSQL e confere se abre.
fn copy(src: &Path, tmp: &Path) -> Res<()> {
    std::fs::copy(src, tmp)?;
    let r = Db::open(tmp, false, make_key).map(|db| db.shutdown());
    // Uma cópia no formato antigo é convertida, e o original dela não interessa.
    let mut old = tmp.to_path_buf().into_os_string();
    old.push(".v1");
    let _ = std::fs::remove_file(old);
    r
}
fn lock_path(p: &Path) -> PathBuf {
    let mut s = p.as_os_str().to_owned();
    s.push(".lock");
    s.into()
}
/// Bloqueio exclusivo do banco para este processo; some sozinho se o processo morrer.
fn own(p: &Path) -> Res<std::fs::File> {
    let f = std::fs::File::create(lock_path(p))?;
    f.try_lock().map_err(|_| gds("obj_in_use").s(p.display().to_string()))?;
    Ok(f)
}
/// Saída detalhada do gbak, tabela a tabela.
fn report(verb: &str, c: &crate::catalog::Catalog) -> String {
    let mut o = String::new();
    for d in c.domains.keys() {
        o += &format!("gbak:    {verb} domain {d}\n");
    }
    for r in c.relations.values() {
        o += &format!("gbak:    {verb} {} {}\n", if r.view.is_some() { "view" } else { "table" }, r.name);
    }
    for i in c.indexes.keys() {
        o += &format!("gbak:    {verb} index {i}\n");
    }
    for p in c.procedures.keys() {
        o += &format!("gbak:    {verb} stored procedure {p}\n");
    }
    for p in c.triggers.keys() {
        o += &format!("gbak:    {verb} trigger {p}\n");
    }
    o
}
/// Só sobrescreve arquivos que sejam bancos RSQL.
fn is_ours(p: &Path) -> bool {
    crate::disk::format_of(p).is_some()
}

// ---------------------------------------------------------------- autenticação

/// Itens etiquetados com um byte de tamanho.
fn clumps(b: &[u8], wide: bool) -> Vec<(u8, Vec<u8>)> {
    let mut v = vec![];
    let mut i = 0;
    while i < b.len() {
        let t = b[i];
        let (n, h) = if wide {
            let Some(l) = b.get(i + 1..i + 5) else { break };
            (u32::from_le_bytes([l[0], l[1], l[2], l[3]]) as usize, 5)
        } else {
            let Some(l) = b.get(i + 1) else { break };
            (*l as usize, 2)
        };
        let Some(d) = b.get(i + h..i + h + n) else { break };
        v.push((t, d.to_vec()));
        i += h + n;
    }
    v
}
/// Opção de backup interna: grava no formato do Firebird.
const TO_FIREBIRD: u32 = 1 << 31;
/// `-old_descriptions`: o que precisa de compilação vai todo no script.
const AS_SCRIPT: u32 = 0x10;
/// Traduz a linha de comando do gbak para os itens do serviço: arquivo 5, banco 106, opções 108.
fn gbak_line(b: &[u8]) -> Res<Vec<(u8, Vec<u8>)>> {
    // Argumentos entre bytes 0xFF, separados por espaços.
    let args: Vec<String> = b.split(|c| *c == 0xFF).map(|a| String::from_utf8_lossy(a).to_string()).filter(|a| !a.trim().is_empty()).collect();
    let is = |a: &str, full: &str, min: usize| a.len() >= min && full.starts_with(a);
    let (mut files, mut flags, mut restore) = (vec![], 0u32, false);
    let mut it = args.into_iter().peekable();
    while let Some(a) = it.next() {
        let Some(s) = a.strip_prefix('-').map(str::to_ascii_lowercase) else {
            files.push(a);
            continue;
        };
        match s.as_str() {
            s if is(s, "replace_database", 3) => (flags, restore) = (flags | 0x1000, true),
            s if is(s, "recreate_database", 1) => {
                restore = true;
                if it.next_if(|n| is(&n.to_ascii_lowercase(), "overwrite", 1)).is_some() {
                    flags |= 0x1000;
                }
            }
            s if is(s, "create_database", 1) => restore = true,
            s if is(s, "metadata", 1) => flags |= 4,
            // É o padrão do gbak; pedido por escrito, quer dizer uma cópia para o Firebird.
            s if is(s, "transportable", 1) => flags |= TO_FIREBIRD,
            s if is(s, "old_descriptions", 2) => flags |= AS_SCRIPT,
            s if is(s, "inactive", 1) => flags |= 0x100,
            s if is(s, "skip_data", 2) || is(s, "include_data", 3) => return Err(gds("wish_list").gds("random").s(format!("gbak {a}"))),
            // As demais opções com valor não mudam nada aqui.
            s if is(s, "page_size", 1) || is(s, "buffers", 2) || is(s, "fix_fss_data", 9) || is(s, "fix_fss_metadata", 9) || is(s, "parallel", 3) || is(s, "mode", 2)
                || is(s, "factor", 2) || is(s, "statistics", 2) || is(s, "y", 1) || is(s, "role", 2) || is(s, "replica", 4) => {
                it.next();
            }
            _ => {}
        }
    }
    let [from, to] = &files[..] else { return Err(gds("random").s("gbak with one input and one output file is expected")) };
    let (file, db) = if restore { (from, to) } else { (to, from) };
    if matches!(file.as_str(), "stdin" | "stdout") {
        return Err(gds("wish_list").gds("random").s(format!("gbak with {file}")));
    }
    Ok(vec![(5, file.clone().into_bytes()), (106, db.clone().into_bytes()), (108, flags.to_le_bytes().to_vec())])
}
fn lossy(b: &[u8]) -> String {
    String::from_utf8_lossy(b).trim_end_matches('\0').to_string()
}

fn put_status(o: &mut Out, r: Option<&Error>) {
    match r {
        None => {
            o.int(1).int(0).int(0);
        }
        Some(e) => {
            for a in &e.0.args {
                match a {
                    Arg::Gds(c) => o.int(1).int(*c as i32),
                    Arg::Num(n) => o.int(4).int(*n),
                    Arg::Str(s) => o.int(2).bytes(s.as_bytes()),
                };
            }
            o.int(0);
        }
    }
}
fn put_response(o: &mut Out, handle: u32, id: u64, data: &[u8], e: Option<&Error>) {
    o.int(9).int(handle as i32).hyper(id).bytes(data);
    put_status(o, e);
}

struct Login {
    user: String,
    /// Plugin de autenticação usado.
    method: String,
    proto: u16,
    client: Client,
}

fn handle(srv: &Arc<Server>, s: TcpStream) -> io::Result<()> {
    let _ = s.set_nodelay(true);
    let peer = s.peer_addr()?;
    s.set_read_timeout(Some(Duration::from_secs(60)))?;
    let mut r = In::new(s.try_clone()?);
    let mut w = Sender { s: s.try_clone()?, cipher: None, deflate: None };
    let Some(l) = authenticate(srv, &mut r, &mut w, peer.ip())? else { return Ok(()) };
    s.set_read_timeout(None)?;
    r.limit = 512 << 20;
    serve_client(srv, l, r, w, s)
}

fn authenticate(srv: &Server, r: &mut In, w: &mut Sender, ip: IpAddr) -> io::Result<Option<Login>> {
    let mut o = Out::default();
    if r.int()? != 1 {
        return Ok(None);
    }
    r.int()?;
    r.int()?;
    r.int()?;
    r.bytes()?;
    let n = r.uint()?.min(64);
    let id = clumps(&r.bytes()?, false);
    let mut best: Option<(u16, i32, i32)> = None;
    for _ in 0..n {
        let v = r.uint()?;
        r.int()?;
        r.int()?;
        let max = r.int()?;
        r.int()?;
        let p = (v & 0x7FFF) as u16;
        if v & 0x8000 != 0 && (13..=MAX_PROTO).contains(&p) && best.is_none_or(|(b, ..)| p > b) {
            best = Some((p, (max & 0xFF).min(5), max & 0x100));
        }
    }
    let Some((proto, kind, zip)) = best else {
        o.int(4);
        w.send(&mut o)?;
        return Ok(None);
    };
    let get = |t: u8| id.iter().find(|(k, _)| *k == t).map(|(_, v)| lossy(v)).unwrap_or_default();
    let mut parts: Vec<_> = id.iter().filter(|(k, v)| *k == 7 && !v.is_empty()).collect();
    parts.sort_by_key(|(_, v)| v[0]);
    let first: Vec<u8> = parts.iter().flat_map(|(_, v)| v[1..].iter().copied()).collect();
    let raw_user = get(9);
    let user = ident_case(&raw_user);
    let list = get(10);
    let known = |n: &str| srp::PLUGINS.iter().find(|p| p.eq_ignore_ascii_case(n)).copied();
    let sent = get(8);
    let (mut plugin, mut key) = match known(&sent) {
        Some(p) => (Some(p), lossy(&first)),
        None => (list.split([' ', ',', ';']).find_map(known), String::new()),
    };
    // Um usuário inexistente recebe um desafio plausível, para não revelar que não existe.
    let u = srv.sec.get(&user).filter(|u| u.active);
    let (salt, ver) = match &u {
        Some(u) => (u.salt.clone(), u.verifier.clone()),
        None => {
            let salt = crate::lexer::hex(&srp::random(32));
            let v = srp::verifier(&user, &salt, &salt);
            (salt, v)
        }
    };
    let side = srp::Server::new(&user, &salt, &ver);
    let accept = |o: &mut Out, data: &[u8], plugin: &str| {
        o.int(98).int((0x8000 | proto) as i16 as i32).int(1).int(kind | zip).bytes(data).bytes(plugin.as_bytes()).int(0).bytes(b"");
    };
    let mut challenged = !key.is_empty();
    let data = if challenged { side.challenge() } else { vec![] };
    accept(&mut o, &data, plugin.unwrap_or("Srp256"));
    w.send(&mut o)?;
    if zip != 0 {
        r.compress();
        w.compress();
    }

    let iv = srp::random(24);
    let mut session = None;
    let mut client = Client { address: ip.to_string(), host: get(4), os_user: get(1), compressed: zip != 0, ..Default::default() };
    let fail = gds("login");
    let mut tries = 0;
    let user_ok = loop {
        let op = r.int()?;
        match op {
            71 => {}
            92 => {
                let data = lossy(&r.bytes()?);
                let name = r.text()?;
                r.bytes()?;
                r.bytes()?;
                tries += 1;
                if tries > 8 {
                    return Ok(None);
                }
                let p = known(name.trim());
                if p.is_none() || data.is_empty() {
                    put_response(&mut o, 0, 0, b"", Some(&fail));
                    w.send(&mut o)?;
                    continue;
                }
                if !challenged || p != plugin {
                    plugin = p;
                    key = data;
                    challenged = true;
                    o.int(92).bytes(&side.challenge()).bytes(name.trim().as_bytes()).bytes(b"").bytes(b"");
                    w.send(&mut o)?;
                    continue;
                }
                let k = side.verify(plugin.unwrap_or(""), &key, &data).filter(|_| u.is_some());
                std::thread::sleep(srv.sec.attempt(&user, k.is_some()));
                match k {
                    Some(k) => {
                        session = Some(k);
                        let mut keys = vec![];
                        let mut put = |t: u8, v: &[u8]| {
                            keys.push(t);
                            keys.push(v.len() as u8);
                            keys.extend_from_slice(v);
                        };
                        put(0, b"Symmetric");
                        put(1, b"ChaCha64 ChaCha Arc4");
                        put(3, &[b"ChaCha64\0", &iv[16..]].concat());
                        put(3, &[b"ChaCha\0", &iv[..12], &[0; 4]].concat());
                        put_response(&mut o, 0, 0, &keys, None);
                    }
                    None => {
                        challenged = false;
                        put_response(&mut o, 0, 0, b"", Some(&fail));
                    }
                }
                w.send(&mut o)?;
            }
            96 => {
                let p = r.text()?;
                r.bytes()?;
                let v: &[u8] = if p == "ChaCha64" { &iv[16..] } else { &[&iv[..12], &[0u8; 4][..]].concat() };
                let c = session.as_ref().and_then(|k| Some((Cipher::new(&p, k, v)?, Cipher::new(&p, k, v)?)));
                match c {
                    Some((a, b)) => {
                        r.encrypt(a);
                        w.cipher = Some(b);
                        client.crypt = p;
                        put_response(&mut o, 0, 0, b"", None);
                    }
                    None => put_response(&mut o, 0, 0, b"", Some(&gds("wirecrypt_plugin").s(p))),
                }
                w.send(&mut o)?;
            }
            19 | 20 | 82 => {
                r.unread(op);
                break session.is_some();
            }
            _ => return Ok(None),
        }
    };
    if !user_ok {
        put_response(&mut o, 0, 0, b"", Some(&fail));
        w.send(&mut o)?;
        return Ok(None);
    }
    if srv.cfg.require_crypt && w.cipher.is_none() {
        put_response(&mut o, 0, 0, b"", Some(&gds("wirecrypt_incompatible")));
        w.send(&mut o)?;
        return Ok(None);
    }
    Ok(Some(Login { user, method: plugin.unwrap_or("Srp256").into(), proto, client }))
}

// ---------------------------------------------------------------- conexão

struct StmtH {
    p: Option<Arc<Prepared>>,
    cur: Option<Cursor>,
    out: Vec<Fmt>,
    name: Option<String>,
    counts: crate::dml::Counts,
    /// Linhas de um cursor rolável e a posição corrente (1 = primeira).
    scroll: Option<(Vec<Vec<Value>>, usize)>,
    batch: Option<Batch>,
    mon: u64,
    timeout: u32,
}
struct Batch {
    fmt: Vec<Fmt>,
    rows: Vec<Vec<Value>>,
    multi: bool,
    counts: bool,
    detailed: usize,
}
struct BlobH {
    data: Vec<u8>,
    pos: usize,
    /// Fim de cada segmento, na leitura de blobs criados por segmentos.
    write: bool,
    id: u64,
    sub: i16,
    cs: u8,
}
struct TxH {
    tx: Arc<Tx>,
    auto: bool,
}

struct Conn {
    srv: Arc<Server>,
    att: Option<Att>,
    login: Login,
    w: Arc<Mutex<Sender>>,
    sock: TcpStream,
    o: Out,
    next: u32,
    last_stmt: u32,
    last_blob: u32,
    txs: HashMap<u32, TxH>,
    stmts: HashMap<u32, StmtH>,
    blobs: HashMap<u32, BlobH>,
    /// Blobs conhecidos pelo cliente, por identificador.
    ids: HashMap<u64, Arc<Blob>>,
    aux: Arc<Mutex<Option<TcpStream>>>,
    svc: VecDeque<u8>,
    /// Linha de comando do utilitário que abriu o serviço.
    line: Vec<u8>,
    /// Requisições BLR compiladas e o que cada uma ainda tem a entregar.
    requests: HashMap<u32, (crate::blr::Request, Arc<Prepared>, u32, Option<Cursor>)>,
    formats: crate::wire::Requests,
}

fn serve_client(srv: &Arc<Server>, login: Login, r: In, w: Sender, sock: TcpStream) -> io::Result<()> {
    let proto = login.proto;
    let (tx, rx) = mpsc::sync_channel::<io::Result<Packet>>(64);
    // A leitura fica em outra linha para que op_cancel alcance uma instrução em curso.
    let cancel: Arc<Mutex<Option<Arc<AtomicBool>>>> = Arc::default();
    let queued = Arc::new(AtomicUsize::new(0));
    let (c2, q2) = (cancel.clone(), queued.clone());
    let formats = crate::wire::Requests::default();
    let f2 = formats.clone();
    std::thread::Builder::new().name("reader".into()).spawn(move || {
        let mut rd = Reader::new(r, proto);
        rd.requests = f2;
        loop {
            let p = rd.next(&mut |k| {
                if let (2 | 3, Some(f)) = (k, lock(&c2).as_ref()) {
                    f.store(true, AO::Relaxed);
                }
            });
            let end = p.is_err();
            if end {
                // Conexão perdida: interrompe o que estiver executando.
                if let Some(f) = lock(&c2).as_ref() {
                    f.store(true, AO::Relaxed);
                }
            }
            q2.fetch_add(1, AO::AcqRel);
            if tx.send(p).is_err() || end {
                break;
            }
        }
    })?;
    let mut c = Conn {
        srv: srv.clone(), att: None, login, w: Arc::new(Mutex::new(w)), sock, o: Out::default(), next: 1, last_stmt: 0, last_blob: 0, txs: HashMap::new(), stmts: HashMap::new(),
        blobs: HashMap::new(), ids: HashMap::new(), aux: Arc::default(), svc: VecDeque::new(), line: vec![], requests: HashMap::new(), formats,
    };
    let r = loop {
        let idle = c.att.as_ref().map_or(0, |a| a.idle_timeout.get());
        let p = if idle > 0 {
            match rx.recv_timeout(Duration::from_secs(idle as u64)) {
                Err(mpsc::RecvTimeoutError::Timeout) => break Ok(()),
                x => x.map_err(|_| ()),
            }
        } else {
            rx.recv().map_err(|_| ())
        };
        let p = match p {
            Ok(Ok(p)) => p,
            Ok(Err(e)) => break Err(e),
            Err(()) => break Ok(()),
        };
        queued.fetch_sub(1, AO::AcqRel);
        // Um cancelamento só vale para a operação em curso.
        if let Some(a) = &c.att {
            a.cancel.store(false, AO::Relaxed);
        }
        if matches!(p, Packet::Disconnect) {
            break Ok(());
        }
        c.packet(p);
        *lock(&cancel) = c.att.as_ref().map(|a| a.cancel.clone());
        if queued.load(AO::Acquire) == 0 || c.o.b.len() > 64 << 10 {
            if let Err(e) = lock(&c.w).send(&mut c.o) {
                break Err(e);
            }
        }
    };
    let _ = lock(&c.w).send(&mut c.o);
    c.detach();
    let _ = c.sock.shutdown(std::net::Shutdown::Both);
    r
}

/// Descrição de uma coluna como o cliente a vê.
struct Seen {
    ty: i32,
    sub: i32,
    scale: i32,
    len: i32,
    cs: u8,
}

type Reply = Res<(u32, u64, Vec<u8>)>;
fn ok(h: u32) -> Reply {
    Ok((h, 0, vec![]))
}

impl Conn {
    fn packet(&mut self, p: Packet) {
        let trace = self.srv.cfg.trace;
        if trace {
            eprintln!("> {p:?}");
        }
        let r = match p {
            Packet::Execute(x) => {
                let two = x.out.is_some();
                match self.execute(x) {
                    Ok(None) => ok(0),
                    Ok(Some((h, row))) => {
                        if two {
                            self.sql_response(row);
                        }
                        ok(h)
                    }
                    Err(e) => Err(e),
                }
            }
            Packet::ExecImmediate { x, sql } => {
                let two = x.out.is_some();
                match self.immediate(x, &sql) {
                    Ok((h, row)) => {
                        if two {
                            self.sql_response(row);
                        }
                        ok(h)
                    }
                    Err(e) => Err(e),
                }
            }
            Packet::Fetch { stmt, fmt, n, op, pos } => {
                match self.fetch(stmt, fmt, n, op, pos) {
                    Ok(()) => return,
                    Err(e) => Err(e),
                }
            }
            Packet::BatchExec { stmt, tx } => match self.batch_exec(stmt, tx) {
                Ok(()) => return,
                Err(e) => Err(e),
            },
            Packet::Request { op, req, tx, args } => match self.request(op, req, tx, args) {
                Ok(()) => return,
                Err(e) => Err(e),
            },
            Packet::GetSlice { tx, id, len, sdl } => match self.get_slice(tx, id, len, &sdl) {
                Ok(()) => return,
                Err(e) => Err(e),
            },
            p => self.simple(p),
        };
        match r {
            Ok((h, id, d)) => put_response(&mut self.o, h, id, &d, None),
            Err(e) => {
                if trace {
                    eprintln!("! {e:?}");
                }
                put_response(&mut self.o, 0, 0, b"", Some(&e))
            }
        }
    }
    fn att(&self) -> Res<&Att> {
        self.att.as_ref().ok_or_else(|| gds("bad_db_handle"))
    }
    fn handle(&mut self) -> u32 {
        self.next += 1;
        if self.next >= LAST {
            self.next = 1;
        }
        while self.txs.contains_key(&self.next) || self.stmts.contains_key(&self.next) || self.blobs.contains_key(&self.next) || self.requests.contains_key(&self.next) {
            self.next += 1;
        }
        self.next
    }
    /// Um identificador inválido quer dizer "o último blob aberto" (envio adiado).
    fn blob_id(&self, id: u32) -> u32 {
        if id & LAST == LAST { self.last_blob } else { id }
    }
    fn stmt_id(&self, id: u32) -> u32 {
        if id & LAST == LAST { self.last_stmt } else { id }
    }
    fn stmt(&mut self, id: u32) -> Res<&mut StmtH> {
        let id = self.stmt_id(id);
        self.stmts.get_mut(&id).ok_or_else(|| gds("bad_req_handle"))
    }
    fn tx(&self, id: u32) -> Res<Arc<Tx>> {
        self.txs.get(&id).map(|t| t.tx.clone()).ok_or_else(|| gds("bad_trans_handle"))
    }

    fn simple(&mut self, p: Packet) -> Reply {
        match p {
            Packet::Attach { create, path, dpb } => self.attach(create, &path, &dpb),
            Packet::Detach => {
                self.detach();
                ok(0)
            }
            Packet::DropDb => {
                let a = self.att()?;
                if !a.is_admin() && a.catalog().owner != a.user {
                    return Err(gds("no_priv").s("DROP").s("DATABASE").s(a.db.path.display().to_string()));
                }
                let db = a.db.clone();
                self.end_all();
                self.srv.drop_db(&db)?;
                self.att = None;
                ok(0)
            }
            Packet::Transaction(tpb) => {
                let (o, auto) = parse_tpb(&tpb)?;
                let tx = self.att()?.begin(&o)?;
                let h = self.handle();
                self.txs.insert(h, TxH { tx, auto });
                ok(h)
            }
            Packet::Commit(h) => {
                let tx = self.tx(h)?;
                self.close_cursors(&tx);
                self.att()?.commit(&tx)?;
                self.txs.remove(&h);
                ok(0)
            }
            Packet::Rollback(h) => {
                let tx = self.tx(h)?;
                self.close_cursors(&tx);
                self.att()?.rollback(&tx);
                self.txs.remove(&h);
                ok(0)
            }
            Packet::CommitRetain(h) => self.retain(h, true),
            Packet::RollbackRetain(h) => self.retain(h, false),
            Packet::PrepareTx(h, desc) => {
                let tx = self.tx(h)?;
                self.close_cursors(&tx);
                // O que foi feito em outros bancos não participa da segunda fase.
                self.att()?.end_external(tx.id, true)?;
                tx.prepare(&desc)?;
                ok(0)
            }
            Packet::Reconnect(id) => {
                let tx = lock(&self.att()?.db.limbo).get_mut(&id).and_then(|l| l.tx.take());
                let Some(tx) = tx else {
                    return Err(gds("no_recon").gds("tra_state").n(id as i32).s("not in limbo"));
                };
                let h = self.handle();
                self.txs.insert(h, TxH { tx, auto: false });
                ok(h)
            }
            Packet::AllocStmt => {
                let mon = self.att()?.db.next_stmt.fetch_add(1, AO::Relaxed);
                let h = self.handle();
                self.stmts.insert(h, StmtH { p: None, cur: None, out: vec![], name: None, counts: Default::default(), scroll: None, batch: None, mon, timeout: 0 });
                self.last_stmt = h;
                ok(h)
            }
            Packet::Prepare { tx, stmt, sql, items, len } => {
                let sql = self.sql_text(&sql)?;
                // Sem transação só cabe SET TRANSACTION e afins; usa uma interna.
                let t = match self.txs.get(&tx) {
                    Some(t) => t.tx.clone(),
                    None if tx == 0 => Arc::new(self.att()?.db.begin(self.att()?.id, crate::dml::INTERNAL)),
                    None => return Err(gds("bad_trans_handle")),
                };
                let p = self.att()?.prepare(&t, &sql)?;
                let (id, mon) = (self.att()?.id, self.stmt(stmt)?.mon);
                let m = MonStmt { sql: p.sql.clone(), ..Default::default() };
                self.att()?.db.with_att(id, |a| {
                    a.stmts.insert(mon, m);
                });
                let s = self.stmt(stmt)?;
                s.cur = None;
                s.scroll = None;
                s.counts = Default::default();
                s.p = Some(p);
                Ok((0, 0, self.info_sql(stmt, &items, len)?))
            }
            Packet::FreeStmt(h, opt) => {
                let id = self.stmt_id(h);
                let s = self.stmt(h)?;
                s.cur = None;
                s.scroll = None;
                if let Some(n) = s.name.take() {
                    self.att()?.named.borrow_mut().remove(&n);
                }
                let s = self.stmt(h)?;
                let mon = s.mon;
                match opt {
                    4 => s.p = None,
                    2 => {
                        self.stmts.remove(&id);
                        let a = self.att()?;
                        a.db.with_att(a.id, |a| {
                            a.stmts.remove(&mon);
                        });
                    }
                    _ => {}
                }
                ok(0)
            }
            Packet::SetCursor(h, n) => {
                let n = ident_case(&n);
                if self.stmts.values().any(|s| s.name.as_ref() == Some(&n)) {
                    return Err(dsql(-502).gds("dsql_decl_err").gds("dsql_cursor_redefined").s(&n));
                }
                let s = self.stmt(h)?;
                s.name = Some(n.clone());
                if let Some(c) = &mut s.cur {
                    c.name = Some(n);
                }
                ok(0)
            }
            Packet::InfoSql { stmt, items, len } => Ok((0, 0, self.info_sql(stmt, &items, len)?)),
            Packet::InfoCursor { stmt, items, len } => {
                let n = self.stmt(stmt)?.scroll.as_ref().map_or(-1, |s| s.0.len() as i32);
                let mut b = Buf::new(len);
                for i in items {
                    match i {
                        10 => b.int(10, n),
                        1 => break,
                        _ => b.error(i),
                    }
                }
                Ok((0, 0, b.end()))
            }
            Packet::InfoDb { items, len } => Ok((0, 0, self.info_db(&items, len)?)),
            Packet::InfoTx { tx, items, len } => {
                let t = self.tx(tx)?;
                let (oat, _, cn) = self.att()?.db.counters();
                let mut b = Buf::new(len);
                for i in items {
                    match i {
                        4 => b.big(4, t.id as i64),
                        5..=7 => b.big(i, oat as i64),
                        8 if t.mode.read_committed => b.put(8, &[3, 2]),
                        8 => b.put(8, &[if t.mode.opts == 1 { 1 } else { 2 }]),
                        9 => b.put(9, &[!t.mode.read_only as u8]),
                        10 => b.int(10, t.mode.timeout.map_or(-1, |t| t as i32)),
                        11 => b.put(11, t.db.path.display().to_string().as_bytes()),
                        12 => b.big(12, cn as i64),
                        1 => break,
                        _ => b.error(i),
                    }
                }
                Ok((0, 0, b.end()))
            }
            Packet::CreateBlob { bpb, tx } => {
                self.tx(tx)?;
                let cs = self.att()?.cs.get();
                let (mut sub, mut from) = (0, cs);
                for (t, v) in clumps(bpb.get(1..).unwrap_or(&[]), false) {
                    let n = v.iter().rev().fold(0i32, |a, x| a << 8 | *x as i32);
                    match t {
                        1 | 2 => sub = n as i16,
                        4 if n != 127 => from = n as u8,
                        _ => {}
                    }
                }
                let h = self.handle();
                // O identificador nasce com o blob, mas os dados só ficam prontos no fechamento.
                let id = Blob::make(sub, from, vec![]).id;
                self.last_blob = h;
                self.blobs.insert(h, BlobH { data: vec![], pos: 0, write: true, id, sub, cs: from });
                Ok((h, id, vec![]))
            }
            Packet::OpenBlob { bpb, id } => {
                let data = if id == 0 { vec![] } else { self.blob_bytes(id, &bpb)? };
                let h = self.handle();
                self.last_blob = h;
                self.blobs.insert(h, BlobH { data, pos: 0, write: false, id, sub: 0, cs: 0 });
                ok(h)
            }
            Packet::GetSegment(h, n) => {
                let h = self.blob_id(h);
                let b = self.blobs.get_mut(&h).filter(|b| !b.write).ok_or_else(|| gds("bad_segstr_handle"))?;
                // Preenche o buffer com segmentos precedidos de dois bytes de tamanho.
                let mut out = vec![];
                let n = n.clamp(4, 65535);
                while b.pos < b.data.len() && out.len() + 2 < n {
                    let k = (n - out.len() - 2).min(b.data.len() - b.pos).min(65535);
                    out.extend((k as u16).to_le_bytes());
                    out.extend(&b.data[b.pos..b.pos + k]);
                    b.pos += k;
                }
                let st = if out.is_empty() || b.pos == b.data.len() && out.is_empty() { 2 } else { 0 };
                Ok((st, 0, out))
            }
            Packet::PutSegment(h, d, many) => {
                let h = self.blob_id(h);
                let b = self.blobs.get_mut(&h).filter(|b| b.write).ok_or_else(|| gds("bad_segstr_handle"))?;
                if b.data.len() + d.len() > 1 << 30 {
                    return Err(gds("blobtoobig"));
                }
                if many {
                    let mut i = 0;
                    while let Some(l) = d.get(i..i + 2) {
                        let n = u16::from_le_bytes([l[0], l[1]]) as usize;
                        b.data.extend(d.get(i + 2..i + 2 + n).ok_or_else(|| gds("segstr_no_op"))?);
                        i += 2 + n;
                    }
                } else {
                    b.data.extend(d);
                }
                ok(0)
            }
            Packet::SeekBlob(h, mode, off) => {
                let h = self.blob_id(h);
                let b = self.blobs.get_mut(&h).ok_or_else(|| gds("bad_segstr_handle"))?;
                let base = match mode {
                    1 => b.pos as i64,
                    2 => b.data.len() as i64,
                    _ => 0,
                };
                b.pos = (base + off as i64).clamp(0, b.data.len() as i64) as usize;
                Ok((0, (b.pos as u64) << 32, vec![]))
            }
            Packet::CloseBlob(h) => {
                let h = self.blob_id(h);
                let b = self.blobs.remove(&h).ok_or_else(|| gds("bad_segstr_handle"))?;
                if b.write {
                    self.remember(Blob::with_id(b.id, b.sub, b.cs, b.data));
                }
                ok(0)
            }
            Packet::CancelBlob(h) => {
                let h = self.blob_id(h);
                self.blobs.remove(&h);
                ok(0)
            }
            Packet::InfoBlob { blob, items, len } => {
                let b = self.blobs.get(&self.blob_id(blob)).ok_or_else(|| gds("bad_segstr_handle"))?;
                let n = b.data.len();
                let mut o = Buf::new(len);
                for i in items {
                    match i {
                        4 => o.int(4, n.div_ceil(65535) as i32),
                        5 => o.int(5, n.min(65535) as i32),
                        6 => o.int(6, n as i32),
                        7 => o.int(7, 0),
                        1 => break,
                        _ => o.error(i),
                    }
                }
                Ok((0, 0, o.end()))
            }
            Packet::ConnectRequest => self.connect_request(),
            Packet::QueEvents { events, id } => {
                let mut v = vec![];
                let mut i = 1;
                while i < events.len() {
                    let n = events[i] as usize;
                    let (Some(name), Some(c)) = (events.get(i + 1..i + 1 + n), events.get(i + 1 + n..i + 5 + n)) else { break };
                    v.push((String::from_utf8_lossy(name).trim_end().to_string(), u32::from_le_bytes([c[0], c[1], c[2], c[3]])));
                    i += n + 5;
                }
                let a = self.att()?;
                let aux = self.aux.clone();
                crate::events::wait(&a.db.path, a.id, id, v, Box::new(move |c| {
                    let mut b = vec![1u8];
                    for (n, k) in c {
                        b.push(n.len() as u8);
                        b.extend(n.as_bytes());
                        b.extend(k.to_le_bytes());
                    }
                    let mut o = Out::default();
                    o.int(52).int(0).bytes(&b).int(0).int(0).int(id as i32);
                    if let Some(s) = lock(&aux).as_mut() {
                        let _ = io::Write::write_all(s, &o.b);
                    }
                }));
                ok(0)
            }
            Packet::CancelEvents(id) => {
                let a = self.att()?;
                crate::events::cancel(&a.db.path, a.id, Some(id));
                ok(0)
            }
            Packet::BatchCreate { stmt, fmt, pb } => {
                let mut b = Batch { fmt, rows: vec![], multi: false, counts: false, detailed: 64 };
                for (t, v) in clumps(pb.get(1..).unwrap_or(&[]), true) {
                    let n = v.iter().rev().fold(0u32, |a, x| a << 8 | *x as u32);
                    match t {
                        1 => b.multi = n != 0,
                        2 => b.counts = n != 0,
                        5 => b.detailed = n as usize,
                        _ => {}
                    }
                }
                let s = self.stmt(stmt)?;
                let p = s.p.as_ref().ok_or_else(|| gds("bad_req_handle"))?;
                if p.params.is_empty() {
                    return Err(gds("batch_param"));
                }
                if p.has_cursor() {
                    return Err(gds("batch_param"));
                }
                if s.batch.is_some() {
                    return Err(gds("batch_open"));
                }
                s.batch = Some(b);
                ok(0)
            }
            Packet::BatchMsg { stmt, rows } => {
                let b = self.stmt(stmt)?.batch.as_mut().ok_or_else(|| gds("bad_batch_handle"))?;
                b.rows.extend(rows);
                ok(0)
            }
            Packet::BatchFree(h) => {
                self.stmt(h)?.batch = None;
                ok(0)
            }
            Packet::BatchCancel(h) => {
                if let Some(b) = &mut self.stmt(h)?.batch {
                    b.rows.clear();
                }
                ok(0)
            }
            Packet::BatchRegBlob { exist, id, .. } => {
                let b = self.ids.get(&exist).cloned().ok_or_else(|| gds("bad_segstr_id"))?;
                self.ids.insert(id, b);
                ok(0)
            }
            Packet::BatchInfo { stmt, items, len } => {
                let n = self.stmt(stmt)?.batch.as_ref().map_or(0, |b| b.rows.len() as i32);
                let mut b = Buf::new(len);
                for i in items {
                    match i {
                        10 => b.int(10, 16 << 20),
                        11 => b.int(11, n * 64),
                        12 => b.int(12, 0),
                        13 => b.int(13, 8),
                        14 => b.int(14, 16),
                        1 => break,
                        _ => b.error(i),
                    }
                }
                Ok((0, 0, b.end()))
            }
            Packet::BatchBpb | Packet::Sync => ok(0),
            Packet::ServiceAttach { spb } => {
                // O gbak e afins mandam aqui a linha de comando; ServiceStart só diz a ação.
                let wide = spb.first() == Some(&3);
                self.line = clumps(spb.get(if wide { 1 } else { 2 }..).unwrap_or(&[]), wide).into_iter().find(|c| c.0 == 105).map(|c| c.1).unwrap_or_default();
                ok(self.handle())
            }
            Packet::ServiceDetach => ok(0),
            Packet::ServiceInfo { items, len, .. } => Ok((0, 0, self.service_info(&items, len))),
            Packet::ServiceStart(spb) => {
                self.service_start(&spb)?;
                ok(0)
            }
            Packet::Compile(b) => {
                let q = crate::blr::compile(&b).ok_or_else(|| gds("wish_list").gds("random").s("this BLR request"))?;
                let tx = self.att()?.begin(&TxOpts::default())?;
                let p = self.att()?.prepare(&tx, &q.sql);
                self.att()?.rollback(&tx);
                let h = self.handle();
                lock(&self.formats).insert(h, q.msgs.clone());
                self.requests.insert(h, (q, p?, 0, None));
                ok(h)
            }
            Packet::Unwind(h) => {
                if let Some(r) = self.requests.get_mut(&h) {
                    r.3 = None;
                }
                ok(0)
            }
            Packet::Release(h) => {
                self.requests.remove(&h);
                lock(&self.formats).remove(&h);
                ok(0)
            }
            Packet::PutSlice { tx, id, sdl, data } => {
                self.tx(tx)?;
                let ty = self.slice_type(&sdl)?;
                let n = data.len();
                let vals = self.incoming(data, &vec![sdl.fmt; n], &vec![ty.elem; n])?;
                let s = self.att()?.sess();
                let vals = vals.into_iter().map(|(v, _)| cast(&crate::array::unpad(v, &ty.elem), &ty.elem, &s)).collect::<Res<_>>()?;
                let old = if id == 0 { None } else { Some(self.ids.get(&id).ok_or_else(|| gds("bad_segstr_id"))?) };
                let b = sdl.put(ty, old.map(|b| &**b), vals)?;
                Ok((0, self.remember(b), vec![]))
            }
            Packet::Unsupported(w) => unsupported(w),
            _ => Err(gds("wish_list")),
        }
    }

    // ------------------------------------------------------------ banco

    fn attach(&mut self, create: bool, path: &str, dpb: &[u8]) -> Reply {
        if self.att.is_some() {
            return Err(gds("wish_list"));
        }
        let c = clumps(dpb.get(1..).unwrap_or(&[]), dpb.first() == Some(&2));
        let text = |t: u8| c.iter().find(|(k, _)| *k == t).map(|(_, v)| lossy(v));
        let num = |t: u8| c.iter().find(|(k, _)| *k == t).map(|(_, v)| v.iter().rev().fold(0i64, |a, x| a << 8 | *x as i64));
        let cs = match text(48).filter(|s| !s.is_empty()) {
            Some(n) => charset::by_name(n.trim()).ok_or_else(|| gds("bad_dpb_content").gds("charset_not_found").s(&n))?,
            None => charset::NONE,
        };
        let (sec, login) = (self.srv.sec.clone(), &self.login);
        let db = if create {
            if !sec.is_admin(&sec.server_user(&login.method, &login.user)?) {
                return Err(gds("no_priv").s("CREATE").s("DATABASE").s(path));
            }
            let dcs = match text(68).filter(|s| !s.is_empty()) {
                Some(n) => charset::by_name(n.trim()).ok_or_else(|| gds("charset_not_found").s(&n))?,
                None => charset::NONE,
            };
            self.srv.create(path, dcs, &sec.server_user(&login.method, &login.user)?, num(54).unwrap_or(0) != 0)?
        } else {
            self.srv.open(path)?
        };
        let mut client = self.login.client.clone();
        client.process = text(74).unwrap_or_default();
        client.pid = num(71).unwrap_or(0) as i32;
        client.version = text(80).unwrap_or_default();
        if let Some(h) = text(82) {
            client.host = h;
        }
        if let Some(u) = text(83) {
            client.os_user = u;
        }
        // Os mapeamentos do banco vêm antes; os globais só decidem o que eles não decidiram.
        let mapped = sec.resolve(&db.catalog().mappings, &login.method, &login.user).and_then(|m| match m {
            Mapped { user: Some(_), role: Some(_) } => Ok(m),
            m => Ok(m.or(sec.resolve(&sec.mappings(), &login.method, &login.user)?)),
        });
        let mapped = match mapped {
            Ok(m) => m,
            Err(e) => {
                self.srv.release(&db);
                return Err(e);
            }
        };
        let mut a = Att::new(db.clone(), mapped.user.as_deref().unwrap_or(&login.user), &text(60).unwrap_or_default(), cs, client, self.srv.sec.clone());
        *a.server.borrow_mut() = Arc::downgrade(&self.srv);
        a.method = if mapped.user.is_some() { format!("Mapped from {}", login.method) } else { login.method.clone() };
        a.trusted_role = mapped.role;
        a.login = login.user.clone();
        // Se os globais não chegam a um resultado, a conexão não tem poder algum sobre o servidor.
        a.server_user = sec.server_user(&login.method, &login.user).unwrap_or_default();
        if num(72).unwrap_or(0) != 0 {
            a.no_triggers.set(true);
        }
        let done = (|| {
            if let Some(z) = text(91).filter(|z| !z.is_empty()) {
                let z = dt::parse_zone(&z).ok_or_else(|| gds("invalid_timezone_region").s(&z))?;
                a.tz.set(z);
                a.orig_tz = z;
            }
            if let Some(b) = text(93).filter(|b| !b.is_empty()) {
                for x in b.split(';') {
                    if let Ok((Stmt::SetSession(Session::Bind(f, t)), _)) = crate::parser::parse(&format!("SET BIND OF {x}")) {
                        a.binds.borrow_mut().insert(f, t);
                    }
                }
            }
            lock(&db.atts).insert(a.id, MonAtt {
                user: a.user.clone(), method: a.method.clone(), role: String::new(), client: a.client.clone(), cs, started: a.started, cancel: a.cancel.clone(), stmts: Default::default(),
            });
            a.login()?;
            a.connection_triggers(true)
        })();
        if let Err(e) = done {
            lock(&db.atts).remove(&a.id);
            drop(a);
            self.srv.release(&db);
            return Err(e);
        }
        self.att = Some(a);
        ok(0)
    }
    /// Fecha cursores e desfaz transações pendentes.
    fn end_all(&mut self) {
        self.stmts.clear();
        self.blobs.clear();
        self.ids.clear();
        let txs: Vec<_> = self.txs.drain().collect();
        if let Some(a) = &self.att {
            a.cancel.store(false, AO::Relaxed);
            for (_, t) in txs {
                if t.tx.is_prepared() {
                    t.tx.abandon();
                    continue;
                }
                a.rollback(&t.tx);
            }
            crate::events::cancel(&a.db.path, a.id, None);
        }
    }
    fn detach(&mut self) {
        self.end_all();
        if let Some(a) = self.att.take() {
            let _ = a.connection_triggers(false);
            let db = a.db.clone();
            lock(&db.atts).remove(&a.id);
            drop(a);
            self.srv.release(&db);
        }
        *lock(&self.aux) = None;
    }
    fn close_cursors(&mut self, tx: &Arc<Tx>) {
        for s in self.stmts.values_mut() {
            if s.cur.as_ref().is_some_and(|c| Arc::ptr_eq(c.tx(), tx)) {
                s.cur = None;
                s.scroll = None;
            }
        }
        // Blobs não gravados valem até o fim da transação; os demais, enquanto houver poucos.
        if self.ids.len() > 100_000 {
            self.ids.clear();
        }
    }
    fn retain(&mut self, h: u32, commit: bool) -> Reply {
        let tx = self.tx(h)?;
        if !commit {
            self.close_cursors(&tx);
        }
        let n = self.att()?.retain(&tx, commit)?;
        if let Some(t) = self.txs.get_mut(&h) {
            t.tx = n;
        }
        ok(0)
    }
    fn sql_text(&self, b: &[u8]) -> Res<String> {
        let cs = self.att()?.cs.get();
        let b = b.strip_suffix(&[0]).unwrap_or(b);
        // Uma conexão sem charset manda bytes. O texto guardado no catálogo é UTF-8, então um
        // comando de definição que já esteja em UTF-8 é lido assim.
        if cs == 0 && !b.is_ascii() {
            let w = b.trim_ascii_start();
            let ddl = ["CREATE", "ALTER", "RECREATE", "COMMENT"].iter().any(|k| w.get(..k.len()).is_some_and(|h| h.eq_ignore_ascii_case(k.as_bytes())));
            if let (true, Ok(s)) = (ddl, std::str::from_utf8(b)) {
                return Ok(s.into());
            }
        }
        charset::decode(cs, b).ok_or_else(|| gds("malformed_string"))
    }

    /// Abre a porta auxiliar por onde os eventos são entregues.
    fn connect_request(&mut self) -> Reply {
        let ip = self.sock.local_addr()?.ip();
        let peer = self.sock.peer_addr()?.ip();
        let l = TcpListener::bind((ip, 0))?;
        let port = l.local_addr()?.port();
        let aux = self.aux.clone();
        l.set_nonblocking(true)?;
        std::thread::spawn(move || {
            for _ in 0..600 {
                match l.accept() {
                    Ok((s, from)) if from.ip() == peer => {
                        let _ = s.set_nonblocking(false);
                        let _ = s.set_nodelay(true);
                        *lock(&aux) = Some(s);
                        return;
                    }
                    _ => std::thread::sleep(Duration::from_millis(50)),
                }
            }
        });
        let mut d = vec![];
        match ip {
            IpAddr::V4(a) => {
                d.extend([2, 0]);
                d.extend(port.to_be_bytes());
                d.extend(a.octets());
                d.extend([0; 8]);
            }
            IpAddr::V6(a) => {
                d.extend([10, 0]);
                d.extend(port.to_be_bytes());
                d.extend([0; 4]);
                d.extend(a.octets());
                d.extend([0; 4]);
            }
        }
        Ok((0, 0, d))
    }

    // ------------------------------------------------------------ valores

    fn remember(&mut self, b: Arc<Blob>) -> u64 {
        let id = b.id;
        self.ids.insert(id, b);
        id
    }
    /// Tipo da coluna a que uma fatia se refere.
    fn slice_type(&self, s: &crate::array::Sdl) -> Res<crate::array::ArrayTy> {
        let c = self.att()?.catalog();
        let r = c.relations.get(&s.relation).ok_or_else(|| gds("random").s("relation for array not known"))?;
        match r.field(&s.field).map(|f| f.desc.ty) {
            Some(Ty::Array(t)) => Ok(t),
            Some(_) => Err(gds("invalid_dimension").n(0).n(1)),
            None => Err(gds("random").s("field for array not known")),
        }
    }
    fn get_slice(&mut self, tx: u32, id: u64, len: usize, sdl: &[u8]) -> Res<()> {
        self.tx(tx)?;
        let sdl = crate::array::Sdl::parse(sdl)?;
        // O valor se descreve sozinho; a coluna só diz o charset dos textos.
        let desc = self.slice_type(&sdl).map_or(Desc::new(Ty::Null), |t| t.elem);
        let vals = sdl.get(self.ids.get(&id).ok_or_else(|| gds("bad_segstr_id"))?, len)?;
        let start = self.o.b.len();
        let n = (vals.len() * sdl.stride()) as i32;
        self.o.int(60).int(n).int(n);
        let col = OutCol { desc, name: String::new(), alias: String::new(), relation: String::new(), rel_alias: String::new(), owner: String::new() };
        for v in vals {
            // Um CHAR nunca gravado é binário: todos os bytes são zero.
            if matches!(sdl.fmt.blr, 14 | 15) && matches!(&v, Value::Str(s) if s.starts_with('\0') && s.trim_end_matches('\0').is_empty()) {
                self.o.opaque(&vec![0; sdl.fmt.len]);
                continue;
            }
            if let Err(e) = self.put_fields(std::slice::from_ref(&col), &[v], &[sdl.fmt], false) {
                self.o.b.truncate(start);
                return Err(e);
            }
        }
        Ok(())
    }
    /// Conteúdo de um blob, no charset da conexão quando for texto.
    fn blob_bytes(&self, id: u64, bpb: &[u8]) -> Res<Vec<u8>> {
        let b = self.ids.get(&id).filter(|b| b.sub != crate::array::SUB).ok_or_else(|| gds("bad_segstr_id"))?;
        let (mut sub, mut to) = (b.sub, self.att()?.cs.get());
        for (t, v) in clumps(bpb.get(1..).unwrap_or(&[]), false) {
            let n = v.iter().rev().fold(0i32, |a, x| a << 8 | *x as i32);
            match t {
                2 => sub = n as i16,
                // 127 é o charset da própria conexão.
                5 if n != 127 => to = n as u8,
                _ => {}
            }
        }
        if b.sub == 1 && sub == 1 && b.cs != to && b.cs > 1 && to > 1 && !b.data()?.is_ascii() {
            let s = charset::decode(b.cs, &b.data()?).ok_or_else(|| gds("malformed_string"))?;
            return charset::encode(to, &s).ok_or_else(|| gds("arith_except").gds("transliteration_failed"));
        }
        Ok(b.data()?.into_owned())
    }
    /// Valores recebidos, com os tipos em que vieram.
    fn incoming(&self, v: Vec<Value>, f: &[Fmt], want: &[Desc]) -> Res<Vec<(Value, Desc)>> {
        let cs = self.att()?.cs.get();
        let mut out = vec![];
        for (i, (v, f)) in v.into_iter().zip(f).enumerate() {
            let mut d = f.desc();
            let v = match v {
                Value::Bytes(b) => {
                    // OCTETS permanece binário; o resto está no charset da conexão.
                    let c = if f.cs == charset::OCTETS && want.get(i).is_none_or(|w| w.is_text() || w.is_blob()) || want.get(i).is_some_and(|w| w.is_text() && w.cs == charset::OCTETS) {
                        charset::OCTETS
                    } else if cs == 0 {
                        // Conexão sem charset: os bytes já estão no da mensagem ou no do destino.
                        if f.cs > charset::ASCII { f.cs } else { want.get(i).filter(|w| w.is_text()).map_or(0, |w| w.cs) }
                    } else {
                        cs
                    };
                    d.cs = c;
                    if c == charset::OCTETS {
                        out.push((Value::Bytes(b), d));
                        continue;
                    }
                    Value::Str(charset::decode(c, &b).ok_or_else(|| gds("malformed_string"))?.into())
                }
                Value::Int(id, _) if d.is_blob() => {
                    if id == 0 {
                        Value::Null
                    } else {
                        let b = self.ids.get(&(id as u64)).cloned().ok_or_else(|| gds("bad_segstr_id"))?;
                        d = Desc { ty: Ty::Blob(b.sub), cs: b.cs, ..d };
                        // Um blob criado sem subtipo assume o da coluna.
                        match want.get(i) {
                            Some(w) if w.is_blob() && Ty::Blob(b.sub) != w.ty && b.sub == 0 => {
                                let Ty::Blob(s) = w.ty else { continue };
                                d = Desc { ty: w.ty, cs, ..d };
                                Value::Blob(b.retag(s, cs))
                            }
                            // Um blob binário entregue a um texto traz os bytes no charset da coluna.
                            Some(w) if w.is_text() && b.sub == 0 => {
                                d = Desc { ty: Ty::Blob(1), cs: w.cs, ..d };
                                Value::Blob(b.retag(1, w.cs))
                            }
                            Some(w) if w.is_array() && b.sub == crate::array::SUB => {
                                d.ty = w.ty;
                                Value::Blob(b)
                            }
                            _ => Value::Blob(b),
                        }
                    }
                }
                v => v,
            };
            out.push((v, d));
        }
        Ok(out)
    }
    fn seen(&self, d: &Desc) -> Seen {
        let cs = self.att.as_ref().map_or(0, |a| a.cs.get());
        let d = &self.bound(d);
        let mut s = Seen { ty: 0, sub: 0, scale: 0, len: d.byte_len() as i32, cs: 0 };
        s.ty = match d.ty {
            Ty::Text(n) | Ty::Varying(n) => {
                s.cs = if cs == 0 || d.cs <= 1 { d.cs } else { cs };
                s.sub = if s.cs == d.cs { s.cs as i32 | (d.coll.id as i32) << 8 } else { s.cs as i32 };
                s.len = (n * charset::bpc(s.cs)) as i32;
                if matches!(d.ty, Ty::Text(_)) { 452 } else { 448 }
            }
            Ty::Null => {
                s.len = 1;
                452
            }
            Ty::Bool => 32764,
            Ty::Short => 500,
            Ty::Long => 496,
            Ty::Int64 => 580,
            Ty::Int128 => 32752,
            Ty::Float => 482,
            Ty::Double => 480,
            Ty::Dec16 => 32760,
            Ty::Dec34 => 32762,
            Ty::Date => 570,
            Ty::Time => 560,
            Ty::Timestamp => 510,
            Ty::TimeTz => 32756,
            Ty::TimestampTz => 32754,
            Ty::Array(_) => 540,
            Ty::Blob(b) => {
                s.sub = b as i32;
                if b == 1 {
                    s.scale = if cs == 0 || d.cs <= 1 { d.cs } else { cs } as i32;
                }
                520
            }
        };
        if d.is_exact() {
            s.sub = d.sub as i32;
            s.scale = d.scale as i32;
        }
        s.ty |= d.nullable as i32;
        s
    }
    /// Tipo após as regras de SET BIND.
    fn bound(&self, d: &Desc) -> Desc {
        let Some(a) = &self.att else { return *d };
        let b = a.binds.borrow();
        if b.is_empty() {
            return *d;
        }
        let keys: &[&str] = match d.ty {
            Ty::Dec16 => &["DECFLOAT(16)", "DECFLOAT"],
            Ty::Dec34 => &["DECFLOAT(34)", "DECFLOAT"],
            Ty::Int128 => &["INT128"],
            Ty::TimeTz => &["TIME WITH TIME ZONE", "TIME ZONE"],
            Ty::TimestampTz => &["TIMESTAMP WITH TIME ZONE", "TIME ZONE"],
            Ty::Bool => &["BOOLEAN"],
            Ty::Int64 => &["BIGINT"],
            Ty::Double => &["DOUBLE PRECISION"],
            Ty::Float => &["FLOAT"],
            _ => return *d,
        };
        let Some(to) = keys.iter().find_map(|k| b.get(*k)) else { return *d };
        let to = to.trim().to_uppercase();
        let ty = match to.as_str() {
            "LEGACY" => match d.ty {
                Ty::TimeTz => Ty::Time,
                Ty::TimestampTz => Ty::Timestamp,
                Ty::Bool => Ty::Text(5),
                Ty::Int128 => Ty::Int64,
                _ => Ty::Double,
            },
            "CHAR" => Ty::Text(d.text_len()),
            "VARCHAR" => Ty::Varying(d.text_len()),
            "BIGINT" => Ty::Int64,
            "INT128" => Ty::Int128,
            "DOUBLE PRECISION" => Ty::Double,
            "FLOAT" => Ty::Float,
            "DECFLOAT" | "DECFLOAT(34)" => Ty::Dec34,
            "DECFLOAT(16)" => Ty::Dec16,
            "TIME" | "TIME WITHOUT TIME ZONE" => Ty::Time,
            "TIMESTAMP" | "TIMESTAMP WITHOUT TIME ZONE" => Ty::Timestamp,
            _ => return *d,
        };
        let exact = Desc::new(ty).is_exact();
        Desc { ty, scale: if exact { d.scale } else { 0 }, ..*d }
    }

    /// Codifica uma linha no formato pedido.
    fn put_row(&mut self, cols: &[OutCol], row: &[Value], fmt: &[Fmt]) -> Res<()> {
        self.put_fields(cols, row, fmt, true)
    }
    /// Com `map`, os nulos vão em um mapa inicial; sem ele, ocupam o lugar com zeros.
    fn put_fields(&mut self, cols: &[OutCol], row: &[Value], fmt: &[Fmt], map: bool) -> Res<()> {
        let n = fmt.len().min(row.len());
        let mut nulls = vec![0u8; fmt.len().div_ceil(8)];
        for i in 0..fmt.len() {
            if i >= n || row[i].is_null() {
                nulls[i / 8] |= 1 << (i % 8);
            }
        }
        // Só aproveita a linha inteira: um erro no meio não pode deixar bytes soltos.
        let mut o = Out::default();
        if map {
            o.opaque(&nulls);
        }
        let a = self.att()?;
        let (acs, s) = (a.cs.get(), a.sess());
        let mut blobs = vec![];
        for i in 0..n {
            let (v, f, d) = (&row[i], &fmt[i], &cols[i].desc);
            if v.is_null() {
                if !map {
                    match f.blr {
                        14 | 15 => o.opaque(&vec![b' '; f.len]),
                        25 | 26 => o.opaque(&[0; 16]),
                        9 | 16 | 17 | 11 | 24 | 27 | 28 | 35 => o.hyper(0),
                        29 | 30 => o.opaque(&[0; 12]),
                        31 => o.opaque(&[0; 16]),
                        _ => o.int(0),
                    };
                }
                continue;
            }
            if f.is_text() {
                let cs = if d.is_text() && (acs == 0 || d.cs <= 1) { d.cs } else { acs };
                let mut b = match v {
                    Value::Str(t) => charset::encode(cs, t).ok_or_else(|| gds("arith_except").gds("transliteration_failed"))?,
                    Value::Bytes(b) => b.to_vec(),
                    v => charset::encode(acs, &v.to_text(&s)).unwrap_or_default(),
                };
                if b.len() > f.len {
                    let pad = b[f.len..].iter().all(|c| *c == b' ');
                    if !pad {
                        return Err(crate::value::truncation(f.len, b.len()));
                    }
                    b.truncate(f.len);
                }
                if matches!(f.blr, 14 | 15) {
                    b.resize(f.len, if cs == charset::OCTETS { 0 } else { b' ' });
                    o.opaque(&b);
                } else {
                    o.bytes(&b);
                }
                continue;
            }
            if matches!(f.blr, 9 | 17) {
                let b = match v {
                    Value::Blob(b) => b.clone(),
                    v => Blob::make(1, acs, charset::encode(acs, &v.to_text(&s)).unwrap_or_default()),
                };
                o.hyper(b.id);
                blobs.push(b);
                continue;
            }
            match (f.blr, cast(v, &f.desc(), &s)?) {
                (7 | 8, Value::Int(v, _)) => o.int(v as i32),
                (16, Value::Int(v, _)) => o.hyper(v as i64 as u64),
                (26, Value::Int(v, _)) => o.hyper((v >> 64) as u64).hyper(v as u64),
                (10, Value::Double(v)) => o.int((v as f32).to_bits() as i32),
                (27 | 11, Value::Double(v)) => o.hyper(v.to_bits()),
                (24, Value::Dec(v)) => o.opaque(&v.encode(8)),
                (25, Value::Dec(v)) => o.opaque(&v.encode(16)),
                (12, Value::Date(v)) => o.int(v),
                (13, Value::Time(v)) => o.int(v as i32),
                (35, Value::Ts(d, t)) => o.int(d).int(t as i32),
                (28 | 30, Value::TimeTz(t, z)) => {
                    o.int(t as i32).int(z as i16 as i32);
                    if f.blr == 30 {
                        o.int(dt::offset_utc(dt::TIME_BASE, t, z));
                    }
                    &mut o
                }
                (29 | 31, Value::TsTz(d, t, z)) => {
                    o.int(d).int(t as i32).int(z as i16 as i32);
                    if f.blr == 31 {
                        o.int(dt::offset_utc(d, t, z));
                    }
                    &mut o
                }
                (23, Value::Bool(b)) => o.opaque(&[b as u8]),
                (_, v) => return Err(conv_err(&v.to_text(&s))),
            };
        }
        for b in blobs {
            self.remember(b);
        }
        self.o.b.extend(o.b);
        Ok(())
    }

    // ------------------------------------------------------------ execução

    /// Inicia uma requisição BLR e/ou entrega as mensagens que ela produz.
    fn request(&mut self, op: i32, h: u32, th: u32, args: Option<Vec<Value>>) -> Res<()> {
        let (q, p, _, _) = self.requests.get(&h).ok_or_else(|| gds("bad_req_handle"))?;
        let waits = q.input.is_some() && args.is_none();
        if op != 26 && !waits {
            let f = q.input.and_then(|m| q.msgs.get(&m)).cloned().unwrap_or_default();
            let v = args.unwrap_or_default();
            let null = |n: &Option<usize>| n.is_some_and(|n| matches!(v.get(n), Some(Value::Int(x, _)) if *x != 0));
            let vals: Vec<Value> = q.binds.iter().map(|(i, n)| if null(n) { Value::Null } else { v.get(*i).cloned().unwrap_or_default() }).collect();
            let fmts: Vec<Fmt> = q.binds.iter().filter_map(|(i, _)| f.get(*i).copied()).collect();
            let mut p = p.clone();
            let vals = self.incoming(vals, &fmts, &p.params)?;
            let th = if op == 25 { self.requests[&h].2 } else { th };
            let tx = self.tx(th)?;
            let cur = self.att()?.execute(&mut p, &tx, vals)?;
            if let Some(r) = self.requests.get_mut(&h) {
                *r = (std::mem::take(&mut r.0), p, th, Some(cur));
            }
        } else if op != 26 {
            if let Some(r) = self.requests.get_mut(&h) {
                r.2 = th;
            }
        }
        if op != 26 {
            // A forma combinada responde com um código próprio antes das mensagens.
            let at = self.o.b.len();
            put_response(&mut self.o, (op == 74) as u32, 0, &[], None);
            if matches!(op, 73 | 74) {
                self.o.b[at..at + 4].copy_from_slice(&72i32.to_be_bytes());
            }
        }
        if !matches!(op, 26 | 73 | 74) {
            return Ok(());
        }
        let Some((q, p, th, cur)) = self.requests.remove(&h) else { return Ok(()) };
        let r = self.deliver(h, &q, &p, cur);
        self.requests.insert(h, (q, p, th, None));
        r
    }
    fn deliver(&mut self, h: u32, q: &crate::blr::Request, p: &Prepared, cur: Option<Cursor>) -> Res<()> {
        use crate::blr::From;
        let mut cur = cur.ok_or_else(|| gds("req_sync"))?;
        let f = q.msgs.get(&q.output).cloned().unwrap_or_default();
        let blank = OutCol { desc: Desc::new(Ty::Long), name: String::new(), alias: String::new(), relation: String::new(), rel_alias: String::new(), owner: String::new() };
        let mut cols = vec![blank; f.len()];
        for (i, x) in &q.row {
            if let (From::Col(c), Some(o)) = (x, cols.get_mut(*i)) {
                o.desc = p.cols[*c].desc;
            }
        }
        loop {
            let row = cur.next(self.att()?)?;
            let mut out = vec![Value::Null; f.len()];
            for (i, x) in if row.is_some() { &q.row } else { &q.tail } {
                let v = match (x, &row) {
                    (From::Const(v), _) => v.clone(),
                    (From::Col(c), Some(r)) => r[*c].clone(),
                    (From::Null(c), Some(r)) => Value::Int(if r[*c].is_null() { -1 } else { 0 }, 0),
                    _ => Value::Null,
                };
                if let Some(o) = out.get_mut(*i) {
                    *o = v;
                }
            }
            self.o.int(25).int(h as i32).int(0).int(0).int(q.output as i32).int(row.is_some() as i32);
            self.put_fields(&cols, &out, &f, false)?;
            if row.is_none() {
                return Ok(());
            }
        }
    }

    fn sql_response(&mut self, row: Option<Vec<u8>>) {
        self.o.int(78).int(row.is_some() as i32);
        if let Some(r) = row {
            self.o.b.extend(r);
        }
    }
    /// Codifica à parte a linha única de EXECUTE PROCEDURE e RETURNING.
    fn single(&mut self, cols: &[OutCol], row: &[Value], fmt: &[Fmt]) -> Res<Vec<u8>> {
        let keep = std::mem::take(&mut self.o.b);
        let r = self.put_row(cols, row, fmt);
        let b = std::mem::replace(&mut self.o.b, keep);
        r.map(|_| b)
    }

    /// Controle de transação enviado como SQL. Devolve o novo identificador.
    fn control(&mut self, s: &Stmt, h: u32) -> Option<Res<u32>> {
        Some(match s {
            Stmt::SetTransaction(o) => (|| {
                if h != 0 && self.txs.contains_key(&h) {
                    return Err(dsql(-901).gds("dsql_transaction_err"));
                }
                let tx = self.att()?.begin(o)?;
                let n = self.handle();
                self.txs.insert(n, TxH { tx, auto: o.auto_commit });
                Ok(n)
            })(),
            Stmt::Commit(false) => self.simple(Packet::Commit(h)).map(|_| 0),
            Stmt::Rollback(false) => self.simple(Packet::Rollback(h)).map(|_| 0),
            Stmt::Commit(true) => self.retain(h, true).map(|_| h),
            Stmt::Rollback(true) => self.retain(h, false).map(|_| h),
            _ => return None,
        })
    }
    fn mark(&self, mon: u64, tx: u64, active: bool) {
        if let Some(a) = &self.att {
            a.db.with_att(a.id, |m| {
                if let Some(s) = m.stmts.get_mut(&mon) {
                    s.active = active;
                    s.tx = tx;
                    s.since = dt::now_utc();
                }
            });
        }
    }
    fn autocommit(&mut self, h: u32) -> Res<()> {
        if self.txs.get(&h).is_some_and(|t| t.auto) {
            self.retain(h, true)?;
        }
        Ok(())
    }

    #[allow(clippy::type_complexity)]
    fn execute(&mut self, x: Exec) -> Res<Option<(u32, Option<Vec<u8>>)>> {
        let id = self.stmt_id(x.stmt);
        let p = self.stmt(id)?.p.clone().ok_or_else(|| gds("unprepared_stmt"))?;
        if let What::Simple(s) = &p.what {
            if let Some(r) = self.control(s, x.tx) {
                return Ok(Some((r?, None)));
            }
        }
        if self.stmt(id)?.cur.is_some() && p.has_cursor() {
            return Err(dsql(-502).gds("dsql_cursor_open_err"));
        }
        let tx = self.tx(x.tx)?;
        let args = self.incoming(x.args.unwrap_or_default(), &x.fmt, &p.params)?;
        let mut p2 = p;
        let mon = self.stmt(id)?.mon;
        self.mark(mon, tx.id, true);
        let r = {
            let a = self.att()?;
            let keep = a.stmt_timeout.get();
            let own = if x.timeout > 0 { x.timeout } else { self.stmts[&id].timeout };
            if own > 0 {
                a.stmt_timeout.set(own);
                a.own_timeout.set(true);
            }
            let r = a.execute(&mut p2, &tx, args);
            a.stmt_timeout.set(keep);
            a.own_timeout.set(false);
            r
        };
        let mut cur = match r {
            Ok(c) => c,
            Err(e) => {
                self.mark(mon, 0, false);
                return Err(e);
            }
        };
        let s = self.stmt(id)?;
        s.p = Some(p2.clone());
        s.counts = cur.counts;
        if p2.has_cursor() {
            cur.name = s.name.clone();
            s.scroll = None;
            if x.scroll {
                let a = self.att()?;
                let mut rows = vec![];
                while let Some(r) = cur.next(a)? {
                    rows.push(r);
                }
                self.stmt(id)?.scroll = Some((rows, 0));
            }
            self.stmt(id)?.cur = Some(cur);
            return Ok(Some((x.tx, None)));
        }
        let row = match (&x.out, p2.cols.is_empty()) {
            (Some(f), false) => match cur.next(self.att()?)? {
                Some(r) => Some(self.single(&p2.cols, &r, f)?),
                None => None,
            },
            _ => None,
        };
        drop(cur);
        self.mark(mon, 0, false);
        self.autocommit(x.tx)?;
        Ok(Some((x.tx, row)))
    }
    fn immediate(&mut self, x: Exec, sql: &[u8]) -> Res<(u32, Option<Vec<u8>>)> {
        let sql = self.sql_text(sql)?;
        if x.tx == 0 || !self.txs.contains_key(&x.tx) {
            let (s, _) = crate::parser::parse(&sql)?;
            if let Some(r) = self.control(&s, 0) {
                return r.map(|h| (h, None));
            }
            // Instruções de sessão dispensam transação.
            if matches!(s, Stmt::SetSession(_)) {
                let a = self.att()?;
                let tx = Arc::new(a.db.begin(a.id, crate::dml::INTERNAL));
                let mut p = a.prepare(&tx, &sql)?;
                a.execute(&mut p, &tx, vec![])?;
                return Ok((0, None));
            }
        }
        let tx = self.tx(x.tx)?;
        let mut p = self.att()?.prepare(&tx, &sql)?;
        if let What::Simple(s) = &p.what {
            if let Some(r) = self.control(s, x.tx) {
                return r.map(|h| (h, None));
            }
        }
        let args = self.incoming(x.args.unwrap_or_default(), &x.fmt, &p.params)?;
        let mut c = self.att()?.execute(&mut p, &tx, args)?;
        let row = match &x.out {
            Some(f) if !p.cols.is_empty() => match c.next(self.att()?)? {
                Some(r) => Some(self.single(&p.cols, &r, f)?),
                None => None,
            },
            _ => None,
        };
        drop(c);
        self.autocommit(x.tx)?;
        Ok((x.tx, row))
    }

    fn fetch(&mut self, h: u32, fmt: Option<Vec<Fmt>>, n: usize, op: i32, pos: i32) -> Res<()> {
        let id = self.stmt_id(h);
        let s = self.stmt(id)?;
        if let Some(f) = fmt {
            s.out = f;
        }
        let fmt = s.out.clone();
        let cols = s.p.clone().ok_or_else(|| gds("unprepared_stmt"))?;
        // Um cursor com nome pode ser usado em WHERE CURRENT OF: não avança além do pedido.
        let n = if s.name.is_some() && cols.target().is_some() || op != 0 { 1 } else { n.clamp(1, 10_000) };
        let mut cur = s.cur.take().ok_or_else(|| dsql(-504).gds("dsql_cursor_not_open"))?;
        let mut left = n;
        let r = loop {
            if left == 0 {
                self.o.int(66).int(0).int(0);
                break Ok(());
            }
            let row = match &mut self.stmt(id)?.scroll {
                Some((rows, at)) => {
                    let len = rows.len() as i64;
                    let to = match op {
                        1 => *at as i64 - 1,
                        2 => 1,
                        3 => len,
                        4 if pos < 0 => len + 1 + pos as i64,
                        4 => pos as i64,
                        5 => *at as i64 + pos as i64,
                        _ => *at as i64 + 1,
                    }
                    .clamp(0, len + 1);
                    *at = to as usize;
                    Ok(if to >= 1 && to <= len { Some(rows[to as usize - 1].clone()) } else { None })
                }
                None if op != 0 => Err(gds("invalid_fetch_option").s("scroll")),
                None => match self.att() {
                    Ok(a) => cur.next(a),
                    Err(e) => Err(e),
                },
            };
            match row {
                Ok(Some(r)) => {
                    let at = self.o.b.len();
                    self.o.int(66).int(0).int(1);
                    if let Err(e) = self.put_row(&cols.cols, &r, &fmt) {
                        self.o.b.truncate(at);
                        break Err(e);
                    }
                    left -= 1;
                    // Entrega aos poucos as respostas grandes.
                    if self.o.b.len() > 1 << 20 && lock(&self.w).send(&mut self.o).is_err() {
                        break Ok(());
                    }
                }
                Ok(None) => {
                    self.o.int(66).int(if op == 1 { 100 } else { 100 }).int(0);
                    break Ok(());
                }
                Err(e) => break Err(e),
            }
        };
        let s = self.stmt(id)?;
        s.counts.sel = cur.counts.sel;
        s.cur = Some(cur);
        r
    }

    fn batch_exec(&mut self, h: u32, th: u32) -> Res<()> {
        let tx = self.tx(th)?;
        let s = self.stmt(h)?;
        let p = s.p.clone().ok_or_else(|| gds("unprepared_stmt"))?;
        let b = s.batch.as_mut().ok_or_else(|| gds("bad_batch_handle"))?;
        let rows = std::mem::take(&mut b.rows);
        let (fmt, multi, counts, detailed) = (b.fmt.clone(), b.multi, b.counts, b.detailed);
        let (mut upd, mut errs, mut plain) = (vec![], vec![], vec![]);
        let total = rows.len();
        let mut p = p;
        let mut done = 0;
        for (i, r) in rows.into_iter().enumerate() {
            let x = self.incoming(r, &fmt, &p.params).and_then(|a| self.att()?.execute(&mut p, &tx, a));
            done = i + 1;
            match x {
                Ok(c) => upd.push(c.affected() as i32),
                Err(e) => {
                    upd.push(-1);
                    if errs.len() < detailed { errs.push((i, e)) } else { plain.push(i) }
                    if !multi {
                        break;
                    }
                }
            }
        }
        let total = if multi { total } else { done };
        let o = &mut self.o;
        o.int(103).int(h as i32).int(total as i32).int(if counts { upd.len() as i32 } else { 0 }).int(errs.len() as i32).int(plain.len() as i32);
        if counts {
            upd.iter().for_each(|u| {
                o.int(*u);
            });
        }
        for (i, e) in &errs {
            o.int(*i as i32);
            put_status(o, Some(e));
        }
        plain.iter().for_each(|i| {
            o.int(*i as i32);
        });
        self.autocommit(th)
    }

    // ------------------------------------------------------------ informações

    fn info_sql(&mut self, h: u32, items: &[u8], len: usize) -> Res<Vec<u8>> {
        let id = self.stmt_id(h);
        let s = self.stmts.get(&id).ok_or_else(|| gds("bad_req_handle"))?;
        let mut b = Buf::new(len);
        let Some(p) = s.p.clone() else { return Ok(b.end()) };
        let counts = s.counts;
        let cs = self.att()?.cs.get();
        let enc = |s: &str| charset::encode(cs, s).unwrap_or_else(|| s.as_bytes().to_vec());
        let binds: Vec<OutCol> = p.params.iter().enumerate().map(|(i, d)| {
            let mut c = crate::compile::out_col("", "", *d);
            if let Some((r, f)) = p.array_params.get(&i) {
                (c.relation, c.name) = (r.clone(), f.clone());
            }
            c
        }).collect();
        let mut vars: Option<&[OutCol]> = None;
        let mut start = 0usize;
        let mut i = 0;
        while i < items.len() && !b.full {
            let it = items[i];
            i += 1;
            match it {
                1 => break,
                4 | 5 => {
                    vars = Some(if it == 4 { &p.cols } else { &binds });
                    b.raw(&[it]);
                }
                20 => {
                    let n = *items.get(i).unwrap_or(&0) as usize;
                    start = items.get(i + 1..i + 1 + n).unwrap_or(&[]).iter().rev().fold(0, |a, x| a << 8 | *x as usize);
                    i += 1 + n;
                }
                6 => b.int(6, vars.unwrap_or(&[]).len() as i32),
                7 => {
                    let v = vars.unwrap_or(&[]);
                    b.int(7, v.len() as i32);
                    let sub: Vec<u8> = items[i..].iter().take_while(|x| **x != 8).copied().collect();
                    i += sub.len() + 1;
                    for (k, c) in v.iter().enumerate().skip(start.max(1) - 1) {
                        let t = self.seen(&c.desc);
                        let mut one = Buf::new(usize::MAX);
                        for x in &sub {
                            match *x {
                                9 => one.int(9, k as i32 + 1),
                                11 => one.int(11, t.ty),
                                12 => one.int(12, t.sub),
                                13 => one.int(13, t.scale),
                                14 => one.int(14, t.len),
                                15 => one.int(15, t.ty & 1),
                                16 => one.put(16, &enc(&c.name)),
                                17 => one.put(17, &enc(&c.relation)),
                                18 => one.put(18, &enc(&c.owner)),
                                19 => one.put(19, &enc(&c.alias)),
                                25 => one.put(25, &enc(&c.rel_alias)),
                                x => one.error(x),
                            }
                        }
                        one.raw(&[8]);
                        b.raw(&one.b);
                        if b.full {
                            break;
                        }
                    }
                    start = 0;
                }
                8 => {}
                21 => b.int(21, p.kind as i32),
                22 => b.put(22, &enc(&p.plan())),
                26 => b.put(26, &enc(&p.explain())),
                23 => {
                    let mut r = Buf::new(usize::MAX);
                    r.int(15, counts.upd as i32);
                    r.int(16, counts.del as i32);
                    r.int(13, counts.sel as i32);
                    r.int(14, counts.ins as i32);
                    b.put(23, &r.end());
                }
                24 => b.int(24, p.has_cursor() as i32),
                27 => b.int(27, if p.has_cursor() { 3 } else { 2 }),
                28 => b.int(28, self.stmts[&id].timeout as i32),
                29 => b.int(29, self.att()?.stmt_timeout.get() as i32),
                30 => b.int(30, 8),
                _ => b.error(it),
            }
        }
        Ok(b.end())
    }

    fn info_db(&self, items: &[u8], len: usize) -> Res<Vec<u8>> {
        let a = self.att()?;
        let db = &a.db;
        let cat = a.catalog();
        let mut b = Buf::new(len);
        let (oat, next, _) = db.counters();
        let host = || std::fs::read_to_string("/etc/hostname").unwrap_or_default().trim().to_string();
        let size = db.file_size();
        let mem = std::fs::read_to_string("/proc/self/statm").ok().and_then(|t| t.split(' ').nth(1).and_then(|x| x.parse::<i64>().ok())).unwrap_or(0) * 4096;
        let version = |b: &mut Buf, i: u8, s: &str| {
            let mut v = vec![1, s.len() as u8];
            v.extend(s.as_bytes());
            b.put(i, &v);
        };
        for &i in items {
            if b.full {
                break;
            }
            match i {
                1 => break,
                4 => {
                    let p = db.path.display().to_string();
                    let h = host();
                    let mut v = vec![2, p.len().min(255) as u8];
                    v.extend(&p.as_bytes()[..p.len().min(255)]);
                    v.push(h.len() as u8);
                    v.extend(h.as_bytes());
                    b.put(4, &v);
                }
                5..=8 => b.int(i, 0),
                11 => b.put(11, &[1, 66, 1]),
                12 => version(&mut b, 12, "LI-V6.3.5.0 Firebird 5.0"),
                103 => version(&mut b, 103, VERSION),
                13 => b.put(13, &[1, 6]),
                14 => b.int(14, 8192),
                15 | 61 => b.int(i, 2048),
                16 => lock(&db.limbo).keys().for_each(|id| b.int(16, *id as i32)),
                17 | 18 => b.big(i, mem),
                21 | 64 => b.int(i, (size / 8192 + 1) as i32),
                22 => b.int(22, a.id as i32),
                23..=30 => b.put(i, &[]),
                31 => b.int(31, 20000),
                32 => b.int(32, 13),
                33 => b.int(33, 1),
                34 => b.int(34, 0),
                52 => b.put(52, &[db.sync as u8]),
                53 => {
                    for (_, m) in db.attachments() {
                        let mut v = vec![m.user.len() as u8];
                        v.extend(m.user.as_bytes());
                        b.put(53, &v);
                    }
                }
                54..=60 | 109 => b.int(i, 0),
                62 => b.put(62, &[3]),
                63 => b.put(63, &[0]),
                101 => b.int(101, cat.charset as i32),
                102 => b.int(102, 14),
                104 => b.big(104, oat as i64 - 1),
                105 | 106 => b.big(i, oat as i64),
                107 => b.big(107, next as i64),
                108 => b.int(108, 4),
                110 => b.int(110, lock(&db.active).len() as i32),
                111 => {
                    let mut v = cat.created.0.to_le_bytes().to_vec();
                    v.extend(cat.created.1.to_le_bytes());
                    b.put(111, &v);
                }
                112 => b.big(112, size as i64),
                116..=123 | 129..=131 | 134..=136 => b.int(i, 0),
                124 => b.int(124, 240),
                125 => b.int(125, 16),
                132 => b.int(132, 2),
                137 => b.put(137, &self.login.proto.to_le_bytes()),
                140 => b.put(140, a.client.crypt.as_bytes()),
                // Várias instruções e transações, reinício da sessão, consistência de leitura, prazo e
                // instruções que sobrevivem à transação.
                141 => b.put(141, &[1, 2, 4, 5, 6, 7]),
                144 => b.put(144, cat.guid.as_bytes()),
                147 => b.put(147, a.user.as_bytes()),
                148 => b.put(148, a.role.borrow().as_bytes()),
                149 => b.int(149, 1),
                _ => b.error(i),
            }
        }
        Ok(b.end())
    }

    // ------------------------------------------------------------ serviços

    fn service_info(&mut self, items: &[u8], len: usize) -> Vec<u8> {
        let mut b = Buf::new(len.max(16));
        let text = |s: &str| {
            let mut v = (s.len() as u16).to_le_bytes().to_vec();
            v.extend(s.as_bytes());
            v
        };
        for &i in items {
            match i {
                1 => break,
                54 => b.raw(&[54, 2, 0, 0, 0]),
                55 => b.raw(&[&[55][..], &text(VERSION)].concat()),
                56 => b.raw(&[&[56][..], &text("Firebird/Linux/AMD/Intel/x64")].concat()),
                57 => b.raw(&[57, 0, 0, 0, 0]),
                58 => b.raw(&[&[58][..], &text("security.json")].concat()),
                59..=61 => b.raw(&[&[i][..], &text(&self.srv.cfg.data_dir.display().to_string())].concat()),
                67 => b.raw(&[67, !self.svc.is_empty() as u8, 0, 0, 0]),
                50 => {
                    let m = lock(&self.srv.dbs);
                    let open: Vec<_> = m.values().filter(|o| o.atts > 0).collect();
                    let mut v = vec![50, 5];
                    v.extend((open.iter().map(|o| o.atts).sum::<usize>() as u32).to_le_bytes());
                    v.push(6);
                    v.extend((open.len() as u32).to_le_bytes());
                    for o in open {
                        v.push(106);
                        v.extend(text(&o.db.path.display().to_string()));
                    }
                    v.push(127);
                    b.raw(&v);
                }
                62 => {
                    let n = self.svc.iter().position(|c| *c == b'\n').map_or(self.svc.len(), |p| p + 1);
                    let l: Vec<u8> = self.svc.drain(..n).filter(|c| *c != b'\n').collect();
                    b.raw(&[&[62][..], &text(&String::from_utf8_lossy(&l))].concat());
                }
                63 | 68 => {
                    let n = self.svc.len().min(len.saturating_sub(8)).min(65000);
                    let d: Vec<u8> = self.svc.drain(..n).collect();
                    let mut v = vec![i];
                    v.extend((d.len() as u16).to_le_bytes());
                    v.extend(d);
                    b.raw(&v);
                    if !self.svc.is_empty() {
                        b.raw(&[2]);
                        return b.b;
                    }
                }
                _ => {}
            }
        }
        b.end()
    }
    fn service_start(&mut self, spb: &[u8]) -> Res<()> {
        let action = *spb.first().ok_or_else(|| gds("bad_spb_form"))?;
        let mut m: HashMap<u8, Vec<u8>> = HashMap::new();
        let mut i = 1;
        while i < spb.len() {
            let t = spb[i];
            // Textos têm tamanho de dois bytes; números ocupam quatro.
            let text = match action {
                4..=7 | 29 => matches!(t, 5..=8 | 10..=12 | 125),
                1 => matches!(t, 5 | 8 | 14..=20),
                2 => matches!(t, 5 | 8 | 13..=20),
                20 | 21 => matches!(t, 6 | 7),
                11 => t == 64,
                30 => matches!(t, 1..=4),
                _ => false,
            };
            let (from, n) = if t == 107 {
                (i + 1, 0)
            } else if t == 12 && action == 2 {
                (i + 1, 1)
            } else if text || matches!(t, 105 | 106) {
                let Some(l) = spb.get(i + 1..i + 3) else { break };
                (i + 3, u16::from_le_bytes([l[0], l[1]]) as usize)
            } else {
                (i + 1, 4)
            };
            m.insert(t, spb.get(from..from + n).unwrap_or(&[]).to_vec());
            i = from + n;
        }
        if matches!(action, 1 | 2) && !m.contains_key(&106) {
            m.extend(gbak_line(&self.line)?);
        }
        let text = |t: u8| m.get(&t).map(|v| lossy(v));
        let num = |t: u8| m.get(&t).map_or(0, |v| v.iter().rev().fold(0u32, |a, x| a << 8 | *x as u32));
        let need_admin = || {
            let sec = &self.srv.sec;
            let ok = sec.is_admin(&sec.server_user(&self.login.method, &self.login.user)?);
            if ok { Ok(()) } else { Err(gds("adm_task_denied")) }
        };
        self.svc.clear();
        match action {
            // Usuários: nome 7, senha 8?, nomes 10 a 12, administrador 13.
            4 | 6 => {
                need_admin()?;
                let u = crate::ast::UserDef {
                    name: ident_case(&text(7).unwrap_or_default()), password: text(8), first: text(10).map(Some), middle: text(11).map(Some), last: text(12).map(Some),
                    active: None, admin: m.get(&13).map(|v| v.first() == Some(&1)), tags: vec![],
                };
                self.srv.sec.apply(if action == 4 { crate::ast::Mode::Create } else { crate::ast::Mode::Alter }, &u)
            }
            5 => {
                need_admin()?;
                self.srv.sec.remove(&ident_case(&text(7).unwrap_or_default()))
            }
            7 | 29 => {
                need_admin()?;
                let only = text(7).map(|n| ident_case(&n));
                for u in self.srv.sec.list() {
                    if only.as_ref().is_some_and(|o| *o != u.name) {
                        continue;
                    }
                    let mut put = |t: u8, s: &str| {
                        self.svc.push_back(t);
                        self.svc.extend((s.len() as u16).to_le_bytes());
                        self.svc.extend(s.as_bytes());
                    };
                    put(7, &u.name);
                    put(10, u.first.as_deref().unwrap_or(""));
                    put(11, u.middle.as_deref().unwrap_or(""));
                    put(12, u.last.as_deref().unwrap_or(""));
                    self.svc.push_back(9);
                    self.svc.extend(0u32.to_le_bytes());
                    self.svc.push_back(6);
                    self.svc.extend(0u32.to_le_bytes());
                    if action == 29 {
                        self.svc.push_back(13);
                        self.svc.extend((u.admin as u32).to_le_bytes());
                    }
                }
                Ok(())
            }
            1 | 20 => {
                need_admin()?;
                if action == 20 && num(5) != 0 {
                    return unsupported("incremental nbackup levels");
                }
                let (from, to) = (text(106).unwrap_or_default(), text(if action == 1 { 5 } else { 6 }).unwrap_or_default());
                if action == 1 && num(108) & TO_FIREBIRD != 0 {
                    let owner = self.srv.sec.server_user(&self.login.method, &self.login.user)?;
                    let log = self.srv.export(&from, &to, num(108) & 4 != 0, num(108) & AS_SCRIPT != 0, &owner)?;
                    if m.contains_key(&107) {
                        self.svc.extend(format!("gbak:readied database {from} for backup\ngbak:creating file {to}\n{log}gbak:closing file, committing, and finishing\n").into_bytes());
                    } else {
                        log.lines().filter(|l| l.contains(" WARNING:")).for_each(|l| self.svc.extend(format!("{l}\n").into_bytes()));
                    }
                    return Ok(());
                }
                let p = self.srv.path(&to)?;
                if p.exists() && !is_ours(&p) {
                    return Err(gds("random").s(format!("{to} exists and is not an RSQL backup")));
                }
                let db = self.srv.open(&from)?;
                let r = if db.path == p { Err(gds("random").s("cannot back up a database onto itself")) } else { db.backup(&p) };
                let mut o = format!("gbak:readied database {from} for backup\ngbak:creating file {to}\n");
                o += &report("writing", &db.catalog());
                o += "gbak:closing file, committing, and finishing\n";
                self.srv.release(&db);
                r?;
                if m.contains_key(&107) {
                    self.svc.extend(o.into_bytes());
                }
                Ok(())
            }
            2 | 21 => {
                need_admin()?;
                let (from, to) = (text(if action == 2 { 5 } else { 6 }).unwrap_or_default(), text(106).unwrap_or_default());
                let f = num(108);
                let opts = RestoreOpts { replace: f & 0x1000 != 0, meta_only: f & 4 != 0, idle_indexes: f & 0x100 != 0 };
                let owner = self.srv.sec.server_user(&self.login.method, &self.login.user)?;
                let (db, log) = self.srv.restore(&from, &to, &opts, &owner)?;
                let mut o = format!("gbak:opened file {from}\ngbak:created database {to}\n");
                o += &if log.is_empty() { report("restoring", &db.catalog()) } else { log.clone() };
                o += "gbak:finishing, closing, and going home\n";
                self.srv.release(&db);
                if m.contains_key(&107) {
                    self.svc.extend(o.into_bytes());
                } else {
                    // Os avisos aparecem sempre.
                    log.lines().filter(|l| l.contains(" WARNING:")).for_each(|l| self.svc.extend(format!("{l}\n").into_bytes()));
                }
                Ok(())
            }
            // Verificação e limpeza: a leitura do arquivo já confere as somas de verificação.
            3 | 30 => {
                need_admin()?;
                let db = self.srv.open(&text(106).unwrap_or_default())?;
                db.collect(usize::MAX);
                let r = db.checkpoint();
                self.srv.release(&db);
                r
            }
            11 => {
                need_admin()?;
                let name = text(106).unwrap_or_default();
                let db = self.srv.open(&name)?;
                self.svc.extend(db.statistics().into_bytes());
                self.srv.release(&db);
                Ok(())
            }
            // Não há arquivo de log: as falhas vão para a saída de erro do processo.
            12 => need_admin(),
            _ => unsupported("this service action"),
        }
    }
}

fn parse_tpb(b: &[u8]) -> Res<(TxOpts, bool)> {
    let mut o = TxOpts::default();
    let mut auto = false;
    let mut i = 1;
    let bad = || gds("bad_tpb_form");
    if !b.is_empty() && !matches!(b[0], 1 | 3) {
        return Err(gds("bad_tpb_form").gds("wrotpbver"));
    }
    while i < b.len() {
        let t = b[i];
        i += 1;
        let mut arg = || -> Res<u32> {
            let n = *b.get(i).ok_or_else(bad)? as usize;
            let v = b.get(i + 1..i + 1 + n).ok_or_else(bad)?;
            i += 1 + n;
            Ok(v.iter().rev().fold(0, |a, x| a << 8 | *x as u32))
        };
        match t {
            1 => o.isolation = Isolation::TableStability,
            2 => o.isolation = Isolation::Snapshot,
            3..=5 => {}
            6 => o.wait = Some(true),
            7 => o.wait = Some(false),
            8 => o.read_only = true,
            9 => o.read_only = false,
            10 | 11 | 23 => {
                arg()?;
            }
            15 => o.isolation = Isolation::ReadCommitted { rec_version: true, consistency: true },
            16 => auto = true,
            17..=19 | 22 | 14 => {}
            20 => o.no_auto_undo = true,
            21 => o.lock_timeout = Some(arg()?),
            _ => return Err(bad()),
        }
    }
    Ok((o, auto))
}

/// Buffer de itens de informação com tamanho limitado pelo cliente.
struct Buf {
    b: Vec<u8>,
    max: usize,
    full: bool,
}
impl Buf {
    fn new(max: usize) -> Buf {
        Buf { b: vec![], max, full: false }
    }
    fn raw(&mut self, v: &[u8]) {
        if self.full {
            return;
        }
        if self.b.len().saturating_add(v.len() + 1) > self.max {
            self.full = true;
            self.b.push(2);
        } else {
            self.b.extend_from_slice(v);
        }
    }
    fn put(&mut self, item: u8, v: &[u8]) {
        let n = v.len().min(65535);
        let mut x = vec![item];
        x.extend((n as u16).to_le_bytes());
        x.extend(&v[..n]);
        self.raw(&x);
    }
    fn int(&mut self, item: u8, v: i32) {
        self.put(item, &v.to_le_bytes());
    }
    /// Número em quatro bytes, ou oito quando não couber.
    fn big(&mut self, item: u8, v: i64) {
        match i32::try_from(v) {
            Ok(v) => self.int(item, v),
            Err(_) => self.put(item, &v.to_le_bytes()),
        }
    }
    fn error(&mut self, item: u8) {
        let mut v = vec![item];
        v.extend(335544341i32.to_le_bytes());
        self.put(3, &v);
    }
    fn end(mut self) -> Vec<u8> {
        if !self.full {
            self.b.push(1);
        }
        self.b
    }
}
