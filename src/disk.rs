//! Parte em disco do armazenamento: a base, com os registros até o último checkpoint, o
//! cache de blocos já decodificados e os arquivos temporários de ordenações e junções.
//!
//! A base é uma árvore B com cópia na escrita (crate `redb`), precedida de um cabeçalho do
//! RSQL. Os registros ficam em blocos de números consecutivos; blobs grandes ficam à parte e
//! só são lidos quando alguém pede o conteúdo.

use crate::error::*;
use crate::store::{lock, put_row_with, put_u32, put_u64, Rd};
use crate::value::*;
use redb::{BackendError, Database, ReadOnlyTable, ReadTransaction, ReadableDatabase, ReadableTable, StorageBackend, TableDefinition, WriteTransaction};
use std::cmp::Ordering;
use std::collections::{BinaryHeap, HashMap, VecDeque};
use std::fs::{File, OpenOptions};
use std::io::{BufReader, BufWriter, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering as AO};
use std::sync::{Arc, Mutex, OnceLock, Weak};

/// Formato antigo, com o banco inteiro em um instantâneo, e o atual.
pub const MAGIC_V1: &[u8; 8] = b"RSQLDB01";
pub const MAGIC: &[u8; 8] = b"RSQLDB02";
/// Espaço reservado antes da árvore.
const HEADER: u64 = 4096;
/// Registros por bloco.
pub const BLOCK: u64 = 64;
/// Blobs a partir deste tamanho ficam fora do bloco.
const BIG: usize = 1024;

pub type BytesTab = ReadOnlyTable<&'static [u8], ()>;
pub type BlockTab = ReadOnlyTable<u64, &'static [u8]>;

pub fn blocks_def(name: &str) -> TableDefinition<'_, u64, &'static [u8]> {
    TableDefinition::new(name)
}
pub fn keys_def(name: &str) -> TableDefinition<'_, &'static [u8], ()> {
    TableDefinition::new(name)
}
const META: TableDefinition<&str, &[u8]> = TableDefinition::new("meta");

/// Converte as falhas da árvore, que têm um tipo por operação.
pub fn io<E: Into<redb::Error>>(e: E) -> Error {
    gds("io_error").s("file access").s("database").gds("random").s(e.into().to_string())
}

/// Orçamento de memória dos bancos abertos, em bytes.
static BUDGET: AtomicUsize = AtomicUsize::new(512 << 20);
pub fn set_cache(bytes: usize) {
    BUDGET.store(bytes.max(16 << 20), AO::Relaxed);
}
/// Parte do orçamento para blocos decodificados.
pub fn cache_size() -> usize {
    BUDGET.load(AO::Relaxed) / 4 * 3
}
/// Memória de cada ordenação ou junção antes de recorrer ao disco.
pub fn work_mem() -> usize {
    BUDGET.load(AO::Relaxed) / 8
}

static TX_MEMORY: AtomicUsize = AtomicUsize::new(0);
pub fn set_tx_memory(bytes: usize) {
    TX_MEMORY.store(bytes.max(1 << 20), AO::Relaxed);
}
/// Limite das mudanças não confirmadas; sem configuração, três quartos da memória da máquina ou
/// do contêiner, descontado o cache.
pub fn tx_memory() -> usize {
    match TX_MEMORY.load(AO::Relaxed) {
        0 => {
            let n = (machine_memory() / 4 * 3).saturating_sub(BUDGET.load(AO::Relaxed)).max(64 << 20);
            TX_MEMORY.store(n, AO::Relaxed);
            n
        }
        n => n,
    }
}
fn machine_memory() -> usize {
    let read = |p: &str| std::fs::read_to_string(p).unwrap_or_default();
    let mut m = 4 << 30;
    if let Some(kb) = read("/proc/meminfo").lines().find_map(|l| l.strip_prefix("MemTotal:")?.trim().strip_suffix("kB")?.trim().parse::<usize>().ok()) {
        m = kb << 10;
    }
    for l in read("/proc/self/cgroup").lines() {
        let mut f = l.splitn(3, ':').skip(1);
        let (Some(kind), Some(path)) = (f.next(), f.next()) else { continue };
        let (root, file) = match kind {
            "" => ("/sys/fs/cgroup", "memory.max"),
            k if k.split(',').any(|k| k == "memory") => ("/sys/fs/cgroup/memory", "memory.limit_in_bytes"),
            _ => continue,
        };
        // Dentro de um contêiner, o próprio grupo costuma aparecer na raiz.
        for p in [format!("{root}{path}/{file}"), format!("{root}/{file}")] {
            if let Ok(n) = read(&p).trim().parse::<usize>() {
                m = m.min(n);
            }
        }
    }
    m
}

// ---------------------------------------------------------------- arquivo

#[derive(Debug)]
struct Backend(File);

#[cfg(unix)]
fn pread(f: &File, b: &mut [u8], at: u64) -> std::io::Result<()> {
    std::os::unix::fs::FileExt::read_exact_at(f, b, at)
}
#[cfg(unix)]
fn pwrite(f: &File, b: &[u8], at: u64) -> std::io::Result<()> {
    std::os::unix::fs::FileExt::write_all_at(f, b, at)
}
#[cfg(windows)]
fn pread(f: &File, mut b: &mut [u8], mut at: u64) -> std::io::Result<()> {
    while !b.is_empty() {
        let n = std::os::windows::fs::FileExt::seek_read(f, b, at)?;
        if n == 0 {
            return Err(std::io::ErrorKind::UnexpectedEof.into());
        }
        b = &mut b[n..];
        at += n as u64;
    }
    Ok(())
}
#[cfg(windows)]
fn pwrite(f: &File, mut b: &[u8], mut at: u64) -> std::io::Result<()> {
    while !b.is_empty() {
        let n = std::os::windows::fs::FileExt::seek_write(f, b, at)?;
        b = &b[n..];
        at += n as u64;
    }
    Ok(())
}

impl StorageBackend for Backend {
    fn len(&self) -> Result<u64, BackendError> {
        self.0.metadata().map(|m| m.len().saturating_sub(HEADER)).map_err(BackendError::Io)
    }
    fn read(&self, at: u64, out: &mut [u8]) -> Result<(), BackendError> {
        pread(&self.0, out, at + HEADER).map_err(BackendError::Io)
    }
    fn set_len(&self, n: u64) -> Result<(), BackendError> {
        self.0.set_len(n + HEADER).map_err(BackendError::Io)
    }
    fn sync_data(&self) -> Result<(), BackendError> {
        self.0.sync_data().map_err(BackendError::Io)
    }
    fn write(&self, at: u64, data: &[u8]) -> Result<(), BackendError> {
        pwrite(&self.0, data, at + HEADER).map_err(BackendError::Io)
    }
}

/// Versão do formato do arquivo, ou `None` se ele não é um banco do RSQL.
pub fn format_of(p: &Path) -> Option<u8> {
    let mut b = [0u8; 8];
    File::open(p).and_then(|mut f| f.read_exact(&mut b)).ok()?;
    match &b {
        MAGIC_V1 => Some(1),
        MAGIC => Some(2),
        _ => None,
    }
}

// ---------------------------------------------------------------- base

/// Blob gravado na base, lido sob demanda.
#[derive(Debug)]
pub struct BlobRef {
    base: Weak<Base>,
    tab: u32,
    pub id: u64,
    pub len: usize,
}
impl BlobRef {
    pub fn read(&self) -> Res<Vec<u8>> {
        let base = self.base.upgrade().ok_or_else(|| gds("bad_segstr_id"))?;
        let t = base.reader()?.open_table(blocks_def(&format!("o{}", self.tab))).map_err(io)?;
        let v = t.get(self.id).map_err(io)?.ok_or_else(|| gds("bad_segstr_id"))?;
        Ok(v.value().to_vec())
    }
}

/// Coisas que só o checkpoint e a construção de índices alteram, um por vez.
#[derive(Default)]
pub struct State {
    pub next_blob: u64,
    /// Blobs que nenhum registro da base usa mais: tabela e número.
    pub dead: Vec<(u32, u64)>,
}

#[derive(Debug)]
pub struct Base {
    uid: u64,
    db: Mutex<Option<Database>>,
    blobs: Mutex<HashMap<(u32, u64), Weak<BlobRef>>>,
}

impl Base {
    pub fn create(path: &Path) -> Res<Arc<Base>> {
        let mut f = OpenOptions::new().read(true).write(true).create(true).truncate(true).open(path)?;
        f.write_all(MAGIC)?;
        f.set_len(HEADER)?;
        Self::with(f)
    }
    pub fn open(path: &Path) -> Res<Arc<Base>> {
        Self::with(OpenOptions::new().read(true).write(true).open(path)?)
    }
    fn with(f: File) -> Res<Arc<Base>> {
        static UID: AtomicU64 = AtomicU64::new(1);
        let mut b = Database::builder();
        b.set_cache_size(BUDGET.load(AO::Relaxed) / 4);
        let db = b.create_with_backend(Backend(f)).map_err(io)?;
        Ok(Arc::new(Base { uid: UID.fetch_add(1, AO::Relaxed), db: Mutex::new(Some(db)), blobs: Mutex::default() }))
    }
    pub fn reader(&self) -> Res<ReadTransaction> {
        lock(&self.db).as_ref().ok_or_else(|| gds("unavailable"))?.begin_read().map_err(io)
    }
    pub fn writer(&self) -> Res<WriteTransaction> {
        let mut w = lock(&self.db).as_ref().ok_or_else(|| gds("unavailable"))?.begin_write().map_err(io)?;
        // Dispensa percorrer o arquivo inteiro ao abrir depois de uma queda.
        w.set_quick_repair(true);
        Ok(w)
    }
    /// Fecha o arquivo; leituras posteriores falham.
    pub fn close(&self) {
        drop(lock(&self.db).take());
        cache().purge(self.uid, None);
    }

    pub fn meta(&self) -> Res<HashMap<String, Vec<u8>>> {
        let t = self.reader()?.open_table(META).map_err(io)?;
        let mut m = HashMap::new();
        for e in t.iter().map_err(io)? {
            let (k, v) = e.map_err(io)?;
            m.insert(k.value().to_string(), v.value().to_vec());
        }
        Ok(m)
    }
    pub fn put_meta(w: &WriteTransaction, k: &str, v: &[u8]) -> Res<()> {
        w.open_table(META).map_err(io)?.insert(k, v).map_err(io)?;
        Ok(())
    }

    /// Referência única por blob, para saber quando ninguém mais o usa.
    fn blob(self: &Arc<Self>, tab: u32, id: u64, len: usize) -> Arc<BlobRef> {
        let mut m = lock(&self.blobs);
        if let Some(b) = m.get(&(tab, id)).and_then(Weak::upgrade) {
            return b;
        }
        if m.len() > 1024 && m.len() == m.capacity() {
            m.retain(|_, w| w.strong_count() > 0);
        }
        let b = Arc::new(BlobRef { base: Arc::downgrade(self), tab, id, len });
        m.insert((tab, id), Arc::downgrade(&b));
        b
    }
    pub fn in_use(&self, tab: u32, id: Option<u64>) -> bool {
        let m = lock(&self.blobs);
        match id {
            Some(id) => m.get(&(tab, id)).is_some_and(|w| w.strong_count() > 0),
            None => m.iter().any(|(k, w)| k.0 == tab && w.strong_count() > 0),
        }
    }

    pub fn decode(self: &Arc<Self>, tab: u32, b: &[u8]) -> Res<Vec<(u64, Row)>> {
        let mut out = Vec::with_capacity(BLOCK as usize);
        let mut r = Rd(b);
        let mut blob = |id, len, sub, cs| Some(Blob::stored(sub, cs, self.blob(tab, id, len)));
        while !r.0.is_empty() {
            let e = r.u8().zip(r.row_with(&mut blob)).ok_or_else(|| gds("db_corrupt").s("record block"))?;
            out.push((e.0 as u64, e.1));
        }
        Ok(out)
    }
    /// Codifica um bloco. Blobs grandes novos vão para `store`; os que o registro já tinha
    /// (`kept`) continuam onde estão.
    pub fn encode(
        self: &Arc<Self>, tab: u32, rows: &std::collections::BTreeMap<u64, Row>, kept: &std::collections::HashSet<(u64, u64)>,
        next: &mut u64, store: &mut impl FnMut(u64, &[u8]) -> Res<()>, used: &mut std::collections::HashSet<(u64, u64)>,
    ) -> Res<Vec<u8>> {
        let mut out = vec![];
        for (n, row) in rows {
            out.push(*n as u8);
            put_row_with(&mut out, row, &mut |b| {
                if let Some(r) = b.stored_as().filter(|r| r.tab == tab && std::ptr::eq(r.base.as_ptr(), Arc::as_ptr(self)) && kept.contains(&(*n, r.id))) {
                    used.insert((*n, r.id));
                    return Ok(Some(r.id));
                }
                if b.len() < BIG {
                    return Ok(None);
                }
                *next += 1;
                store(*next, &b.data()?)?;
                Ok(Some(*next))
            })?;
        }
        Ok(out)
    }

    /// Bloco `b`, do cache ou do disco.
    pub fn block(self: &Arc<Self>, tab: u32, t: &BlockTab, b: u64) -> Res<Option<Arc<Block>>> {
        if let Some(x) = cache().get(&(self.uid, tab, b)) {
            return Ok(Some(x));
        }
        let Some(v) = t.get(b).map_err(io)? else { return Ok(None) };
        self.load(tab, b, v.value()).map(Some)
    }
    /// Primeiro bloco a partir de `b`.
    pub fn block_from(self: &Arc<Self>, tab: u32, t: &BlockTab, b: u64) -> Res<Option<(u64, Arc<Block>)>> {
        if let Some(x) = cache().get(&(self.uid, tab, b)) {
            return Ok(Some((b, x)));
        }
        let Some(e) = t.range(b..).map_err(io)?.next() else { return Ok(None) };
        let (k, v) = e.map_err(io)?;
        let k = k.value();
        if k != b {
            if let Some(x) = cache().get(&(self.uid, tab, k)) {
                return Ok(Some((k, x)));
            }
        }
        Ok(Some((k, self.load(tab, k, v.value())?)))
    }
    fn load(self: &Arc<Self>, tab: u32, b: u64, v: &[u8]) -> Res<Arc<Block>> {
        let mut rows = self.decode(tab, v)?;
        rows.iter_mut().for_each(|r| r.0 += b * BLOCK);
        let size = 64 + rows.iter().map(|r| row_size(&r.1) + 24).sum::<usize>();
        let x = Arc::new(Block { rows });
        cache().put((self.uid, tab, b), x.clone(), size);
        Ok(x)
    }
    /// Esquece blocos regravados. Exige que ninguém esteja lendo a tabela.
    pub fn forget(&self, tab: u32, blocks: &[u64]) {
        blocks.iter().for_each(|b| cache().remove(&(self.uid, tab, *b)));
    }
    pub fn forget_table(&self, tab: u32) {
        cache().purge(self.uid, Some(tab));
    }
}
impl Drop for Base {
    fn drop(&mut self) {
        cache().purge(self.uid, None);
    }
}

// ---------------------------------------------------------------- cache

pub struct Block {
    pub rows: Vec<(u64, Row)>,
}
impl Block {
    pub fn get(&self, recno: u64) -> Option<&Row> {
        self.rows.binary_search_by_key(&recno, |r| r.0).ok().map(|i| &self.rows[i].1)
    }
}

/// Memória aproximada de um registro.
pub fn row_size(r: &Row) -> usize {
    let extra = |v: &Value| match v {
        Value::Str(s) => s.len() + 16,
        Value::Bytes(b) => b.len() + 16,
        Value::Blob(b) => 96 + if b.stored_as().is_some() { 0 } else { b.len() },
        _ => 0,
    };
    16 + r.iter().map(|v| std::mem::size_of::<Value>() + extra(v)).sum::<usize>()
}

type Key = (u64, u32, u64);
struct Slot {
    block: Arc<Block>,
    size: usize,
    used: bool,
}
#[derive(Default)]
struct Shard {
    map: HashMap<Key, Slot>,
    /// Ordem de entrada. Quem foi usado desde a última passagem ganha outra volta.
    ring: VecDeque<Key>,
    bytes: usize,
}
const SHARDS: usize = 16;
#[derive(Default)]
struct Cache([Mutex<Shard>; SHARDS]);

fn cache() -> &'static Cache {
    static C: OnceLock<Cache> = OnceLock::new();
    C.get_or_init(Cache::default)
}
impl Cache {
    fn shard(&self, k: &Key) -> &Mutex<Shard> {
        &self.0[(k.2 ^ k.1 as u64 ^ k.0) as usize % SHARDS]
    }
    fn get(&self, k: &Key) -> Option<Arc<Block>> {
        let mut s = lock(self.shard(k));
        let e = s.map.get_mut(k)?;
        e.used = true;
        Some(e.block.clone())
    }
    fn put(&self, k: Key, block: Arc<Block>, size: usize) {
        let max = cache_size() / SHARDS;
        let mut g = lock(self.shard(&k));
        let s = &mut *g;
        match s.map.insert(k, Slot { block, size, used: false }) {
            Some(old) => s.bytes -= old.size,
            None => s.ring.push_back(k),
        }
        s.bytes += size;
        while s.bytes > max && s.ring.len() > 1 {
            let Some(old) = s.ring.pop_front() else { break };
            match s.map.get_mut(&old) {
                Some(e) if e.used || old == k => {
                    e.used = false;
                    s.ring.push_back(old);
                }
                Some(_) => {
                    if let Some(e) = s.map.remove(&old) {
                        s.bytes -= e.size;
                    }
                }
                None => {}
            }
        }
    }
    fn remove(&self, k: &Key) {
        let mut s = lock(self.shard(k));
        if let Some(e) = s.map.remove(k) {
            s.bytes -= e.size;
            // A posição na fila sai junto, para que o bloco possa voltar sem repetição.
            s.ring.retain(|x| x != k);
        }
    }
    fn purge(&self, uid: u64, tab: Option<u32>) {
        for s in &self.0 {
            let mut g = lock(s);
            let s = &mut *g;
            let hit = |k: &Key| k.0 == uid && tab.is_none_or(|t| t == k.1);
            let mut freed = 0;
            s.map.retain(|k, e| {
                let h = hit(k);
                if h {
                    freed += e.size;
                }
                !h
            });
            s.bytes -= freed;
            s.ring.retain(|k| !hit(k));
        }
    }
}

// ---------------------------------------------------------------- arquivos temporários

/// Cria um arquivo já sem nome, que some com o processo.
fn temp_file(dir: &Path) -> Res<File> {
    static N: AtomicU64 = AtomicU64::new(0);
    let p: PathBuf = dir.join(format!(".rsql-{}-{}.tmp", std::process::id(), N.fetch_add(1, AO::Relaxed)));
    let f = OpenOptions::new().read(true).write(true).create_new(true).open(&p)?;
    let _ = std::fs::remove_file(&p);
    Ok(f)
}

pub struct Run {
    f: BufReader<File>,
    key: Vec<u8>,
    val: Vec<u8>,
    seq: usize,
}
impl Run {
    fn advance(&mut self) -> Res<bool> {
        let mut h = [0u8; 8];
        match self.f.read_exact(&mut h) {
            Err(e) if e.kind() == std::io::ErrorKind::UnexpectedEof => return Ok(false),
            r => r?,
        }
        let n = |i: usize| u32::from_le_bytes([h[i], h[i + 1], h[i + 2], h[i + 3]]) as usize;
        self.key.resize(n(0), 0);
        self.val.resize(n(4), 0);
        self.f.read_exact(&mut self.key)?;
        self.f.read_exact(&mut self.val)?;
        Ok(true)
    }
}
impl PartialEq for Run {
    fn eq(&self, o: &Self) -> bool {
        self.cmp(o) == Ordering::Equal
    }
}
impl Eq for Run {}
impl PartialOrd for Run {
    fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}
impl Ord for Run {
    // Invertida, porque o heap entrega o maior.
    fn cmp(&self, o: &Self) -> Ordering {
        o.key.cmp(&self.key).then(o.seq.cmp(&self.seq))
    }
}

/// Ordenação estável que passa para o disco quando excede a memória de trabalho.
pub struct Sorter<T> {
    dir: PathBuf,
    mem: Vec<(Vec<u8>, T)>,
    bytes: usize,
    runs: Vec<File>,
}
/// Itens que podem ir para um arquivo temporário.
pub trait Spill: Sized {
    type Ctx;
    fn size(&self) -> usize;
    fn put(&self, c: &mut Self::Ctx, out: &mut Vec<u8>) -> Res<()>;
    fn get(c: &Self::Ctx, b: &[u8]) -> Option<Self>;
}
impl Spill for () {
    type Ctx = ();
    fn size(&self) -> usize {
        0
    }
    fn put(&self, _: &mut (), _: &mut Vec<u8>) -> Res<()> {
        Ok(())
    }
    fn get(_: &(), _: &[u8]) -> Option<()> {
        Some(())
    }
}
pub enum Sorted<T> {
    Mem(std::vec::IntoIter<(Vec<u8>, T)>),
    Runs(BinaryHeap<Run>),
}
impl<T: Spill> Sorter<T> {
    pub fn new(dir: &Path) -> Self {
        Sorter { dir: dir.to_path_buf(), mem: vec![], bytes: 0, runs: vec![] }
    }
    pub fn push(&mut self, c: &mut T::Ctx, key: Vec<u8>, v: T) -> Res<()> {
        self.bytes += key.len() + v.size() + std::mem::size_of::<(Vec<u8>, T)>() + 16;
        self.mem.push((key, v));
        if self.bytes > work_mem() {
            self.flush(c)?;
        }
        Ok(())
    }
    fn flush(&mut self, c: &mut T::Ctx) -> Res<()> {
        self.mem.sort_by(|a, b| a.0.cmp(&b.0));
        let mut w = BufWriter::with_capacity(1 << 18, temp_file(&self.dir)?);
        let mut buf = vec![];
        for (k, v) in self.mem.drain(..) {
            buf.clear();
            v.put(c, &mut buf)?;
            write_item(&mut w, &k, &buf)?;
        }
        self.bytes = 0;
        self.runs.push(w.into_inner().map_err(|e| e.into_error())?);
        if self.runs.len() >= 64 {
            // Junta os trechos para não esgotar os descritores de arquivo.
            let mut h = merge(std::mem::take(&mut self.runs))?;
            let mut w = BufWriter::with_capacity(1 << 18, temp_file(&self.dir)?);
            while let Some(mut r) = h.pop() {
                write_item(&mut w, &r.key, &r.val)?;
                if r.advance()? {
                    h.push(r);
                }
            }
            self.runs.push(w.into_inner().map_err(|e| e.into_error())?);
        }
        Ok(())
    }
    pub fn finish(mut self, c: &mut T::Ctx) -> Res<Sorted<T>> {
        if self.runs.is_empty() {
            self.mem.sort_by(|a, b| a.0.cmp(&b.0));
            return Ok(Sorted::Mem(self.mem.into_iter()));
        }
        if !self.mem.is_empty() {
            self.flush(c)?;
        }
        Ok(Sorted::Runs(merge(self.runs)?))
    }
}
impl<T: Spill> Sorted<T> {
    pub fn next(&mut self, c: &T::Ctx) -> Res<Option<(Vec<u8>, T)>> {
        match self {
            Sorted::Mem(i) => Ok(i.next()),
            Sorted::Runs(h) => {
                let Some(mut r) = h.pop() else { return Ok(None) };
                let v = T::get(c, &r.val).ok_or_else(|| gds("db_corrupt").s("sort file"))?;
                let k = std::mem::take(&mut r.key);
                if r.advance()? {
                    h.push(r);
                }
                Ok(Some((k, v)))
            }
        }
    }
}
fn write_item(w: &mut impl Write, k: &[u8], v: &[u8]) -> Res<()> {
    w.write_all(&(k.len() as u32).to_le_bytes())?;
    w.write_all(&(v.len() as u32).to_le_bytes())?;
    w.write_all(k)?;
    w.write_all(v)?;
    Ok(())
}
fn merge(runs: Vec<File>) -> Res<BinaryHeap<Run>> {
    let mut h = BinaryHeap::new();
    for (seq, mut f) in runs.into_iter().enumerate() {
        f.seek(SeekFrom::Start(0))?;
        let mut r = Run { f: BufReader::with_capacity(1 << 17, f), key: vec![], val: vec![], seq };
        if r.advance()? {
            h.push(r);
        }
    }
    Ok(h)
}

/// Lista de acesso direto que passa para o disco quando excede a memória de trabalho.
pub struct Stash<T: Spill> {
    dir: PathBuf,
    mem: Vec<T>,
    bytes: usize,
    file: Option<BufWriter<File>>,
    ends: Vec<u64>,
}
impl<T: Spill + Clone> Stash<T> {
    pub fn new(dir: &Path) -> Self {
        Stash { dir: dir.to_path_buf(), mem: vec![], bytes: 0, file: None, ends: vec![] }
    }
    pub fn len(&self) -> usize {
        self.ends.len() + self.mem.len()
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    pub fn push(&mut self, c: &mut T::Ctx, v: T) -> Res<()> {
        self.bytes += v.size() + std::mem::size_of::<T>();
        self.mem.push(v);
        if self.bytes > work_mem() {
            if self.file.is_none() {
                self.file = Some(BufWriter::with_capacity(1 << 18, temp_file(&self.dir)?));
            }
            let Some(w) = self.file.as_mut() else { return Ok(()) };
            let mut buf = vec![];
            for v in self.mem.drain(..) {
                buf.clear();
                v.put(c, &mut buf)?;
                w.write_all(&buf)?;
                self.ends.push(self.ends.last().copied().unwrap_or(0) + buf.len() as u64);
            }
            w.flush()?;
            self.bytes = 0;
        }
        Ok(())
    }
    pub fn get(&self, c: &T::Ctx, i: usize) -> Res<T> {
        if i >= self.ends.len() {
            return Ok(self.mem[i - self.ends.len()].clone());
        }
        let from = if i == 0 { 0 } else { self.ends[i - 1] };
        let mut b = vec![0; (self.ends[i] - from) as usize];
        if let Some(f) = &self.file {
            pread(f.get_ref(), &mut b, from)?;
        }
        T::get(c, &b).ok_or_else(|| gds("db_corrupt").s("temporary file"))
    }
}

/// Registros das fontes de uma consulta. Blobs ficam na memória, porque quase sempre são
/// referências, e o arquivo guarda só a posição deles.
impl Spill for crate::exec::Saved {
    type Ctx = Vec<Arc<Blob>>;
    fn size(&self) -> usize {
        self.iter().flatten().map(|r| row_size(&r.row) + 32).sum()
    }
    fn put(&self, c: &mut Self::Ctx, out: &mut Vec<u8>) -> Res<()> {
        for r in self {
            let Some(r) = r else {
                out.push(0);
                continue;
            };
            out.push(1);
            put_u32(out, r.rel);
            put_u64(out, r.recno);
            put_row_with(out, &r.row, &mut |b| {
                c.push(b.clone());
                Ok(Some(c.len() as u64 - 1))
            })?;
        }
        Ok(())
    }
    fn get(c: &Self::Ctx, b: &[u8]) -> Option<Self> {
        let mut r = Rd(b);
        let mut out = vec![];
        while !r.0.is_empty() {
            out.push(match r.u8()? {
                0 => None,
                _ => {
                    let (rel, recno) = (r.u32()?, r.u64()?);
                    let row = r.row_with(&mut |id, _, _, _| c.get(id as usize).cloned())?;
                    Some(crate::exec::Rec { row, rel, recno })
                }
            });
        }
        Some(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn sorter_spills_and_stays_stable() {
        set_cache(16 << 20);
        let dir = std::env::temp_dir();
        let (mut c, mut s) = (vec![], Sorter::new(&dir));
        let mut x = 7u64;
        let n = 60_000u64;
        for i in 0..n {
            x = x.wrapping_mul(6364136223846793005).wrapping_add(1);
            let k = (x >> 33) % 1000;
            let row: Row = vec![Value::Int(i as i128, 0), str_val(&"x".repeat(50))].into();
            s.push(&mut c, k.to_be_bytes().to_vec(), vec![Some(crate::exec::Rec { row, rel: 1, recno: i }), None]).unwrap();
        }
        assert!(!s.runs.is_empty());
        let mut o = s.finish(&mut c).unwrap();
        let (mut last, mut seen) = ((vec![], 0), 0);
        while let Some((k, v)) = o.next(&c).unwrap() {
            let r = v[0].as_ref().unwrap().recno;
            assert!(v[1].is_none());
            assert!(k > last.0 || (k == last.0 && r > last.1) || seen == 0);
            last = (k, r);
            seen += 1;
        }
        assert_eq!(seen, n);
    }
}
