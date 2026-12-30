//! Armazenamento: base em disco com os registros até o último checkpoint, versões recentes em
//! memória (MVCC) e log de escrita antecipada (WAL).
//!
//! Um registro alterado depois do checkpoint tem em memória tudo o que alguma visão ainda pode
//! precisar dele, inclusive uma cópia da versão que está na base, e por isso encobre a base.
//! O checkpoint leva à base as versões confirmadas e tira da memória o que todos já enxergam.
//!
//! Durabilidade: `commit` só retorna após o `fsync` do WAL. Na abertura, o WAL posterior ao
//! último checkpoint é reaplicado; um registro final incompleto é descartado.
//!
//! Ordem das travas: estado da base, WAL, tabela, situação das transações.

use crate::catalog::*;
use crate::disk::{self, blocks_def, io, keys_def, Base, BlockTab, BytesTab, Sorter, BLOCK};
use crate::error::*;
use crate::value::*;
use redb::{ReadableTable, ReadableTableMetadata, TableHandle};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::fs::{File, OpenOptions};
use std::io::{BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, AtomicBool, AtomicI64, AtomicU64, Ordering as AO};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, RwLock, RwLockReadGuard};
use std::time::{Duration, Instant};

/// Calcula a chave de um índice; `None` se a condição do índice parcial exclui o registro.
pub type KeyFn = Arc<dyn Fn(&[Value]) -> Res<Option<Vec<u8>>> + Send + Sync>;

pub struct Ver {
    pub tx: u64,
    pub data: Option<Row>,
    prev: Option<Box<Ver>>,
}

pub struct IndexData {
    pub id: u32,
    pub unique: bool,
    /// Quantas colunas; a unicidade ignora chaves totalmente nulas.
    pub key: KeyFn,
    /// Chaves de todas as versões dos registros em memória.
    map: BTreeSet<(Box<[u8]>, u64)>,
    /// Chaves dos registros da base: chave seguida do número do registro.
    disk: Option<BytesTab>,
    distinct_hint: u64,
}
impl IndexData {
    fn len(&self) -> usize {
        self.map.len() + self.disk.as_ref().and_then(|d| d.len().ok()).unwrap_or(0) as usize
    }
}
/// Registros de uma tabela na base.
struct DiskTab {
    blocks: BlockTab,
    count: u64,
    /// Primeiro número de registro que não está na base.
    next: u64,
    /// Soma dos blocos, sem os blobs guardados à parte.
    bytes: u64,
}
/// O que se guarda de cada tabela além dos registros.
#[derive(Default, serde::Serialize, serde::Deserialize)]
struct TabInfo {
    count: u64,
    next: u64,
    bytes: u64,
    /// Chaves distintas de cada índice, segundo a última contagem.
    distinct: HashMap<u32, u64>,
}

#[derive(Default)]
pub struct TableData {
    id: u32,
    /// Registros com versões em memória.
    rows: BTreeMap<u64, Ver>,
    next: u64,
    /// Registros existentes, contando os que ainda não foram confirmados.
    live: u64,
    disk: Option<DiskTab>,
    indexes: Vec<IndexData>,
}

pub struct Table {
    pub id: u32,
    /// Tabelas temporárias não vão para o WAL.
    pub temp: bool,
    pub data: RwLock<TableData>,
}

/// Visão de uma transação ou instrução.
#[derive(Clone, Copy, Debug)]
pub struct Snap {
    pub tx: u64,
    pub cn: u64,
}

/// Resultado de um conflito de escrita.
pub enum Conflict {
    /// Outra transação ativa detém o registro.
    Wait(u64),
    /// Chave única disputada com uma transação ativa: transação, índice e chave.
    Busy(u64, u32, Vec<u8>),
    /// Versão confirmada mais nova que a visão.
    Update(u64),
    /// O registro já não existe.
    Gone,
    Duplicate(u32, Vec<u8>),
    Err(Error),
}
impl From<Error> for Conflict {
    fn from(e: Error) -> Self {
        Conflict::Err(e)
    }
}

/// Transação das cópias de registros da base e das exclusões que todos já enxergam.
const BASE: u64 = 0;
/// Transação das versões recuperadas do log.
const REPLAYED: u64 = 1;
/// Memória das mudanças não confirmadas de todos os bancos.
static UNCOMMITTED: AtomicUsize = AtomicUsize::new(0);
const ACTIVE: u64 = 0;
const DEAD: u64 = u64::MAX;

/// Estado das transações: número de commit, ativa ou desfeita.
#[derive(Default)]
struct Tip {
    base: u64,
    states: VecDeque<u64>,
    last_cn: u64,
}
impl Tip {
    fn state(&self, tx: u64) -> u64 {
        if tx < self.base {
            return 1;
        }
        self.states.get((tx - self.base) as usize).copied().unwrap_or(ACTIVE)
    }
    fn set(&mut self, tx: u64, s: u64) {
        if let Some(x) = self.states.get_mut((tx - self.base) as usize) {
            *x = s;
        }
    }
}

struct Wal {
    file: Option<File>,
    seq: u64,
    bytes: u64,
}

pub struct TxInfo {
    pub att: u64,
    pub mode: TxMode,
    pub started: (i32, u32),
    pub cn: u64,
}

/// Instrução visível em MON$STATEMENTS.
#[derive(Clone, Debug, Default)]
pub struct MonStmt {
    pub sql: Arc<str>,
    pub tx: u64,
    pub active: bool,
    pub since: (i32, u32),
}
/// Conexão visível em MON$ATTACHMENTS.
#[derive(Clone, Debug)]
pub struct MonAtt {
    pub user: String,
    pub method: String,
    pub role: String,
    pub client: crate::exec::Client,
    pub cs: u8,
    pub started: (i32, u32),
    pub cancel: Arc<AtomicBool>,
    pub stmts: BTreeMap<u64, MonStmt>,
}
impl MonAtt {
    pub fn busy(&self) -> bool {
        self.stmts.values().any(|s| s.active)
    }
}

pub struct Db {
    base: Option<Arc<Base>>,
    state: Mutex<disk::State>,
    /// Tabelas da base a eliminar no próximo checkpoint.
    trash: Mutex<Vec<String>>,
    /// Índices construídos na base por transações ainda não confirmadas.
    pending: Mutex<BTreeSet<u32>>,
    /// Índices eliminados: commit que os eliminou, tabela e número.
    retired: Mutex<Vec<(u64, Arc<Table>, u32)>>,
    pub atts: Mutex<BTreeMap<u64, MonAtt>>,
    pub path: PathBuf,
    tip: RwLock<Tip>,
    tables: RwLock<HashMap<u32, Arc<Table>>>,
    gens: RwLock<HashMap<u32, Arc<AtomicI64>>>,
    gens_dirty: AtomicBool,
    catalog: RwLock<Arc<Catalog>>,
    wal: Mutex<Wal>,
    /// Visões abertas: número de commit -> quantidade.
    snaps: Mutex<BTreeMap<u64, usize>>,
    pub active: Mutex<BTreeMap<u64, TxInfo>>,
    /// Quem espera por quem, para detectar deadlock.
    waits: Mutex<HashMap<u64, u64>>,
    wake: Condvar,
    ddl_owner: Mutex<u64>,
    gc: Mutex<VecDeque<(u64, Arc<Table>, u64)>>,
    pub next_att: AtomicU64,
    pub next_stmt: AtomicU64,
    pub sync: bool,
    checkpointing: AtomicBool,
    pub closed: AtomicBool,
    /// Transações preparadas (commit em duas fases) ainda sem desfecho.
    pub limbo: Mutex<BTreeMap<u64, Limbo>>,
}

pub struct Limbo {
    /// Presente quando nenhuma conexão está com a transação.
    pub tx: Option<Arc<Tx>>,
    pub desc: Arc<Vec<u8>>,
    pub since: (i32, u32),
    data: Vec<u8>,
}

/// Mantém viva uma visão enquanto houver cursor usando-a.
pub struct SnapGuard {
    db: Arc<Db>,
    pub cn: u64,
}
impl Drop for SnapGuard {
    fn drop(&mut self) {
        let mut s = lock(&self.db.snaps);
        if let Some(n) = s.get_mut(&self.cn) {
            *n -= 1;
            if *n == 0 {
                s.remove(&self.cn);
            }
        }
    }
}

pub fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}
macro_rules! rd {
    ($l:expr) => {
        $l.read().unwrap_or_else(|e| e.into_inner())
    };
}
macro_rules! wr {
    ($l:expr) => {
        $l.write().unwrap_or_else(|e| e.into_inner())
    };
}

impl TableData {
    /// Versão que `s` enxerga.
    fn seen<'a>(v: &'a Ver, tip: &Tip, s: Snap) -> Option<&'a Ver> {
        let mut v = Some(v);
        while let Some(x) = v {
            if x.tx == s.tx && x.tx != BASE {
                return Some(x);
            }
            let st = tip.state(x.tx);
            if st != ACTIVE && st != DEAD && st <= s.cn {
                return Some(x);
            }
            v = x.prev.as_deref();
        }
        None
    }
    fn visible<'a>(v: &'a Ver, tip: &Tip, s: Snap) -> Option<&'a Row> {
        Self::seen(v, tip, s).and_then(|v| v.data.as_ref())
    }
    /// Registro da base, sem olhar o que há em memória.
    fn stored(&self, db: &Db, recno: u64) -> Res<Option<Row>> {
        let (Some(d), Some(b)) = (&self.disk, &db.base) else { return Ok(None) };
        if recno >= d.next {
            return Ok(None);
        }
        Ok(b.block(self.id, &d.blocks, recno / BLOCK)?.and_then(|b| b.get(recno).cloned()))
    }
    /// Traz o registro para a memória, com suas chaves, antes de alterá-lo.
    fn pull(&mut self, db: &Db, recno: u64) -> Res<bool> {
        if self.rows.contains_key(&recno) {
            return Ok(true);
        }
        let Some(row) = self.stored(db, recno)? else { return Ok(false) };
        for ix in &mut self.indexes {
            if let Some(k) = (ix.key)(&row)? {
                ix.map.insert((k.into_boxed_slice(), recno));
            }
        }
        self.rows.insert(recno, Ver { tx: BASE, data: Some(row), prev: None });
        Ok(true)
    }
    /// Tira da memória um registro cuja única versão é a da base.
    fn drop_copy(&mut self, recno: u64) {
        if self.rows.get(&recno).is_some_and(|h| h.tx == BASE && h.prev.is_none() && h.data.is_some()) {
            if let Some(Ver { data: Some(d), .. }) = self.rows.remove(&recno) {
                self.drop_keys(recno, &[d]);
            }
        }
    }
    fn drop_keys(&mut self, recno: u64, dead: &[Row]) {
        let head = self.rows.get(&recno);
        for ix in &mut self.indexes {
            let mut live: Vec<Vec<u8>> = vec![];
            let mut v = head;
            while let Some(x) = v {
                if let Some(d) = &x.data {
                    if let Ok(Some(k)) = (ix.key)(d) {
                        live.push(k);
                    }
                }
                v = x.prev.as_deref();
            }
            for d in dead {
                if let Ok(Some(k)) = (ix.key)(d) {
                    if !live.contains(&k) {
                        ix.map.remove(&(k.into_boxed_slice(), recno));
                    }
                }
            }
        }
    }
    /// Remove versões que nenhuma visão alcança.
    fn prune(&mut self, recno: u64, tip: &Tip, oldest: u64) {
        let Some(head) = self.rows.get_mut(&recno) else { return };
        let mut dead = vec![];
        let mut cur = &mut *head;
        loop {
            let st = tip.state(cur.tx);
            if st != ACTIVE && st != DEAD && st <= oldest {
                let mut p = cur.prev.take();
                while let Some(mut x) = p {
                    dead.extend(x.data.take());
                    p = x.prev.take();
                }
                break;
            }
            match &mut cur.prev {
                Some(p) => cur = p,
                None => break,
            }
        }
        let st = tip.state(head.tx);
        if head.data.is_none() && head.prev.is_none() && head.tx != BASE && st != ACTIVE && st != DEAD && st <= oldest {
            self.live = self.live.saturating_sub(1);
            if self.disk.as_ref().is_some_and(|d| recno < d.next) {
                // Precisa encobrir a base até o próximo checkpoint.
                head.tx = BASE;
            } else {
                self.rows.remove(&recno);
            }
        }
        if !dead.is_empty() {
            self.drop_keys(recno, &dead);
        }
    }
    pub fn len(&self) -> usize {
        self.live as usize
    }
    pub fn is_empty(&self) -> bool {
        self.live == 0
    }
    pub fn next_recno(&self) -> u64 {
        self.next
    }
    fn index_entries<'a>(&'a self, ix: &'a IndexData, lo: &[u8], hi: Option<&[u8]>, after: Option<&(Box<[u8]>, u64)>, rev: bool) -> Res<Entries<'a>> {
        use std::ops::Bound::{self, *};
        let first = (Box::<[u8]>::from(lo), 0);
        let end = hi.map(|h| (Box::<[u8]>::from(h), 0));
        let empty = |a: &(Box<[u8]>, u64), b: &(Box<[u8]>, u64)| a > b;
        let (from, to): (Bound<(Box<[u8]>, u64)>, Bound<(Box<[u8]>, u64)>) = match (after, rev) {
            (Some(a), false) => (Excluded(a.clone()), end.map_or(Unbounded, Excluded)),
            (Some(a), true) => (Included(first), Excluded(a.clone())),
            (None, _) => (Included(first), end.map_or(Unbounded, Excluded)),
        };
        let none = match (&from, &to) {
            (Included(a) | Excluded(a), Excluded(b)) => empty(a, b) || a == b,
            _ => false,
        };
        let raw = |b: &Bound<(Box<[u8]>, u64)>, limit: bool| match b {
            // O fim do intervalo é um prefixo, não uma chave completa.
            Excluded(e) if limit && !(rev && after.is_some()) => Excluded(e.0.to_vec()),
            Excluded(e) => Excluded(disk_key(&e.0, e.1)),
            Included(e) => Included(e.0.to_vec()),
            Unbounded => Unbounded,
        };
        let disk = match &ix.disk {
            Some(d) if !none => {
                let (a, b) = (raw(&from, false), raw(&to, true));
                Some(d.range((a.as_ref().map(|v| v.as_slice()), b.as_ref().map(|v| v.as_slice()))).map_err(io)?)
            }
            _ => None,
        };
        let mem = if none { ix.map.range((Included((Box::<[u8]>::from([]), 0)), Excluded((Box::<[u8]>::from([]), 0)))) } else { ix.map.range((from, to)) };
        let mut e = Entries { rows: &self.rows, disk, mem, rev, d: None, m: None };
        e.fill_disk()?;
        e.fill_mem();
        Ok(e)
    }
}

fn disk_key(k: &[u8], recno: u64) -> Vec<u8> {
    let mut v = Vec::with_capacity(k.len() + 8);
    v.extend_from_slice(k);
    v.extend_from_slice(&recno.to_be_bytes());
    v
}
fn split_key(b: &[u8]) -> (&[u8], u64) {
    let (k, n) = b.split_at(b.len().saturating_sub(8));
    (k, n.try_into().map_or(0, u64::from_be_bytes))
}

/// Entradas de índice em ordem, juntando a base e a memória.
struct Entries<'a> {
    rows: &'a BTreeMap<u64, Ver>,
    disk: Option<redb::Range<'a, &'static [u8], ()>>,
    mem: std::collections::btree_set::Range<'a, (Box<[u8]>, u64)>,
    rev: bool,
    d: Option<redb::AccessGuard<'a, &'static [u8]>>,
    m: Option<&'a (Box<[u8]>, u64)>,
}
enum Entry<'a> {
    Mem(&'a (Box<[u8]>, u64)),
    Disk(redb::AccessGuard<'a, &'static [u8]>),
}
impl Entry<'_> {
    fn key(&self) -> &[u8] {
        match self {
            Entry::Mem(e) => &e.0,
            Entry::Disk(g) => split_key(g.value()).0,
        }
    }
    fn recno(&self) -> u64 {
        match self {
            Entry::Mem(e) => e.1,
            Entry::Disk(g) => split_key(g.value()).1,
        }
    }
}
impl<'a> Entries<'a> {
    fn fill_disk(&mut self) -> Res<()> {
        self.d = None;
        let Some(r) = &mut self.disk else { return Ok(()) };
        while let Some(e) = if self.rev { r.next_back() } else { r.next() } {
            let k = e.map_err(io)?.0;
            // As chaves de um registro em memória estão todas em memória.
            if !self.rows.contains_key(&split_key(k.value()).1) {
                self.d = Some(k);
                break;
            }
        }
        Ok(())
    }
    fn fill_mem(&mut self) {
        self.m = if self.rev { self.mem.next_back() } else { self.mem.next() };
    }
    fn next(&mut self) -> Res<Option<Entry<'a>>> {
        let disk_first = match (&self.d, self.m) {
            (None, None) => return Ok(None),
            (Some(_), None) => true,
            (None, Some(_)) => false,
            (Some(d), Some(m)) => {
                let o = split_key(d.value()).cmp(&(&*m.0, m.1));
                if self.rev { o.is_gt() } else { o.is_lt() }
            }
        };
        if disk_first {
            let d = self.d.take();
            self.fill_disk()?;
            return Ok(d.map(Entry::Disk));
        }
        let m = self.m.take();
        self.fill_mem();
        Ok(m.map(Entry::Mem))
    }
}

/// Limites de uma varredura por índice (chaves codificadas, inclusivas).
#[derive(Clone, Debug, Default)]
pub struct Range {
    pub lo: Vec<u8>,
    /// Limite superior exclusivo; `None` = até o fim.
    pub hi: Option<Vec<u8>>,
}

fn distinct_of<'a>(it: impl Iterator<Item = Res<&'a [u8]>>) -> Res<u64> {
    let (mut n, mut last) = (0, None);
    for k in it {
        let k = k?;
        if last != Some(k) {
            n += 1;
            last = Some(k);
        }
    }
    Ok(n)
}

/// Menor chave maior que todas as que começam com `p`.
pub fn prefix_end(p: &[u8]) -> Option<Vec<u8>> {
    let mut v = p.to_vec();
    while let Some(l) = v.pop() {
        if l < 0xFF {
            v.push(l + 1);
            return Some(v);
        }
    }
    None
}

impl Table {
    pub fn new(id: u32, temp: bool) -> Arc<Table> {
        Arc::new(Table { id, temp, data: RwLock::new(TableData { id, next: 1, ..Default::default() }) })
    }
    pub fn read(&self) -> RwLockReadGuard<'_, TableData> {
        rd!(self.data)
    }
    /// Quanto custa buscar um registro ao acaso, em relação a lê-lo em sequência.
    pub fn fetch_cost(&self) -> f64 {
        let size = self.read().disk.as_ref().map_or(0, |d| d.bytes) as f64 * 3.0;
        let miss = 1.0 - disk::cache_size() as f64 / size.max(1.0);
        1.0 + 30.0 * miss.max(0.0)
    }
    /// Lê até `max` registros visíveis a partir de `from`; devolve de onde continuar.
    pub fn scan(&self, db: &Db, s: Snap, from: u64, to: u64, max: usize, out: &mut Vec<(u64, Row)>) -> Res<Option<u64>> {
        let t = self.read();
        let tip = rd!(db.tip);
        let mut n = from;
        while n < to {
            let block = match (&t.disk, &db.base) {
                (Some(d), Some(b)) if n < d.next => b.block_from(t.id, &d.blocks, n / BLOCK)?,
                _ => None,
            };
            // Antes do bloco só há registros em memória; dentro dele, os dois se intercalam.
            let (stored, end) = match &block {
                Some((k, b)) => (&b.rows[b.rows.partition_point(|r| r.0 < n)..], (k + 1) * BLOCK),
                None => (&[][..], to),
            };
            let mut mem = t.rows.range(n..end.min(to)).peekable();
            let mut disk = stored.iter().take_while(|r| r.0 < to).peekable();
            loop {
                let (m, d) = (mem.peek().map(|x| *x.0), disk.peek().map(|x| x.0));
                let found = if m.is_some_and(|m| d.is_none_or(|d| m <= d)) {
                    if m == d {
                        disk.next();
                    }
                    mem.next().and_then(|(n, v)| TableData::visible(v, &tip, s).map(|r| (*n, r.clone())))
                } else if d.is_some() {
                    disk.next().cloned()
                } else {
                    break;
                };
                if let Some(r) = found {
                    let at = r.0;
                    out.push(r);
                    if out.len() >= max {
                        return Ok(Some(at + 1));
                    }
                }
            }
            n = end;
        }
        Ok(None)
    }
    pub fn get(&self, db: &Db, s: Snap, recno: u64) -> Res<Option<Row>> {
        let t = self.read();
        match t.rows.get(&recno) {
            Some(v) => Ok(TableData::visible(v, &rd!(db.tip), s).cloned()),
            None => t.stored(db, recno),
        }
    }
    /// Lê até `max` entradas de índice no intervalo, a partir de `after`.
    #[allow(clippy::too_many_arguments)]
    pub fn index_scan(
        &self, db: &Db, s: Snap, index: u32, r: &Range, after: Option<&(Box<[u8]>, u64)>, rev: bool, max: usize,
        out: &mut Vec<(u64, Row)>,
    ) -> Res<Option<(Box<[u8]>, u64)>> {
        let t = self.read();
        let tip = rd!(db.tip);
        // Um resultado parcial seria pior que o erro.
        let ix = t.indexes.iter().find(|i| i.id == index).ok_or_else(|| gds("obj_in_use").s("INDEX"))?;
        let mut it = t.index_entries(ix, &r.lo, r.hi.as_deref(), after, rev)?;
        let mut last: Option<(u64, Arc<disk::Block>)> = None;
        let mut n = 0;
        while let Some(e) = it.next()? {
            let recno = e.recno();
            match &e {
                Entry::Mem(e) => {
                    if let Some(d) = t.rows.get(&recno).and_then(|v| TableData::visible(v, &tip, s)) {
                        // A entrada pode ser de outra versão do registro.
                        if (ix.key)(d)?.is_some_and(|k| *k == *e.0) {
                            out.push((recno, d.clone()));
                        }
                    }
                }
                Entry::Disk(_) => {
                    let b = recno / BLOCK;
                    if last.as_ref().is_none_or(|l| l.0 != b) {
                        last = match (&t.disk, &db.base) {
                            (Some(d), Some(base)) => base.block(t.id, &d.blocks, b)?.map(|x| (b, x)),
                            _ => None,
                        };
                    }
                    let row = last.as_ref().and_then(|l| l.1.get(recno)).ok_or_else(|| gds("db_corrupt").s("index entry without record"))?;
                    out.push((recno, row.clone()));
                }
            }
            n += 1;
            if n >= max {
                return Ok(Some((e.key().into(), recno)));
            }
        }
        Ok(None)
    }
    /// Transação que gravou a versão mais recente do registro; zero se já está na base.
    pub fn version(&self, recno: u64) -> u64 {
        self.read().rows.get(&recno).map_or(0, |v| v.tx)
    }
    pub fn has_index(&self, index: u32) -> bool {
        self.read().indexes.iter().any(|i| i.id == index)
    }
    pub fn index_stats(&self, index: u32) -> (usize, u64) {
        let t = self.read();
        t.indexes.iter().find(|i| i.id == index).map_or((0, 0), |i| (i.len(), i.distinct_hint))
    }

    fn check_unique(t: &TableData, tip: &Tip, tx: u64, recno: u64, keys: &[Option<Vec<u8>>]) -> Result<(), Conflict> {
        for (ix, k) in t.indexes.iter().zip(keys) {
            let Some(k) = k else { continue };
            // Chave só de nulos não participa da unicidade.
            if !ix.unique || k.iter().all(|b| *b == 0) {
                continue;
            }
            let mut it = t.index_entries(ix, k, prefix_end(k).as_deref(), None, false)?;
            while let Some(e) = it.next()? {
                let n = e.recno();
                if n == recno || e.key() != &**k {
                    continue;
                }
                let Entry::Mem(_) = e else { return Err(Conflict::Duplicate(ix.id, k.clone())) };
                let Some(h) = t.rows.get(&n) else { continue };
                let same = |d: &Option<Row>| d.as_ref().is_some_and(|d| matches!((ix.key)(d), Ok(Some(x)) if x == *k));
                let hit = same(&h.data);
                if h.tx != tx && tip.state(h.tx) == ACTIVE {
                    if hit || h.prev.as_ref().is_some_and(|p| same(&p.data)) {
                        return Err(Conflict::Busy(h.tx, ix.id, k.clone()));
                    }
                } else if hit {
                    return Err(Conflict::Duplicate(ix.id, k.clone()));
                }
            }
        }
        Ok(())
    }

    pub fn insert(&self, db: &Db, tx: u64, row: Row) -> Result<u64, Conflict> {
        let mut t = wr!(self.data);
        let keys = t.indexes.iter().map(|i| (i.key)(&row)).collect::<Res<Vec<_>>>()?;
        read_failure()?;
        let n = t.next;
        Self::check_unique(&t, &rd!(db.tip), tx, n, &keys)?;
        t.next += 1;
        t.live += 1;
        t.rows.insert(n, Ver { tx, data: Some(row), prev: None });
        for (ix, k) in t.indexes.iter_mut().zip(keys) {
            if let Some(k) = k {
                ix.map.insert((k.into_boxed_slice(), n));
            }
        }
        Ok(n)
    }

    /// Grava a versão de uma transação recuperada do log, no número de registro original.
    fn place(&self, db: &Db, tx: u64, recno: u64, row: Option<Row>) -> Result<(), Conflict> {
        let mut g = wr!(self.data);
        let t = &mut *g;
        if t.pull(db, recno)? {
            drop(g);
            return self.write(db, Snap { tx, cn: u64::MAX >> 1 }, recno, row);
        }
        let Some(row) = row else { return Ok(()) };
        let keys = t.indexes.iter().map(|i| (i.key)(&row)).collect::<Res<Vec<_>>>()?;
        t.next = t.next.max(recno + 1);
        t.live += 1;
        t.rows.insert(recno, Ver { tx, data: Some(row), prev: None });
        for (ix, k) in t.indexes.iter_mut().zip(keys) {
            if let Some(k) = k {
                ix.map.insert((k.into_boxed_slice(), recno));
            }
        }
        Ok(())
    }

    /// Nova versão (`None` = exclusão) sobre o registro `recno`.
    pub fn write(&self, db: &Db, s: Snap, recno: u64, row: Option<Row>) -> Result<(), Conflict> {
        let mut g = wr!(self.data);
        let t = &mut *g;
        if !t.pull(db, recno)? {
            return Err(Conflict::Gone);
        }
        {
            let h = t.rows.get(&recno).ok_or(Conflict::Gone)?;
            if h.tx != s.tx {
                match rd!(db.tip).state(h.tx) {
                    ACTIVE => return Err(Conflict::Wait(h.tx)),
                    st if st > s.cn => return Err(Conflict::Update(h.tx)),
                    _ => {}
                }
            }
            if h.data.is_none() {
                return Err(Conflict::Gone);
            }
        }
        let mut keys = vec![];
        if let Some(r) = &row {
            keys = t.indexes.iter().map(|i| (i.key)(r)).collect::<Res<Vec<_>>>()?;
            Self::check_unique(t, &rd!(db.tip), s.tx, recno, &keys)?;
            read_failure()?;
        }
        if let Some(h) = t.rows.get_mut(&recno) {
            let old = std::mem::replace(h, Ver { tx: s.tx, data: row, prev: None });
            h.prev = Some(Box::new(old));
        }
        for (ix, k) in t.indexes.iter_mut().zip(keys) {
            if let Some(k) = k {
                ix.map.insert((k.into_boxed_slice(), recno));
            }
        }
        Ok(())
    }

    /// Tenta bloquear sem alterar (WITH LOCK): grava uma versão idêntica.
    pub fn lock_row(&self, db: &Db, s: Snap, recno: u64) -> Result<(), Conflict> {
        let cur = {
            let t = self.read();
            match t.rows.get(&recno) {
                Some(h) if h.tx == s.tx && h.data.is_some() => return Ok(()),
                Some(h) => h.data.clone(),
                None => t.stored(db, recno)?,
            }
            .ok_or(Conflict::Gone)?
        };
        self.write(db, s, recno, Some(cur))
    }

    /// Existe registro (na versão mais recente) com a chave? Usado pelas chaves estrangeiras.
    pub fn key_exists(&self, db: &Db, tx: u64, index: u32, prefix: &[u8]) -> Result<bool, Conflict> {
        let t = self.read();
        let tip = rd!(db.tip);
        let Some(ix) = t.indexes.iter().find(|i| i.id == index) else { return Ok(false) };
        let mut wait = None;
        let mut it = t.index_entries(ix, prefix, prefix_end(prefix).as_deref(), None, false)?;
        while let Some(e) = it.next()? {
            let Entry::Mem(e) = e else { return Ok(true) };
            let Some(h) = t.rows.get(&e.1) else { continue };
            let same = |d: &Option<Row>| d.as_ref().is_some_and(|d| matches!((ix.key)(d), Ok(Some(x)) if *x == *e.0));
            let hit = same(&h.data);
            if h.tx != tx && tip.state(h.tx) == ACTIVE {
                if hit || h.prev.as_ref().is_some_and(|p| same(&p.data)) {
                    wait = Some(h.tx);
                }
            } else if hit {
                return Ok(true);
            }
        }
        wait.map_or(Ok(false), |w| Err(Conflict::Wait(w)))
    }

    /// Desfaz a versão mais recente, que pertence a `tx`.
    fn undo(&self, tx: u64, recno: u64) {
        let mut g = wr!(self.data);
        let t = &mut *g;
        let Some(h) = t.rows.get_mut(&recno) else { return };
        if h.tx != tx {
            return;
        }
        let dead = h.data.take();
        match h.prev.take() {
            Some(p) => *h = *p,
            None => {
                t.rows.remove(&recno);
                t.live = t.live.saturating_sub(1);
            }
        }
        if let Some(d) = dead {
            t.drop_keys(recno, &[d]);
        }
        t.drop_copy(recno);
    }

    /// Cria e preenche um índice; falha em duplicidade.
    pub fn add_index(&self, db: &Db, tx: u64, id: u32, unique: bool, key: KeyFn) -> Result<(), Conflict> {
        // A parte da base exige exclusividade com o checkpoint, que não pode esperar pela tabela.
        // Por isso a leitura termina antes da espera.
        let stored = self.read().disk.as_ref().is_some_and(|d| d.count > 0);
        let state = stored.then(|| lock(&db.state));
        let mut t = wr!(self.data);
        if state.is_none() && t.disk.as_ref().is_some_and(|d| d.count > 0) {
            drop(t);
            return self.add_index(db, tx, id, unique, key);
        }
        let mut map = BTreeSet::new();
        let mut seen: HashMap<Vec<u8>, u64> = HashMap::new();
        let tip = rd!(db.tip);
        for (n, v) in &t.rows {
            let mut x = Some(v);
            let mut head = true;
            while let Some(v) = x {
                if let Some(d) = &v.data {
                    if let Some(k) = key(d)? {
                        if head && unique && !k.iter().all(|b| *b == 0) && (v.tx == tx || tip.state(v.tx) != ACTIVE) && seen.insert(k.clone(), *n).is_some() {
                            return Err(Conflict::Duplicate(id, k));
                        }
                        map.insert((k.into_boxed_slice(), *n));
                    }
                }
                head = false;
                x = v.prev.as_deref();
            }
        }
        drop(tip);
        let mut distinct = distinct_of(map.iter().map(|e| Ok(&*e.0)))?;
        let mut part = None;
        if let (Some(d), Some(base), true) = (&t.disk, &db.base, state.is_some()) {
            let mut sort: Sorter<()> = Sorter::new(&db.work_dir());
            for e in d.blocks.iter().map_err(io)? {
                let (b, v) = e.map_err(io)?;
                let b = b.value() * BLOCK;
                for (n, row) in base.decode(t.id, v.value())? {
                    if let Some(k) = key(&row)? {
                        sort.push(&mut (), disk_key(&k, b + n), ())?;
                    }
                }
            }
            read_failure()?;
            let name = format!("i{id}");
            let w = base.writer()?;
            w.delete_table(keys_def(&name)).map_err(io)?;
            {
                let mut out = w.open_table(keys_def(&name)).map_err(io)?;
                let mut sorted = sort.finish(&mut ())?;
                let (mut last, mut live): (Vec<u8>, bool) = (vec![], false);
                while let Some((e, ())) = sorted.next(&())? {
                    out.insert(&*e, ()).map_err(io)?;
                    let (k, n) = split_key(&e);
                    if k != last {
                        distinct += 1;
                        last = k.to_vec();
                        live = false;
                    }
                    // Registros em memória já foram conferidos por sua versão atual.
                    if unique && !t.rows.contains_key(&n) && !k.iter().all(|b| *b == 0) {
                        if live || seen.contains_key(k) {
                            return Err(Conflict::Duplicate(id, last));
                        }
                        live = true;
                    }
                }
            }
            db.set_pending(&w, id, true)?;
            w.commit().map_err(io)?;
            lock(&db.trash).retain(|x| *x != name);
            part = Some(base.reader()?.open_table(keys_def(&name)).map_err(io)?);
        }
        t.indexes.retain(|i| i.id != id);
        t.indexes.push(IndexData { id, unique, key, map, disk: part, distinct_hint: distinct });
        Ok(())
    }
    pub fn drop_index(&self, db: &Db, id: u32) {
        wr!(self.data).indexes.retain(|i| i.id != id);
        if !self.temp {
            lock(&db.trash).push(format!("i{id}"));
        }
    }
    pub fn update_stats(&self, id: u32) -> Res<()> {
        let n = {
            let t = self.read();
            let Some(ix) = t.indexes.iter().find(|i| i.id == id) else { return Ok(()) };
            let mut it = t.index_entries(ix, &[], None, None, false)?;
            let (mut n, mut last) = (0, None::<Vec<u8>>);
            while let Some(e) = it.next()? {
                if last.as_deref() != Some(e.key()) {
                    n += 1;
                    last = Some(e.key().to_vec());
                }
            }
            n
        };
        if let Some(i) = wr!(self.data).indexes.iter_mut().find(|i| i.id == id) {
            i.distinct_hint = n;
        }
        Ok(())
    }
    pub fn clear(&self) {
        let mut t = wr!(self.data);
        t.rows.clear();
        t.live = 0;
        for i in &mut t.indexes {
            i.map.clear();
        }
    }
}

// ---------------------------------------------------------------- transações

#[derive(Clone)]
pub struct Undo {
    table: Arc<Table>,
    recno: u64,
    /// Memória que a mudança ocupa.
    size: usize,
}

/// Efeito de DDL sobre o armazenamento, para desfazer ou concluir no fim da transação.
#[derive(Clone)]
pub enum DdlEffect {
    CreatedTable(u32),
    DroppedTable(u32),
    CreatedIndex(Arc<Table>, u32),
    DroppedIndex(Arc<Table>, u32),
    CreatedGen(u32),
    DroppedGen(u32),
}

pub struct Savepoint {
    pub name: String,
    undo: usize,
    effects: usize,
    catalog: Option<Arc<Catalog>>,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct TxMode {
    pub read_only: bool,
    /// `None` = espera indefinida; `Some(0)` = NO WAIT.
    pub timeout: Option<u32>,
    pub read_committed: bool,
    pub opts: u8,
}

pub struct Tx {
    pub db: Arc<Db>,
    pub id: u64,
    pub mode: TxMode,
    snap: Mutex<Arc<SnapGuard>>,
    undo: Mutex<Vec<Undo>>,
    effects: Mutex<Vec<DdlEffect>>,
    catalog: Mutex<Option<Arc<Catalog>>>,
    pub savepoints: Mutex<Vec<Savepoint>>,
    done: AtomicBool,
    prepared: AtomicBool,
}

impl Tx {
    pub fn catalog(&self) -> Arc<Catalog> {
        lock(&self.catalog).clone().unwrap_or_else(|| self.db.catalog())
    }
    /// Visão da instrução: fixa em SNAPSHOT, renovada em READ COMMITTED.
    pub fn snapshot(&self) -> Arc<SnapGuard> {
        if self.mode.read_committed {
            return self.db.take_snap();
        }
        lock(&self.snap).clone()
    }
    pub fn snap(&self, g: &SnapGuard) -> Snap {
        Snap { tx: self.id, cn: g.cn }
    }
    pub fn log(&self, table: &Arc<Table>, recno: u64) {
        let size = {
            let t = table.read();
            let v = t.rows.get(&recno);
            let new = v.and_then(|v| v.data.as_ref()).map_or(0, disk::row_size);
            // Textos que não mudaram são compartilhados entre a versão nova e a anterior.
            let old = v.and_then(|v| v.prev.as_ref()?.data.as_ref()).map_or(0, |r| if new == 0 { disk::row_size(r) } else { r.len() * std::mem::size_of::<Value>() });
            // O registro ainda vai ao log em cópia, e cada índice guarda as chaves.
            new * 2 + old + 250 + 150 * t.indexes.len()
        };
        UNCOMMITTED.fetch_add(size, AO::Relaxed);
        lock(&self.undo).push(Undo { table: table.clone(), recno, size });
    }
    /// Recusa novas mudanças quando as não confirmadas, que só existem em memória, são demais.
    pub fn check_room(&self) -> Res<()> {
        let max = disk::tx_memory();
        if UNCOMMITTED.load(AO::Relaxed) > max && self.undo_len() > 0 {
            return Err(gds("virmemexh").gds("random").s(format!("uncommitted changes exceed {} MB, commit more often or raise --tx-memory", max >> 20)));
        }
        Ok(())
    }
    pub fn undo_len(&self) -> usize {
        lock(&self.undo).len()
    }
    pub fn mark(&self, name: &str) -> Savepoint {
        Savepoint {
            name: name.into(),
            undo: self.undo_len(),
            effects: lock(&self.effects).len(),
            catalog: lock(&self.catalog).clone(),
        }
    }
    pub fn rollback_to(&self, s: &Savepoint) {
        loop {
            let u = {
                let mut l = lock(&self.undo);
                if l.len() <= s.undo { None } else { l.pop() }
            };
            let Some(u) = u else { break };
            UNCOMMITTED.fetch_sub(u.size, AO::Relaxed);
            u.table.undo(self.id, u.recno);
        }
        let fx: Vec<_> = {
            let mut e = lock(&self.effects);
            let n = s.effects.min(e.len());
            e.drain(n..).collect()
        };
        self.db.undo_effects(&fx);
        *lock(&self.catalog) = s.catalog.clone();
    }
    pub fn effect(&self, e: DdlEffect) {
        lock(&self.effects).push(e);
    }
    /// Altera o catálogo dentro da transação. Só uma transação por vez faz DDL.
    pub fn alter<T>(&self, f: impl FnOnce(&mut Catalog) -> Res<T>) -> Res<T> {
        if self.mode.read_only {
            return Err(gds("read_only_trans"));
        }
        self.db.lock_ddl(self.id, self.mode.timeout)?;
        let mut c = (*self.catalog()).clone();
        let r = f(&mut c)?;
        static VERSION: AtomicU64 = AtomicU64::new(1 << 32);
        c.version = VERSION.fetch_add(1, AO::Relaxed);
        *lock(&self.catalog) = Some(Arc::new(c));
        Ok(r)
    }
    pub fn is_done(&self) -> bool {
        self.done.load(AO::Acquire)
    }
    pub fn commit(&self) -> Res<()> {
        if self.done.swap(true, AO::AcqRel) {
            return Ok(());
        }
        let r = self.db.commit(self);
        if r.is_err() {
            self.finish_rollback();
        }
        r
    }
    pub fn rollback(&self) {
        if !self.done.swap(true, AO::AcqRel) {
            self.finish_rollback();
        }
    }
    /// Primeira fase do commit em duas fases: grava o que será confirmado e congela a transação.
    pub fn prepare(&self, desc: &[u8]) -> Res<()> {
        if self.is_prepared() {
            return Err(gds("tra_state").n(self.id as i32).s("prepared"));
        }
        if lock(&self.catalog).is_some() {
            return Err(gds("wish_list").gds("random").s("two-phase commit of DDL statements"));
        }
        let mut wal = lock(&self.db.wal);
        let undo = lock(&self.undo).clone();
        let l = Limbo { tx: None, desc: Arc::new(desc.to_vec()), since: crate::datetime::now_utc(), data: Db::changes(&undo)?.0 };
        let mut buf = vec![];
        l.put(self.id, &mut buf);
        self.db.append(&mut wal, buf)?;
        lock(&self.db.limbo).insert(self.id, l);
        self.prepared.store(true, AO::Release);
        Ok(())
    }
    pub fn is_prepared(&self) -> bool {
        self.prepared.load(AO::Acquire)
    }
    /// Deixa a transação preparada à espera de quem decida seu desfecho.
    pub fn abandon(self: &Arc<Tx>) {
        if let Some(l) = lock(&self.db.limbo).get_mut(&self.id) {
            l.tx = Some(self.clone());
        }
    }
    fn finish_rollback(&self) {
        if self.prepared.swap(false, AO::AcqRel) {
            let mut wal = lock(&self.db.wal);
            let mut buf = vec![6];
            put_u64(&mut buf, self.id);
            if let Err(e) = self.db.append(&mut wal, buf) {
                eprintln!("{}: {}", self.db.path.display(), e.message());
            }
            lock(&self.db.limbo).remove(&self.id);
        }
        self.rollback_to(&Savepoint { name: String::new(), undo: 0, effects: 0, catalog: None });
        self.db.end_tx(self.id, DEAD);
    }
}
impl Limbo {
    fn put(&self, id: u64, buf: &mut Vec<u8>) {
        buf.push(5);
        put_u64(buf, id);
        put_u32(buf, self.since.0 as u32);
        put_u32(buf, self.since.1);
        put_bytes(buf, &self.desc);
        put_bytes(buf, &self.data);
    }
}
impl Drop for Tx {
    fn drop(&mut self) {
        // Uma transação preparada só termina por decisão explícita.
        if !self.is_prepared() {
            self.rollback();
        }
    }
}

impl Db {
    /// Banco vazio em memória, para avaliar expressões de metadados sem conexão.
    pub fn detached() -> Arc<Db> {
        Arc::new(Db::blank(Path::new(""), false))
    }
    fn blank(path: &Path, sync: bool) -> Db {
        Db {
            atts: Mutex::default(),
            path: path.to_path_buf(),
            base: None,
            state: Mutex::default(),
            trash: Mutex::default(),
            pending: Mutex::default(),
            retired: Mutex::default(),
            tip: RwLock::new(Tip { base: REPLAYED + 1, states: VecDeque::new(), last_cn: 1 }),
            tables: RwLock::default(),
            gens: RwLock::default(),
            gens_dirty: AtomicBool::new(false),
            catalog: RwLock::default(),
            wal: Mutex::new(Wal { file: None, seq: 1, bytes: 0 }),
            snaps: Mutex::default(),
            active: Mutex::default(),
            waits: Mutex::default(),
            wake: Condvar::new(),
            ddl_owner: Mutex::new(0),
            gc: Mutex::default(),
            next_att: AtomicU64::new(1),
            next_stmt: AtomicU64::new(1),
            sync,
            checkpointing: AtomicBool::new(false),
            closed: AtomicBool::new(false),
            limbo: Mutex::default(),
        }
    }

    pub fn attachments(&self) -> Vec<(u64, MonAtt)> {
        lock(&self.atts).iter().map(|(k, v)| (*k, v.clone())).collect()
    }
    pub fn with_att(&self, id: u64, f: impl FnOnce(&mut MonAtt)) {
        if let Some(a) = lock(&self.atts).get_mut(&id) {
            f(a);
        }
    }
    pub fn catalog(&self) -> Arc<Catalog> {
        rd!(self.catalog).clone()
    }
    pub fn table(&self, id: u32) -> Option<Arc<Table>> {
        rd!(self.tables).get(&id).cloned()
    }
    pub fn create_table(&self, id: u32) -> Arc<Table> {
        let t = Table::new(id, false);
        wr!(self.tables).insert(id, t.clone());
        t
    }
    pub fn generator(&self, id: u32) -> Arc<AtomicI64> {
        if let Some(g) = rd!(self.gens).get(&id) {
            return g.clone();
        }
        wr!(self.gens).entry(id).or_default().clone()
    }
    pub fn gen_add(&self, id: u32, step: i64) -> i64 {
        let g = self.generator(id);
        if step == 0 {
            return g.load(AO::SeqCst);
        }
        self.gens_dirty.store(true, AO::Release);
        g.fetch_add(step, AO::SeqCst).wrapping_add(step)
    }
    pub fn gen_set(&self, id: u32, v: i64) {
        self.gens_dirty.store(true, AO::Release);
        self.generator(id).store(v, AO::SeqCst);
    }

    pub fn take_snap(self: &Arc<Self>) -> Arc<SnapGuard> {
        let mut s = lock(&self.snaps);
        let cn = rd!(self.tip).last_cn;
        *s.entry(cn).or_insert(0) += 1;
        Arc::new(SnapGuard { db: self.clone(), cn })
    }
    fn oldest(&self) -> u64 {
        let s = lock(&self.snaps);
        s.keys().next().copied().unwrap_or_else(|| rd!(self.tip).last_cn)
    }
    /// (mais antiga ativa, próxima transação, último número de commit)
    pub fn counters(&self) -> (u64, u64, u64) {
        let t = rd!(self.tip);
        let next = t.base + t.states.len() as u64;
        drop(t);
        let oat = lock(&self.active).keys().next().copied().unwrap_or(next);
        (oat, next, rd!(self.tip).last_cn)
    }

    pub fn begin(self: &Arc<Self>, att: u64, mode: TxMode) -> Tx {
        let id = {
            let mut t = wr!(self.tip);
            t.states.push_back(ACTIVE);
            t.base + t.states.len() as u64 - 1
        };
        let snap = self.take_snap();
        lock(&self.active).insert(id, TxInfo { att, mode, started: crate::datetime::now_utc(), cn: snap.cn });
        Tx {
            db: self.clone(),
            id,
            mode,
            snap: Mutex::new(snap),
            undo: Mutex::default(),
            effects: Mutex::default(),
            catalog: Mutex::default(),
            savepoints: Mutex::default(),
            done: AtomicBool::new(false),
            prepared: AtomicBool::new(false),
        }
    }

    fn end_tx(&self, id: u64, state: u64) {
        if state == DEAD {
            wr!(self.tip).set(id, DEAD);
        }
        lock(&self.active).remove(&id);
        {
            let mut d = lock(&self.ddl_owner);
            if *d == id {
                *d = 0;
            }
        }
        // O mutex garante que ninguém perca o aviso entre testar e dormir.
        drop(lock(&self.waits));
        self.wake.notify_all();
        self.trim_tip();
    }

    /// Descarta o estado de transações antigas que nenhuma versão referencia mais.
    fn trim_tip(&self) {
        let oat = lock(&self.active).keys().next().copied();
        if rd!(self.tip).states.len() < 200_000 || !lock(&self.gc).is_empty() {
            return;
        }
        let oldest = self.oldest();
        let mut t = wr!(self.tip);
        while let Some(&s) = t.states.front() {
            // Transação confirmada e visível a todos equivale a "sempre visível".
            let visible = s == DEAD || (s != ACTIVE && s <= oldest);
            if !visible || oat == Some(t.base) {
                break;
            }
            t.states.pop_front();
            t.base += 1;
        }
    }

    /// Espera a transação `holder` terminar, com detecção de deadlock.
    pub fn wait_tx(&self, me: u64, holder: u64, timeout: Option<u32>, cancel: &AtomicBool) -> Res<()> {
        let conc = |e: Error| e.gds("concurrent_transaction").n(holder as i32);
        if timeout == Some(0) {
            return Err(conc(gds("lock_conflict")));
        }
        let end = timeout.map(|t| Instant::now() + Duration::from_secs(t as u64));
        let mut w = lock(&self.waits);
        let mut cur = holder;
        while let Some(&n) = w.get(&cur) {
            if n == me {
                return Err(conc(gds("deadlock").gds("update_conflict")));
            }
            cur = n;
        }
        w.insert(me, holder);
        let r = loop {
            if rd!(self.tip).state(holder) != ACTIVE {
                break Ok(());
            }
            if cancel.load(AO::Relaxed) {
                break Err(gds("cancelled"));
            }
            if end.is_some_and(|e| Instant::now() >= e) {
                break Err(conc(gds("lock_timeout")));
            }
            w = self.wake.wait_timeout(w, Duration::from_millis(200)).unwrap_or_else(|e| e.into_inner()).0;
        };
        w.remove(&me);
        r
    }
    fn lock_ddl(&self, me: u64, timeout: Option<u32>) -> Res<()> {
        loop {
            let holder = {
                let mut d = lock(&self.ddl_owner);
                if *d == 0 || *d == me {
                    *d = me;
                    return Ok(());
                }
                *d
            };
            self.wait_tx(me, holder, timeout, &AtomicBool::new(false))
                .map_err(|e| gds("no_meta_update").gds("obj_in_use").s("METADATA").chain(&e))?;
        }
    }

    fn undo_effects(&self, fx: &[DdlEffect]) {
        for e in fx.iter().rev() {
            match e {
                DdlEffect::CreatedTable(id) => {
                    wr!(self.tables).remove(id);
                }
                DdlEffect::CreatedIndex(t, id) => {
                    t.drop_index(self, *id);
                    lock(&self.pending).remove(id);
                }
                DdlEffect::CreatedGen(id) => {
                    wr!(self.gens).remove(id);
                }
                _ => {}
            }
        }
    }

    /// Registros alterados, no formato do log.
    #[allow(clippy::type_complexity)]
    fn changes(undo: &[Undo]) -> Res<(Vec<u8>, Vec<(Arc<Table>, u64)>)> {
        let mut rows: BTreeSet<(u32, u64)> = BTreeSet::new();
        let mut touched: Vec<(Arc<Table>, u64)> = vec![];
        for u in undo {
            if rows.insert((u.table.id, u.recno)) {
                touched.push((u.table.clone(), u.recno));
            }
        }
        let mut buf = vec![];
        for (t, n) in touched.iter().filter(|(t, _)| !t.temp) {
            let d = t.read();
            let data = d.rows.get(n).and_then(|v| v.data.as_ref());
            match data {
                Some(r) => {
                    buf.push(1);
                    put_u32(&mut buf, t.id);
                    put_u64(&mut buf, *n);
                    put_row(&mut buf, r)?;
                }
                None => {
                    buf.push(2);
                    put_u32(&mut buf, t.id);
                    put_u64(&mut buf, *n);
                }
            }
        }
        Ok((buf, touched))
    }

    fn commit(self: &Arc<Self>, tx: &Tx) -> Res<()> {
        let undo = std::mem::take(&mut *lock(&tx.undo));
        let effects = std::mem::take(&mut *lock(&tx.effects));
        let new_cat = lock(&tx.catalog).take();
        let prepared = tx.is_prepared();
        let dirty = !undo.is_empty() || new_cat.is_some() || prepared;
        if !dirty {
            if self.gens_dirty.load(AO::Acquire) {
                let mut wal = lock(&self.wal);
                self.write_gens(&mut wal)?;
            }
            // Transação sem escrita: basta torná-la inativa.
            wr!(self.tip).set(tx.id, 1);
            self.end_tx(tx.id, 1);
            return Ok(());
        }
        // Quem grava mais rápido que o checkpoint espera por ele, para a memória não crescer sem fim.
        while self.checkpointing.load(AO::Acquire) && lock(&self.wal).bytes > 4 * wal_limit() {
            std::thread::sleep(Duration::from_millis(5));
        }
        let mut wal = lock(&self.wal);
        let (mut buf, touched) = match Self::changes(&undo) {
            Ok(x) => x,
            Err(e) => {
                *lock(&tx.undo) = undo;
                *lock(&tx.effects) = effects;
                return Err(e);
            }
        };
        if prepared {
            buf.push(6);
            put_u64(&mut buf, tx.id);
        }
        if let Some(c) = &new_cat {
            buf.push(3);
            let j = serde_json::to_vec(&**c).map_err(|e| gds("random").s(e.to_string()))?;
            put_u32(&mut buf, j.len() as u32);
            buf.extend(j);
        }
        if let Err(e) = self.append(&mut wal, buf) {
            // Devolve o que foi retirado para que o rollback desfaça tudo.
            *lock(&tx.undo) = undo;
            *lock(&tx.effects) = effects;
            return Err(e);
        }
        UNCOMMITTED.fetch_sub(undo.iter().map(|u| u.size).sum(), AO::Relaxed);
        if prepared {
            tx.prepared.store(false, AO::Release);
            lock(&self.limbo).remove(&tx.id);
        }
        if let Some(c) = new_cat {
            *wr!(self.catalog) = c;
            for e in &effects {
                match e {
                    DdlEffect::DroppedTable(id) => {
                        if let Some(t) = wr!(self.tables).remove(id) {
                            let mut trash = lock(&self.trash);
                            trash.extend([format!("t{id}"), format!("o{id}")]);
                            trash.extend(t.read().indexes.iter().map(|i| format!("i{}", i.id)));
                        }
                    }
                    DdlEffect::DroppedIndex(t, id) if t.temp => t.drop_index(self, *id),
                    DdlEffect::DroppedIndex(t, id) => {
                        // Continua em dia enquanto alguma visão anterior puder estar lendo por ele.
                        if let Some(i) = wr!(t.data).indexes.iter_mut().find(|i| i.id == *id) {
                            i.unique = false;
                        }
                        let cn = rd!(self.tip).last_cn + 1;
                        lock(&self.retired).push((cn, t.clone(), *id));
                    }
                    DdlEffect::CreatedIndex(_, id) => {
                        lock(&self.pending).remove(id);
                    }
                    DdlEffect::DroppedGen(id) => {
                        wr!(self.gens).remove(id);
                    }
                    _ => {}
                }
            }
        }
        let cn = {
            let mut t = wr!(self.tip);
            t.last_cn += 1;
            let cn = t.last_cn;
            t.set(tx.id, cn);
            cn
        };
        let big = wal.bytes > wal_limit();
        drop(wal);
        {
            let mut g = lock(&self.gc);
            g.extend(touched.into_iter().map(|(t, n)| (cn, t, n)));
        }
        self.end_tx(tx.id, cn);
        self.collect(20_000);
        if big && !self.checkpointing.swap(true, AO::AcqRel) {
            let db = self.clone();
            std::thread::spawn(move || {
                if let Err(e) = db.checkpoint() {
                    eprintln!("rsql: falha no checkpoint de {}: {e}", db.path.display());
                }
                db.checkpointing.store(false, AO::Release);
            });
        }
        Ok(())
    }

    /// Coleta versões antigas já inalcançáveis.
    pub fn collect(&self, max: usize) {
        let oldest = self.oldest();
        let gone: Vec<_> = {
            let mut r = lock(&self.retired);
            let (gone, keep) = r.drain(..).partition(|r| r.0 <= oldest);
            *r = keep;
            gone
        };
        gone.iter().for_each(|(_, t, id)| t.drop_index(self, *id));
        for _ in 0..max {
            let item = {
                let mut g = lock(&self.gc);
                match g.front() {
                    Some((cn, ..)) if *cn <= oldest => g.pop_front(),
                    _ => None,
                }
            };
            let Some((_, t, n)) = item else { return };
            let mut d = wr!(t.data);
            d.prune(n, &rd!(self.tip), oldest);
        }
    }

    // ------------------------------------------------------------ disco

    fn wal_path(&self, seq: u64) -> PathBuf {
        let mut s = self.path.as_os_str().to_owned();
        s.push(format!(".wal.{seq}"));
        s.into()
    }
    fn gens_record(&self) -> Vec<u8> {
        let g = rd!(self.gens);
        let mut buf = vec![4];
        put_u32(&mut buf, g.len() as u32);
        for (id, v) in g.iter() {
            put_u32(&mut buf, *id);
            put_u64(&mut buf, v.load(AO::SeqCst) as u64);
        }
        buf
    }
    fn write_gens(&self, wal: &mut Wal) -> Res<()> {
        self.append(wal, vec![])
    }
    fn append(&self, wal: &mut Wal, mut buf: Vec<u8>) -> Res<()> {
        if self.gens_dirty.swap(false, AO::AcqRel) {
            buf.extend(self.gens_record());
        }
        if buf.is_empty() {
            return Ok(());
        }
        if wal.file.is_none() {
            wal.file = Some(OpenOptions::new().create(true).append(true).open(self.wal_path(wal.seq))?);
        }
        let Some(f) = wal.file.as_mut() else { return Ok(()) };
        let mut head = Vec::with_capacity(8);
        let size = u32::try_from(buf.len()).map_err(|_| gds("virmemexh").gds("random").s("transaction log record exceeds 4 GB"))?;
        put_u32(&mut head, size);
        put_u32(&mut head, crc32fast::hash(&buf));
        let len = f.metadata()?.len();
        let r = if buf.len() < 1 << 16 {
            head.extend_from_slice(&buf);
            f.write_all(&head)
        } else {
            f.write_all(&head).and_then(|()| f.write_all(&buf))
        };
        let r = r.and_then(|()| if self.sync { f.sync_data() } else { Ok(()) });
        if let Err(e) = r {
            // Não deixa meio registro para trás.
            let _ = f.set_len(len);
            return Err(e.into());
        }
        wal.bytes += buf.len() as u64 + 8;
        Ok(())
    }

    fn base(&self) -> Res<&Arc<Base>> {
        self.base.as_ref().ok_or_else(|| gds("unavailable"))
    }
    /// Diretório dos arquivos temporários.
    pub fn work_dir(&self) -> PathBuf {
        self.path.parent().filter(|p| !p.as_os_str().is_empty()).map_or_else(std::env::temp_dir, Path::to_path_buf)
    }
    fn set_pending(&self, w: &redb::WriteTransaction, id: u32, on: bool) -> Res<()> {
        let mut p = lock(&self.pending);
        if on {
            p.insert(id);
        }
        Base::put_meta(w, "pending", &ids(&p))
    }

    /// Leva à base o que foi confirmado e descarta o WAL anterior.
    pub fn checkpoint(self: &Arc<Self>) -> Res<()> {
        let Some(base) = &self.base else { return Ok(()) };
        let mut state = lock(&self.state);
        // Antes de listar os índices: o que for eliminado depois fica para a próxima vez.
        let trash = std::mem::take(&mut *lock(&self.trash));
        let r = self.fold(base, &mut state, &trash);
        if r.is_err() {
            lock(&self.trash).extend(trash);
        }
        r
    }
    fn fold(self: &Arc<Self>, base: &Arc<Base>, state: &mut disk::State, trash: &[String]) -> Res<()> {
        let (snap, cat, gens, limbo, pending, seq, tables) = {
            let mut wal = lock(&self.wal);
            // Os segmentos do log são contíguos: só passa ao seguinte se o atual existe.
            if self.wal_path(wal.seq).exists() {
                wal.seq += 1;
                wal.file = None;
                wal.bytes = 0;
            }
            let tables: Vec<_> = rd!(self.tables).values().cloned().collect();
            let mut limbo = vec![];
            lock(&self.limbo).iter().for_each(|(id, l)| l.put(*id, &mut limbo));
            let pending = ids(&lock(&self.pending));
            (self.take_snap(), self.catalog(), self.gens_record(), limbo, pending, wal.seq, tables)
        };
        let known: HashSet<u32> = cat.relations.values().map(|r| r.id).collect();
        let s = Snap { tx: BASE, cn: snap.cn };
        let w = base.writer()?;
        let mut later = vec![];
        for name in trash {
            // Alguém ainda pode ter em mãos um blob de uma tabela eliminada.
            if name.strip_prefix('o').and_then(|t| t.parse().ok()).is_some_and(|t| {
                base.forget_table(t);
                base.in_use(t, None)
            }) {
                later.push(name.clone());
                continue;
            }
            if name.starts_with('i') {
                w.delete_table(keys_def(name)).map_err(io)?;
            } else {
                w.delete_table(blocks_def(name)).map_err(io)?;
            }
        }
        state.dead.retain(|(t, id)| {
            if base.in_use(*t, Some(*id)) {
                return true;
            }
            // Uma falha aqui só deixa espaço ocupado.
            if known.contains(t) {
                if let Ok(mut o) = w.open_table(blocks_def(&format!("o{t}"))) {
                    let _ = o.remove(*id);
                }
            }
            false
        });
        let mut done: Vec<(Arc<Table>, Folded)> = vec![];
        for t in tables.iter().filter(|t| known.contains(&t.id)) {
            done.push((t.clone(), t.fold(self, base, &w, s, state)?));
        }
        let hints: HashMap<u32, TabInfo> = done
            .iter()
            .map(|(t, f)| (t.id, TabInfo { count: f.count, next: f.next, bytes: f.bytes, distinct: t.read().indexes.iter().map(|i| (i.id, i.distinct_hint)).collect() }))
            .collect();
        let json = |e: serde_json::Error| gds("random").s(e.to_string());
        Base::put_meta(&w, "catalog", &serde_json::to_vec(&*cat).map_err(json)?)?;
        Base::put_meta(&w, "gens", &gens)?;
        Base::put_meta(&w, "limbo", &limbo)?;
        Base::put_meta(&w, "pending", &pending)?;
        Base::put_meta(&w, "seq", &seq.to_le_bytes())?;
        Base::put_meta(&w, "tables", &serde_json::to_vec(&hints).map_err(json)?)?;
        Base::put_meta(&w, "blobs", &serde_json::to_vec(&(state.next_blob, &state.dead)).map_err(json)?)?;
        w.commit().map_err(io)?;
        lock(&self.trash).extend(later);

        // Passa cada tabela à nova base e libera a memória do que todos já enxergam.
        let r = base.reader()?;
        for (t, f) in &done {
            let mut g = wr!(t.data);
            let d = &mut *g;
            d.disk = Some(DiskTab { blocks: r.open_table(blocks_def(&format!("t{}", t.id))).map_err(io)?, count: f.count, next: f.next, bytes: f.bytes });
            let mut whole = true;
            for ix in &mut d.indexes {
                if f.indexes.iter().any(|(id, key)| *id == ix.id && Arc::ptr_eq(key, &ix.key)) {
                    ix.disk = Some(r.open_table(keys_def(&format!("i{}", ix.id))).map_err(io)?);
                } else {
                    // Criado durante o checkpoint: a base ainda não tem suas chaves.
                    whole = false;
                }
            }
            base.forget(t.id, &f.blocks);
            if !whole {
                continue;
            }
            let oldest = self.oldest();
            let dirty: Vec<u64> = d.rows.iter().filter(|(_, v)| v.prev.is_some()).map(|(n, _)| *n).collect();
            let tip = rd!(self.tip);
            dirty.into_iter().for_each(|n| d.prune(n, &tip, oldest));
            let mut gone = 0;
            d.rows.retain(|_, v| {
                let st = tip.state(v.tx);
                let keep = v.prev.is_some() || st == ACTIVE || st == DEAD || st > oldest.min(s.cn);
                if !keep && v.data.is_none() && v.tx != BASE {
                    gone += 1;
                }
                keep
            });
            d.live = d.live.saturating_sub(gone);
            let TableData { rows, indexes, .. } = d;
            for ix in indexes {
                if rows.is_empty() {
                    ix.map.clear();
                } else {
                    ix.map.retain(|e| rows.contains_key(&e.1));
                }
            }
        }
        drop(snap);
        let mut old = seq - 1;
        while old > 0 && std::fs::remove_file(self.wal_path(old)).is_ok() {
            old -= 1;
        }
        Ok(())
    }

    /// Cópia consistente do banco em outro arquivo, sem interromper o uso.
    pub fn backup(self: &Arc<Self>, to: &Path) -> Res<()> {
        self.checkpoint()?;
        let _state = lock(&self.state);
        let r = self.base()?.reader()?;
        let tmp = suffixed(to, ".tmp");
        let copy = Base::create(&tmp)?;
        let w = copy.writer()?;
        for h in r.list_tables().map_err(io)? {
            let name = h.name();
            match name.as_bytes().first() {
                Some(b'i') => {
                    let (from, mut out) = (r.open_table(keys_def(name)).map_err(io)?, w.open_table(keys_def(name)).map_err(io)?);
                    for e in from.iter().map_err(io)? {
                        out.insert(e.map_err(io)?.0.value(), ()).map_err(io)?;
                    }
                }
                Some(b't' | b'o') => {
                    let (from, mut out) = (r.open_table(blocks_def(name)).map_err(io)?, w.open_table(blocks_def(name)).map_err(io)?);
                    for e in from.iter().map_err(io)? {
                        let (k, v) = e.map_err(io)?;
                        out.insert(k.value(), v.value()).map_err(io)?;
                    }
                }
                _ => {}
            }
        }
        for (k, v) in self.base()?.meta()? {
            Base::put_meta(&w, &k, &v)?;
        }
        // A cópia não leva transações pendentes nem depende do log.
        Base::put_meta(&w, "limbo", &[])?;
        Base::put_meta(&w, "seq", &1u64.to_le_bytes())?;
        w.commit().map_err(io)?;
        copy.close();
        replace(&tmp, to)
    }

    /// Elimina os logs de um banco que vai ser substituído.
    pub fn remove_logs(path: &Path) {
        let Some((dir, name)) = path.parent().zip(path.file_name()) else { return };
        let prefix = format!("{}.wal.", name.to_string_lossy());
        for e in std::fs::read_dir(dir).into_iter().flatten().flatten() {
            let n = e.file_name().to_string_lossy().into_owned();
            if n.strip_prefix(&prefix).is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())) {
                let _ = std::fs::remove_file(e.path());
            }
        }
    }
    /// Resumo do banco, no espírito do gstat.
    pub fn statistics(&self) -> String {
        let cat = self.catalog();
        let (oat, next, _) = self.counters();
        let mut o = format!(
            "\nDatabase \"{}\"\n\nDatabase header information:\n\tOldest active\t\t{oat}\n\tNext transaction\t{next}\n\tFile size\t\t{}\n\tForce write\t\t{}\n\nAnalyzing database:\n",
            self.path.display(), self.file_size(), if self.sync { "on" } else { "off" }
        );
        for r in cat.relations.values().filter(|r| r.kind == RelKind::Table) {
            let Some(t) = self.table(r.id) else { continue };
            o += &format!("{} ({})\n    total records: {}\n", r.name, r.id, t.read().len());
            for i in cat.indexes.values().filter(|i| i.table == r.name) {
                let (n, d) = t.index_stats(i.id);
                o += &format!("    Index {} ({})\n        nodes: {n}, distinct: {d}\n", i.name, i.id);
            }
        }
        o
    }
    pub fn create(path: &Path, charset: u8, owner: &str, sync: bool) -> Res<Arc<Db>> {
        let mut g = [0u8; 16];
        let _ = getrandom::fill(&mut g);
        let h = crate::lexer::hex(&g);
        let guid = format!("{{{}-{}-{}-{}-{}}}", &h[..8], &h[8..12], &h[12..16], &h[16..20], &h[20..]);
        let mut cat = Catalog { version: 1, next_id: 128, charset, owner: owner.into(), created: crate::datetime::now_utc(), guid, ..Default::default() };
        cat.roles.insert("RDB$ADMIN".into(), Role { owner: "SYSDBA".into(), comment: None });
        Self::remove_logs(path);
        Self::write_new(path, Loader { catalog: Some(cat), ..Default::default() }, 1, |_, _| Err(gds("unavailable")))?;
        Self::open(path, sync, |_, _| Err(gds("unavailable")))
    }

    /// Grava um arquivo novo com o conteúdo dado e o põe no lugar de `path`.
    fn write_new(path: &Path, mut st: Loader, seq: u64, make_key: impl Fn(&Catalog, &Index) -> Res<KeyFn>) -> Res<()> {
        let tmp = suffixed(path, ".tmp");
        let mut db = Db::blank(&tmp, false);
        let base = Base::create(&tmp)?;
        db.base = Some(base.clone());
        let db = Arc::new(db);
        lock(&db.wal).seq = seq;
        let limbo = std::mem::take(&mut st.limbo);
        db.fill(st, HashMap::new(), &HashSet::new(), make_key)?;
        db.revive(limbo)?;
        // Sem log próprio, o checkpoint grava tudo e mantém o número do segmento.
        db.checkpoint()?;
        db.shutdown();
        replace(&tmp, path)
    }

    /// Converte um banco do formato antigo, guardando o original com o sufixo `.v1`.
    fn upgrade(path: &Path, make_key: impl Fn(&Catalog, &Index) -> Res<KeyFn>) -> Res<()> {
        let bad = || gds("bad_db_format").s(path.display().to_string());
        let mut f = BufReader::with_capacity(1 << 20, File::open(path)?);
        let mut head = [0u8; 16];
        f.read_exact(&mut head).map_err(|_| bad())?;
        let first = u64::from_le_bytes(head[8..].try_into().unwrap_or_default());
        let mut st = Loader::default();
        loop {
            let Some(rec) = read_rec(&mut f) else { return Err(gds("db_corrupt").s(path.display().to_string())) };
            if rec == [9] {
                break;
            }
            st.apply(&rec).ok_or_else(bad)?;
        }
        let db = Db::blank(path, false);
        let (last, _) = db.replay(first, &mut st)?;
        let old = suffixed(path, ".v1");
        eprintln!("rsql: convertendo {} para o formato em disco; o original fica em {}", path.display(), old.display());
        let _ = std::fs::remove_file(&old);
        std::fs::hard_link(path, &old).or_else(|_| std::fs::copy(path, &old).map(|_| ()))?;
        for seq in first..=last {
            let from = db.wal_path(seq);
            if from.exists() {
                std::fs::copy(&from, suffixed(&old, &format!(".wal.{seq}")))?;
            }
        }
        Self::write_new(path, st, last + 1, make_key)?;
        for seq in first..=last {
            let _ = std::fs::remove_file(db.wal_path(seq));
        }
        Ok(())
    }

    /// Reaplica os segmentos do WAL a partir de `seq`; devolve o último e seu tamanho.
    fn replay(&self, mut seq: u64, st: &mut Loader) -> Res<(u64, u64)> {
        let mut bytes = 0;
        loop {
            let p = self.wal_path(seq);
            let Ok(w) = File::open(&p) else { break };
            let total = w.metadata()?.len();
            let mut w = BufReader::with_capacity(1 << 20, w);
            let mut good = 0u64;
            while let Some(rec) = read_rec(&mut w) {
                good += rec.len() as u64 + 8;
                st.apply(&rec).ok_or_else(|| gds("db_corrupt").s(self.path.display().to_string()))?;
            }
            bytes = good;
            if good < total {
                // Cauda incompleta de uma queda: elimina antes de voltar a escrever.
                OpenOptions::new().write(true).open(&p)?.set_len(good)?;
            }
            if !self.wal_path(seq + 1).exists() {
                break;
            }
            seq += 1;
        }
        Ok((seq, bytes))
    }

    /// Monta tabelas e índices a partir da base e do que o log trouxe.
    fn fill(
        &self, mut st: Loader, mut info: HashMap<u32, TabInfo>, stale: &HashSet<u32>,
        make_key: impl Fn(&Catalog, &Index) -> Res<KeyFn>,
    ) -> Res<()> {
        let cat = Arc::new(st.catalog.take().ok_or_else(|| gds("bad_db_format").s(self.path.display().to_string()))?);
        *wr!(self.catalog) = cat.clone();
        for (id, v) in std::mem::take(&mut st.gens) {
            wr!(self.gens).insert(id, Arc::new(AtomicI64::new(v)));
        }
        let r = self.base()?.reader()?;
        let mut have: HashSet<String> = r.list_tables().map_err(io)?.map(|t| t.name().to_string()).collect();
        have.remove("meta");
        for rel in cat.relations.values().filter(|r| r.kind == RelKind::Table) {
            let t = self.create_table(rel.id);
            let TabInfo { count, next, bytes, distinct } = info.remove(&rel.id).unwrap_or(TabInfo { next: 1, ..Default::default() });
            let mut d = wr!(t.data);
            (d.next, d.live) = (next, count);
            if have.remove(&format!("t{}", rel.id)) {
                d.disk = Some(DiskTab { blocks: r.open_table(blocks_def(&format!("t{}", rel.id))).map_err(io)?, count, next, bytes });
            }
            have.remove(&format!("o{}", rel.id));
            for (n, row) in st.tables.remove(&rel.id).unwrap_or_default() {
                let there = d.stored(self, n)?.is_some();
                match (there, row.is_some()) {
                    (false, true) => d.live += 1,
                    (true, false) => d.live = d.live.saturating_sub(1),
                    (false, false) => continue,
                    _ => {}
                }
                d.next = d.next.max(n + 1);
                let tx = if row.is_some() { REPLAYED } else { BASE };
                d.rows.insert(n, Ver { tx, data: row, prev: None });
            }
            drop(d);
            for i in cat.indexes.values().filter(|i| i.active && i.table == rel.name) {
                let key = make_key(&cat, i)?;
                let name = format!("i{}", i.id);
                if !stale.contains(&i.id) && have.remove(&name) {
                    let mut d = wr!(t.data);
                    let mut map = BTreeSet::new();
                    for (n, v) in &d.rows {
                        if let Some(k) = v.data.as_ref().map(|r| key(r)).transpose()?.flatten() {
                            map.insert((k.into_boxed_slice(), *n));
                        }
                    }
                    let disk = Some(r.open_table(keys_def(&name)).map_err(io)?);
                    let distinct_hint = distinct.get(&i.id).copied().unwrap_or(0);
                    d.indexes.push(IndexData { id: i.id, unique: i.unique, key, map, disk, distinct_hint });
                    continue;
                }
                match t.add_index(self, REPLAYED, i.id, i.unique, key) {
                    Err(Conflict::Err(e)) => return Err(e),
                    Err(_) => return Err(gds("db_corrupt").s(&i.name)),
                    Ok(()) => {}
                }
                lock(&self.pending).remove(&i.id);
                have.remove(&name);
            }
        }
        lock(&self.trash).extend(have);
        Ok(())
    }

    /// Abre o banco. `make_key` constrói as funções de chave dos índices do catálogo.
    pub fn open(path: &Path, sync: bool, make_key: impl Fn(&Catalog, &Index) -> Res<KeyFn>) -> Res<Arc<Db>> {
        let name = path.display().to_string();
        File::open(path).map_err(|e| gds("io_error").s("open").s(&name).gds("io_open_err").gds("random").s(e.to_string()))?;
        match disk::format_of(path) {
            Some(1) => Self::upgrade(path, &make_key)?,
            Some(_) => {}
            None => return Err(gds("bad_db_format").s(&name)),
        }
        let mut db = Db::blank(path, sync);
        let base = Base::open(path)?;
        db.base = Some(base.clone());
        let db = Arc::new(db);
        let r = db.load(&base, make_key);
        if r.is_err() {
            db.shutdown();
        }
        r.map(|()| db)
    }
    fn load(self: &Arc<Self>, base: &Base, make_key: impl Fn(&Catalog, &Index) -> Res<KeyFn>) -> Res<()> {
        let bad = || gds("db_corrupt").s(self.path.display().to_string());
        let mut meta = base.meta()?;
        let mut get = |k: &str| meta.remove(k).ok_or_else(bad);
        let mut st = Loader { catalog: Some(serde_json::from_slice(&get("catalog")?).map_err(|_| bad())?), ..Default::default() };
        st.apply(&get("gens")?).and_then(|()| st.apply(&get("limbo").ok()?)).ok_or_else(bad)?;
        let first = u64::from_le_bytes(get("seq")?.try_into().map_err(|_| bad())?);
        let info = serde_json::from_slice(&get("tables")?).map_err(|_| bad())?;
        let stale = serde_json::from_slice(&get("pending")?).map_err(|_| bad())?;
        {
            let mut s = lock(&self.state);
            (s.next_blob, s.dead) = serde_json::from_slice(&get("blobs")?).map_err(|_| bad())?;
        }
        // Segmentos já incorporados que uma queda deixou para trás.
        let mut old = first.saturating_sub(1);
        while old > 0 && std::fs::remove_file(self.wal_path(old)).is_ok() {
            old -= 1;
        }
        let (seq, bytes) = self.replay(first, &mut st)?;
        {
            let mut w = lock(&self.wal);
            (w.seq, w.bytes) = (seq, bytes);
        }
        let limbo = std::mem::take(&mut st.limbo);
        self.fill(st, info, &stale, make_key)?;
        self.revive(limbo)
    }

    /// Refaz as transações preparadas que o log deixou sem desfecho, com seus bloqueios.
    fn revive(self: &Arc<Self>, limbo: BTreeMap<u64, Limbo>) -> Res<()> {
        let bad = || gds("db_corrupt").s(self.path.display().to_string());
        for (id, mut l) in limbo {
            {
                let mut t = wr!(self.tip);
                while t.base + (t.states.len() as u64) < id {
                    t.states.push_back(1);
                }
            }
            let tx = Arc::new(self.begin(0, TxMode { read_only: false, timeout: Some(0), read_committed: false, opts: 0 }));
            let mut r = Rd(&l.data);
            while !r.0.is_empty() {
                let op = r.u8().ok_or_else(bad)?;
                let (t, n) = (r.u32().ok_or_else(bad)?, r.u64().ok_or_else(bad)?);
                let row = if op == 1 { Some(r.row().ok_or_else(bad)?) } else { None };
                let Some(t) = self.table(t) else { continue };
                match t.place(self, tx.id, n, row) {
                    Err(Conflict::Err(e)) => return Err(e),
                    Err(_) => return Err(bad()),
                    Ok(()) => tx.log(&t, n),
                }
            }
            tx.prepared.store(true, AO::Release);
            l.tx = Some(tx);
            lock(&self.limbo).insert(id, l);
        }
        Ok(())
    }

    /// Fecha com instantâneo, para que a próxima abertura não dependa do WAL.
    pub fn close(self: &Arc<Self>) -> Res<()> {
        if lock(&self.wal).bytes > 0 || self.gens_dirty.load(AO::Acquire) {
            self.checkpoint()?;
        }
        Ok(())
    }
    /// Solta o arquivo. O que sobrar em memória não consegue mais ler nem gravar.
    pub fn shutdown(&self) {
        self.closed.store(true, AO::Release);
        let _state = lock(&self.state);
        let limbo = std::mem::take(&mut *lock(&self.limbo));
        drop(limbo);
        lock(&self.retired).clear();
        for (_, t) in wr!(self.tables).drain() {
            let mut d = wr!(t.data);
            d.disk = None;
            d.indexes.clear();
        }
        if let Some(b) = &self.base {
            b.close();
        }
        lock(&self.wal).file = None;
    }
    pub fn drop_files(&self) -> Res<()> {
        self.shutdown();
        let w = lock(&self.wal);
        std::fs::remove_file(&self.path)?;
        let _ = std::fs::remove_file(self.wal_path(w.seq));
        Ok(())
    }
    pub fn file_size(&self) -> u64 {
        let w = lock(&self.wal).bytes;
        std::fs::metadata(&self.path).map_or(0, |m| m.len()) + w
    }
}

/// Tamanho do log que dispara um checkpoint. Limita também o que fica só em memória.
fn wal_limit() -> u64 {
    disk::work_mem().min(64 << 20) as u64
}
fn suffixed(p: &Path, s: &str) -> PathBuf {
    let mut n = p.as_os_str().to_owned();
    n.push(s);
    n.into()
}
/// Põe `tmp` no lugar de `to` de forma durável.
fn replace(tmp: &Path, to: &Path) -> Res<()> {
    File::open(tmp)?.sync_all()?;
    std::fs::rename(tmp, to)?;
    if let Some(d) = to.parent() {
        if let Ok(d) = File::open(d) {
            let _ = d.sync_all();
        }
    }
    Ok(())
}
fn ids(s: &BTreeSet<u32>) -> Vec<u8> {
    serde_json::to_vec(s).unwrap_or_default()
}

/// O que um checkpoint gravou de uma tabela.
struct Folded {
    count: u64,
    bytes: u64,
    next: u64,
    blocks: Vec<u64>,
    indexes: Vec<(u32, KeyFn)>,
}
impl Table {
    /// Grava na base as versões que `s` enxerga dos registros alterados.
    fn fold(&self, db: &Db, base: &Arc<Base>, w: &redb::WriteTransaction, s: Snap, state: &mut disk::State) -> Res<Folded> {
        let (changes, keys, (mut count, mut size), next) = {
            let t = self.read();
            let tip = rd!(db.tip);
            let changes: Vec<(u64, Option<Row>)> = t
                .rows
                .iter()
                .filter_map(|(n, v)| TableData::seen(v, &tip, s).map(|v| (*n, v)))
                .filter(|(_, v)| v.tx != BASE || v.data.is_none())
                .map(|(n, v)| (n, v.data.clone()))
                .collect();
            let keys: Vec<(u32, KeyFn)> = t.indexes.iter().map(|i| (i.id, i.key.clone())).collect();
            (changes, keys, t.disk.as_ref().map_or((0, 0), |d| (d.count, d.bytes)), t.next)
        };
        let mut blocks = w.open_table(blocks_def(&format!("t{}", self.id))).map_err(io)?;
        let mut blobs = w.open_table(blocks_def(&format!("o{}", self.id))).map_err(io)?;
        let mut trees = keys.iter().map(|(id, _)| w.open_table(keys_def(&format!("i{id}"))).map_err(io)).collect::<Res<Vec<_>>>()?;
        let mut out = Folded { count: 0, bytes: 0, next, blocks: vec![], indexes: keys.clone() };
        // Chaves a tirar (false) e a pôr (true), aplicadas em ordem para tocar menos páginas.
        let mut edits: Vec<Vec<(Vec<u8>, bool)>> = vec![vec![]; keys.len()];
        let mut pending = 0;
        let mut i = 0;
        while i < changes.len() {
            let b = changes[i].0 / BLOCK;
            let old = match blocks.get(b).map_err(io)? {
                Some(v) => {
                    size -= v.value().len() as u64;
                    base.decode(self.id, v.value())?
                }
                None => vec![],
            };
            let mut rows: BTreeMap<u64, Row> = old.into_iter().collect();
            count -= rows.len() as u64;
            let (mut kept, mut used, mut before) = (HashSet::new(), HashSet::new(), HashSet::new());
            let of = |n: u64, r: &Row, set: &mut HashSet<(u64, u64)>| {
                set.extend(r.iter().filter_map(|v| if let Value::Blob(b) = v { b.stored_as().map(|r| (n, r.id)) } else { None }));
            };
            rows.iter().for_each(|(n, r)| of(*n, r, &mut kept));
            while let Some((n, new)) = changes.get(i).filter(|c| c.0 / BLOCK == b) {
                let k = n % BLOCK;
                if let Some(old) = rows.remove(&k) {
                    of(k, &old, &mut before);
                    for ((_, key), e) in keys.iter().zip(&mut edits) {
                        e.extend(key(&old)?.map(|k| (disk_key(&k, *n), false)));
                    }
                }
                if let Some(r) = new {
                    for ((_, key), e) in keys.iter().zip(&mut edits) {
                        e.extend(key(r)?.map(|k| (disk_key(&k, *n), true)));
                    }
                    rows.insert(k, r.clone());
                }
                pending += 1;
                i += 1;
            }
            count += rows.len() as u64;
            out.blocks.push(b);
            if rows.is_empty() {
                blocks.remove(b).map_err(io)?;
            } else {
                let mut store = |id: u64, d: &[u8]| blobs.insert(id, d).map(|_| ()).map_err(io);
                let bytes = base.encode(self.id, &rows, &kept, &mut state.next_blob, &mut store, &mut used)?;
                size += bytes.len() as u64;
                blocks.insert(b, &*bytes).map_err(io)?;
            }
            state.dead.extend(before.difference(&used).map(|x| (self.id, x.1)));
            read_failure()?;
            if pending > 100_000 || i == changes.len() {
                pending = 0;
                for (e, tree) in edits.iter_mut().zip(&mut trees) {
                    e.sort();
                    let mut j = 0;
                    while j < e.len() {
                        // `false` vem antes: uma chave que saiu e voltou não muda nada.
                        if e[j].1 {
                            tree.insert(&*e[j].0, ()).map_err(io)?;
                        } else if e.get(j + 1).is_some_and(|n| n.0 == e[j].0) {
                            j += 1;
                        } else {
                            tree.remove(&*e[j].0).map_err(io)?;
                        }
                        j += 1;
                    }
                    e.clear();
                }
            }
        }
        (out.count, out.bytes) = (count, size);
        Ok(out)
    }
}

#[derive(Default)]
struct Loader {
    catalog: Option<Catalog>,
    gens: HashMap<u32, i64>,
    /// `None` = registro excluído.
    tables: HashMap<u32, BTreeMap<u64, Option<Row>>>,
    limbo: BTreeMap<u64, Limbo>,
}
impl Loader {
    fn apply(&mut self, b: &[u8]) -> Option<()> {
        let mut r = Rd(b);
        while !r.0.is_empty() {
            match r.u8()? {
                1 => {
                    let (t, n) = (r.u32()?, r.u64()?);
                    let row = r.row()?;
                    self.tables.entry(t).or_default().insert(n, Some(row));
                }
                2 => {
                    let (t, n) = (r.u32()?, r.u64()?);
                    self.tables.entry(t).or_default().insert(n, None);
                }
                3 => {
                    let n = r.u32()? as usize;
                    self.catalog = Some(serde_json::from_slice(r.take(n)?).ok()?);
                }
                5 => {
                    let id = r.u64()?;
                    let since = (r.u32()? as i32, r.u32()?);
                    let (desc, data) = (r.bytes()?.to_vec(), r.bytes()?.to_vec());
                    self.limbo.insert(id, Limbo { tx: None, desc: Arc::new(desc), since, data });
                }
                6 => {
                    self.limbo.remove(&r.u64()?);
                }
                4 => {
                    self.gens.clear();
                    for _ in 0..r.u32()? {
                        let id = r.u32()?;
                        self.gens.insert(id, r.u64()? as i64);
                    }
                }
                _ => return None,
            }
        }
        Some(())
    }
}

fn read_rec(f: &mut impl Read) -> Option<Vec<u8>> {
    let mut h = [0u8; 8];
    f.read_exact(&mut h).ok()?;
    let n = u32::from_le_bytes(h[..4].try_into().ok()?) as usize;
    let crc = u32::from_le_bytes(h[4..].try_into().ok()?);
    let mut b = Vec::new();
    if f.take(n as u64).read_to_end(&mut b).ok()? != n || crc32fast::hash(&b) != crc {
        return None;
    }
    Some(b)
}

pub fn put_u32(b: &mut Vec<u8>, v: u32) {
    b.extend_from_slice(&v.to_le_bytes());
}
pub fn put_u64(b: &mut Vec<u8>, v: u64) {
    b.extend_from_slice(&v.to_le_bytes());
}
fn put_bytes(b: &mut Vec<u8>, v: &[u8]) {
    put_u32(b, v.len() as u32);
    b.extend_from_slice(v);
}
fn put_var(b: &mut Vec<u8>, mut v: u64) {
    while v >= 0x80 {
        b.push(v as u8 | 0x80);
        v >>= 7;
    }
    b.push(v as u8);
}
pub fn put_row(b: &mut Vec<u8>, r: &[Value]) -> Res<()> {
    put_row_with(b, r, &mut |_| Ok(None))
}
/// Codifica um registro. `blob` pode guardar o conteúdo de um blob em outro lugar e devolver
/// o número com que ele será encontrado.
pub fn put_row_with(b: &mut Vec<u8>, r: &[Value], blob: &mut dyn FnMut(&Arc<Blob>) -> Res<Option<u64>>) -> Res<()> {
    use crate::decimal::Dec;
    put_u32(b, r.len() as u32);
    for v in r {
        match v {
            Value::Null => b.push(0),
            Value::Bool(x) => b.push(1 + *x as u8),
            Value::Int(x, s) => match i64::try_from(*x) {
                Ok(v) => {
                    b.push(if *s == 0 { 19 } else { 20 });
                    if *s != 0 {
                        b.push(*s as u8);
                    }
                    put_var(b, ((v << 1) ^ (v >> 63)) as u64);
                }
                _ => {
                    b.push(4);
                    b.push(*s as u8);
                    b.extend_from_slice(&x.to_le_bytes());
                }
            },
            Value::Double(f) => {
                b.push(5);
                put_u64(b, f.to_bits());
            }
            Value::Dec(d) => match d {
                Dec::Num(c, e) => {
                    b.push(6);
                    b.extend_from_slice(&c.to_le_bytes());
                    put_u32(b, *e as u32);
                }
                Dec::Inf(n) => b.push(7 + *n as u8),
                Dec::NaN => b.push(9),
            },
            Value::Str(s) => {
                b.push(21);
                put_var(b, s.len() as u64);
                b.extend_from_slice(s.as_bytes());
            }
            Value::Bytes(s) => {
                b.push(11);
                put_bytes(b, s);
            }
            Value::Date(d) => {
                b.push(12);
                put_u32(b, *d as u32);
            }
            Value::Time(t) => {
                b.push(13);
                put_u32(b, *t);
            }
            Value::Ts(d, t) => {
                b.push(14);
                put_u32(b, *d as u32);
                put_u32(b, *t);
            }
            Value::TimeTz(t, z) => {
                b.push(15);
                put_u32(b, *t);
                put_u32(b, *z as u32);
            }
            Value::TsTz(d, t, z) => {
                b.push(16);
                put_u32(b, *d as u32);
                put_u32(b, *t);
                put_u32(b, *z as u32);
            }
            Value::Blob(x) => {
                let at = blob(x)?;
                b.push(if at.is_some() { 18 } else { 17 });
                put_u32(b, x.sub as u16 as u32);
                b.push(x.cs);
                match at {
                    Some(id) => {
                        put_u64(b, x.len() as u64);
                        put_u64(b, id);
                    }
                    None => put_bytes(b, &x.data()?),
                }
            }
        }
    }
    Ok(())
}

pub struct Rd<'a>(pub &'a [u8]);
/// Localiza um blob guardado à parte: número, tamanho, subtipo e charset.
pub type FindBlob<'a> = &'a mut dyn FnMut(u64, usize, i16, u8) -> Option<Arc<Blob>>;
impl<'a> Rd<'a> {
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        if n > self.0.len() {
            return None;
        }
        let (a, b) = self.0.split_at(n);
        self.0 = b;
        Some(a)
    }
    pub fn u8(&mut self) -> Option<u8> {
        Some(self.take(1)?[0])
    }
    pub fn u32(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.take(4)?.try_into().ok()?))
    }
    pub fn u64(&mut self) -> Option<u64> {
        Some(u64::from_le_bytes(self.take(8)?.try_into().ok()?))
    }
    fn i128(&mut self) -> Option<i128> {
        Some(i128::from_le_bytes(self.take(16)?.try_into().ok()?))
    }
    fn bytes(&mut self) -> Option<&'a [u8]> {
        let n = self.u32()? as usize;
        self.take(n)
    }
    fn var(&mut self) -> Option<u64> {
        let (mut v, mut n) = (0u64, 0);
        loop {
            let b = self.u8()?;
            v |= ((b & 0x7F) as u64).checked_shl(n)?;
            if b < 0x80 {
                return Some(v);
            }
            n += 7;
        }
    }
    fn row(&mut self) -> Option<Row> {
        self.row_with(&mut |_, _, _, _| None)
    }
    pub fn row_with(&mut self, blob: FindBlob) -> Option<Row> {
        use crate::decimal::Dec;
        let n = self.u32()?;
        let mut v = Vec::with_capacity(n.min(4096) as usize);
        for _ in 0..n {
            v.push(match self.u8()? {
                0 => Value::Null,
                x @ (1 | 2) => Value::Bool(x == 2),
                3 => {
                    let s = self.u8()? as i8;
                    Value::Int(self.u64()? as i64 as i128, s)
                }
                4 => {
                    let s = self.u8()? as i8;
                    Value::Int(self.i128()?, s)
                }
                5 => Value::Double(f64::from_bits(self.u64()?)),
                6 => Value::Dec(Dec::Num(self.i128()?, self.u32()? as i32)),
                x @ (7 | 8) => Value::Dec(Dec::Inf(x == 8)),
                9 => Value::Dec(Dec::NaN),
                10 => str_val(std::str::from_utf8(self.bytes()?).ok()?),
                11 => Value::Bytes(self.bytes()?.into()),
                12 => Value::Date(self.u32()? as i32),
                13 => Value::Time(self.u32()?),
                14 => Value::Ts(self.u32()? as i32, self.u32()?),
                15 => Value::TimeTz(self.u32()?, self.u32()? as u16),
                16 => Value::TsTz(self.u32()? as i32, self.u32()?, self.u32()? as u16),
                17 => {
                    let sub = self.u32()? as u16 as i16;
                    let cs = self.u8()?;
                    Value::Blob(Blob::make(sub, cs, self.bytes()?.to_vec()))
                }
                18 => {
                    let sub = self.u32()? as u16 as i16;
                    let cs = self.u8()?;
                    let len = self.u64()? as usize;
                    Value::Blob(blob(self.u64()?, len, sub, cs)?)
                }
                x @ (19 | 20) => {
                    let s = if x == 19 { 0 } else { self.u8()? as i8 };
                    let z = self.var()?;
                    Value::Int(((z >> 1) as i64 ^ -((z & 1) as i64)) as i128, s)
                }
                21 => {
                    let n = self.var()? as usize;
                    str_val(std::str::from_utf8(self.take(n)?).ok()?)
                }
                _ => return None,
            });
        }
        Some(v.into())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    const RW: TxMode = TxMode { read_only: false, timeout: Some(0), read_committed: false, opts: 0 };
    fn key0() -> KeyFn {
        Arc::new(|r: &[Value]| {
            let mut k = vec![];
            push_key(&mut k, &r[0], KeyClass::Int(0));
            Ok(Some(k))
        })
    }
    fn setup(name: &str) -> (Arc<Db>, Arc<Table>, PathBuf) {
        let p = std::env::temp_dir().join(format!("rsql_{name}_{}.fdb", std::process::id()));
        let db = Db::create(&p, 4, "SYSDBA", false).unwrap();
        let tx = db.begin(1, RW);
        tx.alter(|c| {
            let id = c.new_id();
            c.relations.insert("T".into(), Arc::new(Relation { id, name: "T".into(), kind: RelKind::Table, fields: vec![], next_field: 2, constraints: vec![], view: None, owner: "X".into(), definer: None, file: None, comment: None }));
            c.indexes.insert("I".into(), Arc::new(Index { id: 7, name: "I".into(), table: "T".into(), cols: vec![], expr: None, cond: None, unique: true, desc: false, active: true, comment: None }));
            Ok(())
        })
        .unwrap();
        let t = db.create_table(tx.catalog().relations["T"].id);
        assert!(t.add_index(&db, tx.id, 7, true, key0()).is_ok());
        tx.commit().unwrap();
        (db, t, p)
    }
    fn row(a: i64, s: &str) -> Row {
        vec![int(a), str_val(s)].into()
    }
    fn all(db: &Arc<Db>, t: &Table, tx: &Tx) -> Vec<(u64, Row)> {
        let mut v = vec![];
        t.scan(db, tx.snap(&tx.snapshot()), 0, u64::MAX, usize::MAX, &mut v).unwrap();
        v
    }

    #[test]
    fn snapshot_isolation_and_conflicts() {
        let (db, t, p) = setup("mvcc");
        let a = db.begin(1, RW);
        let n = t.insert(&db, a.id, row(1, "a")).ok().unwrap();
        a.log(&t, n);
        let b = db.begin(1, RW);
        assert!(all(&db, &t, &b).is_empty());
        assert!(matches!(t.insert(&db, b.id, row(1, "dup")), Err(Conflict::Busy(x, ..)) if x == a.id));
        a.commit().unwrap();
        assert!(all(&db, &t, &b).is_empty(), "snapshot não vê commit posterior");
        assert!(matches!(t.insert(&db, b.id, row(1, "dup")), Err(Conflict::Duplicate(7, _))));
        let sb = b.snap(&b.snapshot());
        assert!(matches!(t.write(&db, sb, n, None), Err(Conflict::Update(_))));
        let c = db.begin(1, RW);
        let sc = c.snap(&c.snapshot());
        let sp = c.mark("s");
        assert!(t.write(&db, sc, n, Some(row(2, "b"))).is_ok());
        c.log(&t, n);
        assert_eq!(all(&db, &t, &c)[0].1, row(2, "b"));
        c.rollback_to(&sp);
        assert_eq!(all(&db, &t, &c)[0].1, row(1, "a"));
        assert!(matches!(t.key_exists(&db, c.id, 7, &(key0())(&row(1, "")).unwrap().unwrap()), Ok(true)));
        assert!(matches!(t.key_exists(&db, c.id, 7, &(key0())(&row(2, "")).unwrap().unwrap()), Ok(false)));
        drop((b, c));
        let _ = db.drop_files();
        assert!(!p.exists());
    }

    #[test]
    fn recovery_replays_wal_and_drops_torn_tail() {
        let (db, t, p) = setup("wal");
        for i in 0..100 {
            let x = db.begin(1, RW);
            let n = t.insert(&db, x.id, row(i, "v")).ok().unwrap();
            x.log(&t, n);
            if i == 50 { db.checkpoint().unwrap(); }
            if i % 10 == 9 { x.rollback() } else { x.commit().unwrap() }
        }
        db.gen_add(3, 42);
        db.begin(1, RW).commit().unwrap();
        let wal = db.wal_path(lock(&db.wal).seq);
        drop((db, t));
        // Simula queda no meio de uma escrita.
        OpenOptions::new().append(true).open(&wal).unwrap().write_all(&[200, 0, 0, 0, 1, 2, 3, 4, 5]).unwrap();
        for _ in 0..2 {
            let db = Db::open(&p, false, |_, _| Ok(key0())).unwrap();
            let id = db.catalog().relations["T"].id;
            let t = db.table(id).unwrap();
            let x = db.begin(1, RW);
            assert_eq!(all(&db, &t, &x).len(), 90);
            assert_eq!(db.gen_add(3, 0), 42);
            assert!(matches!(t.insert(&db, x.id, row(5, "v")), Err(Conflict::Duplicate(..))));
        }
        let db = Db::open(&p, false, |_, _| Ok(key0())).unwrap();
        db.drop_files().unwrap();
    }

    /// Operações sorteadas, com checkpoints, visões antigas e reaberturas, conferidas contra um modelo.
    #[test]
    fn disk_and_memory_agree_with_a_model() {
        let key = || -> KeyFn {
            Arc::new(|r: &[Value]| {
                let mut k = vec![];
                push_key(&mut k, &r[2], KeyClass::Int(0));
                Ok(Some(k))
            })
        };
        let make = |_: &Catalog, i: &Index| Ok(if i.id == 7 { key0() } else { key() });
        let (mut db, mut t, p) = setup("model");
        let tx = db.begin(1, RW);
        tx.alter(|c| {
            c.indexes.insert("J".into(), Arc::new(Index { id: 8, name: "J".into(), table: "T".into(), cols: vec![], expr: None, cond: None, unique: false, desc: false, active: true, comment: None }));
            Ok(())
        })
        .unwrap();
        assert!(t.add_index(&db, tx.id, 8, false, key()).is_ok());
        tx.commit().unwrap();
        drop(tx);
        let mut seed = std::env::var("SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(12345u64);
        let mut rnd = |n: u64| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 33) % n
        };
        let mut model: BTreeMap<u64, Row> = BTreeMap::new();
        let mut olds: Vec<(Tx, BTreeMap<u64, Row>)> = vec![];
        let mut serial = 0;
        let check = |db: &Arc<Db>, t: &Table, tx: &Tx, m: &BTreeMap<u64, Row>| {
            let want: Vec<(u64, Row)> = m.iter().map(|(n, r)| (*n, r.clone())).collect();
            let s = tx.snap(&tx.snapshot());
            let (mut got, mut from) = (vec![], Some(0));
            while let Some(f) = from {
                from = t.scan(db, s, f, u64::MAX, got.len() + 13, &mut got).unwrap();
            }
            assert!(got == want, "varredura: {} contra {}", got.len(), want.len());
            for rev in [false, true] {
                let mut want: Vec<(i64, u64)> = m.iter().map(|(n, r)| (r[2].to_i64().unwrap(), *n)).collect();
                want.sort();
                if rev {
                    want.reverse();
                }
                let (mut got, mut after) = (vec![], None);
                loop {
                    after = t.index_scan(db, s, 8, &Range::default(), after.as_ref(), rev, 17, &mut got).unwrap();
                    if after.is_none() {
                        break;
                    }
                }
                let got: Vec<(i64, u64)> = got.iter().map(|(n, r)| (r[2].to_i64().unwrap(), *n)).collect();
                assert!(got == want, "índice: {} contra {}", got.len(), want.len());
            }
        };
        for round in 0..400 {
            let x = db.begin(1, RW);
            let s = x.snap(&x.snapshot());
            let mut m = model.clone();
            for _ in 0..rnd(12) {
                let pick = if m.is_empty() { None } else { m.keys().nth(rnd(m.len() as u64) as usize).copied() };
                let fresh = |serial: i64, k: u64, size: usize| -> Row { vec![int(serial), Value::Blob(Blob::make(0, 0, vec![serial as u8; size])), int(k as i64)].into() };
                match (rnd(4), pick) {
                    (0, Some(n)) => {
                        assert!(t.write(&db, s, n, None).is_ok());
                        m.remove(&n);
                        x.log(&t, n);
                    }
                    (1, Some(n)) => {
                        // Mantém o blob e muda a chave do segundo índice.
                        let cur = t.get(&db, s, n).unwrap().unwrap();
                        let r: Row = vec![cur[0].clone(), cur[1].clone(), int(rnd(50) as i64)].into();
                        assert!(t.write(&db, s, n, Some(r.clone())).is_ok());
                        // O modelo guarda cópias, que sobrevivem ao fechamento do arquivo.
                        let Value::Blob(b) = &r[1] else { panic!() };
                        m.insert(n, vec![r[0].clone(), Value::Blob(Blob::make(0, 0, b.data().unwrap().into_owned())), r[2].clone()].into());
                        x.log(&t, n);
                    }
                    (2, Some(n)) => {
                        assert!(matches!(t.insert(&db, x.id, m[&n].clone()), Err(Conflict::Duplicate(7, _))));
                    }
                    _ => {
                        serial += 1;
                        let r = fresh(serial, rnd(50), if rnd(3) == 0 { 5000 } else { 10 });
                        let n = t.insert(&db, x.id, r.clone()).ok().unwrap();
                        m.insert(n, r);
                        x.log(&t, n);
                    }
                }
            }
            check(&db, &t, &x, &m);
            if rnd(4) == 0 {
                x.rollback();
            } else {
                x.commit().unwrap();
                model = m;
            }
            match rnd(12) {
                0 | 1 => db.checkpoint().unwrap(),
                2 => olds.push((db.begin(1, RW), model.clone())),
                3 if !olds.is_empty() => {
                    let (x, m) = olds.remove(0);
                    check(&db, &t, &x, &m);
                }
                4 => {
                    let x = db.begin(1, RW);
                    assert!(t.add_index(&db, x.id, 8, false, key()).is_ok());
                }
                5 if round % 2 == 0 => {
                    // Fecha sem checkpoint, como em uma queda.
                    olds.clear();
                    drop(x);
                    db.shutdown();
                    db = Db::open(&p, false, make).unwrap();
                    t = db.table(db.catalog().relations["T"].id).unwrap();
                }
                _ => {}
            }
            let x = db.begin(1, RW);
            check(&db, &t, &x, &model);
            // Exclusões ainda visíveis a alguém contam até serem coletadas.
            assert!(t.read().len() >= model.len());
        }
        db.checkpoint().unwrap();
        olds.clear();
        db.checkpoint().unwrap();
        db.checkpoint().unwrap();
        assert!(t.read().rows.is_empty() && t.read().indexes.iter().all(|i| i.map.is_empty()));
        assert_eq!(t.read().len(), model.len());
        // Cada blob guardado pertence a exatamente um registro.
        let big = model.values().filter(|r| matches!(&r[1], Value::Blob(b) if b.len() > 1024)).count() as u64;
        let id = t.id;
        let blobs = db.base.as_ref().unwrap().reader().unwrap().open_table(blocks_def(&format!("o{id}"))).unwrap().len().unwrap();
        let dead = lock(&db.state).dead.len() as u64;
        assert!(blobs >= big && blobs <= big + dead, "{blobs} blobs, {big} em uso, {dead} a apagar");
        let b = suffixed(&p, ".copia");
        db.backup(&b).unwrap();
        db.drop_files().unwrap();
        let c = Db::open(&b, false, make).unwrap();
        let t = c.table(id).unwrap();
        let x = c.begin(1, RW);
        check(&c, &t, &x, &model);
        c.drop_files().unwrap();
    }

    #[test]
    fn deadlock_is_detected() {
        let (db, _t, _p) = setup("dl");
        let (a, b) = (db.begin(1, RW), db.begin(2, RW));
        let (ai, bi) = (a.id, b.id);
        let d2 = db.clone();
        let h = std::thread::spawn(move || d2.wait_tx(ai, bi, Some(5), &AtomicBool::new(false)));
        std::thread::sleep(Duration::from_millis(100));
        let e = db.wait_tx(bi, ai, None, &AtomicBool::new(false)).unwrap_err();
        assert!(e.is("deadlock"));
        b.rollback();
        assert!(h.join().unwrap().is_ok());
        let _ = db.drop_files();
    }

    #[test]
    fn garbage_collection_bounds_versions() {
        let (db, t, _p) = setup("gc");
        let x = db.begin(1, RW);
        let n = t.insert(&db, x.id, row(1, "0")).ok().unwrap();
        x.log(&t, n);
        x.commit().unwrap();
        for i in 0..50 {
            let x = db.begin(1, RW);
            let s = x.snap(&x.snapshot());
            assert!(t.write(&db, s, n, Some(row(i + 2, "u"))).is_ok());
            x.log(&t, n);
            x.commit().unwrap();
        }
        drop(x);
        db.collect(1000);
        assert_eq!(t.read().indexes[0].map.len(), 1);
        assert!(t.read().rows[&n].prev.is_none());
        let _ = db.drop_files();
    }
}
