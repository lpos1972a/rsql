//! Armazenamento: tabelas em memória com versões por registro (MVCC), log de escrita
//! antecipada (WAL) e instantâneos periódicos em disco.
//!
//! Durabilidade: `commit` só retorna após o `fsync` do WAL. Na abertura, o último
//! instantâneo é carregado e o WAL é reaplicado; um registro final incompleto é descartado.

use crate::catalog::*;
use crate::error::*;
use crate::value::*;
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::fs::{File, OpenOptions};
use std::io::{BufReader, BufWriter, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicI64, AtomicU64, Ordering as AO};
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
    map: BTreeSet<(Box<[u8]>, u64)>,
    distinct_hint: u64,
}

#[derive(Default)]
pub struct TableData {
    rows: BTreeMap<u64, Ver>,
    next: u64,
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
    fn visible<'a>(v: &'a Ver, tip: &Tip, s: Snap) -> Option<&'a Row> {
        let mut v = Some(v);
        while let Some(x) = v {
            if x.tx == s.tx {
                return x.data.as_ref();
            }
            let st = tip.state(x.tx);
            if st != ACTIVE && st != DEAD && st <= s.cn {
                return x.data.as_ref();
            }
            v = x.prev.as_deref();
        }
        None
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
        if head.data.is_none() && head.prev.is_none() && st != ACTIVE && st != DEAD && st <= oldest {
            self.rows.remove(&recno);
        }
        if !dead.is_empty() {
            self.drop_keys(recno, &dead);
        }
    }
    pub fn len(&self) -> usize {
        self.rows.len()
    }
    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }
    pub fn next_recno(&self) -> u64 {
        self.next
    }
}

/// Limites de uma varredura por índice (chaves codificadas, inclusivas).
#[derive(Clone, Debug, Default)]
pub struct Range {
    pub lo: Vec<u8>,
    /// Limite superior exclusivo; `None` = até o fim.
    pub hi: Option<Vec<u8>>,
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
        Arc::new(Table { id, temp, data: RwLock::new(TableData { next: 1, ..Default::default() }) })
    }
    pub fn read(&self) -> RwLockReadGuard<'_, TableData> {
        rd!(self.data)
    }
    /// Lê até `max` registros visíveis a partir de `from`.
    pub fn scan(&self, db: &Db, s: Snap, from: u64, to: u64, max: usize, out: &mut Vec<(u64, Row)>) -> Option<u64> {
        let t = self.read();
        let tip = rd!(db.tip);
        for (n, v) in t.rows.range(from..to.max(from)) {
            if let Some(r) = TableData::visible(v, &tip, s) {
                out.push((*n, r.clone()));
                if out.len() >= max {
                    return Some(n + 1);
                }
            }
        }
        None
    }
    pub fn get(&self, db: &Db, s: Snap, recno: u64) -> Option<Row> {
        let t = self.read();
        let v = t.rows.get(&recno)?;
        TableData::visible(v, &rd!(db.tip), s).cloned()
    }
    /// Lê até `max` entradas de índice no intervalo, a partir de `after`.
    #[allow(clippy::too_many_arguments)]
    pub fn index_scan(
        &self, db: &Db, s: Snap, index: u32, r: &Range, after: Option<&(Box<[u8]>, u64)>, rev: bool, max: usize,
        out: &mut Vec<(u64, Row)>,
    ) -> Option<(Box<[u8]>, u64)> {
        use std::ops::Bound;
        let t = self.read();
        let tip = rd!(db.tip);
        let ix = t.indexes.iter().find(|i| i.id == index)?;
        let first = || (r.lo.clone().into_boxed_slice(), 0);
        let mut n = 0;
        let mut step = |e: &(Box<[u8]>, u64)| -> Option<(Box<[u8]>, u64)> {
            if let Some(d) = t.rows.get(&e.1).and_then(|v| TableData::visible(v, &tip, s)) {
                // A entrada pode ser de outra versão do registro.
                if matches!((ix.key)(d), Ok(Some(k)) if *k == *e.0) {
                    out.push((e.1, d.clone()));
                }
            }
            n += 1;
            (n >= max).then(|| e.clone())
        };
        if rev {
            let hi = match (after, &r.hi) {
                (Some(a), _) => Bound::Excluded(a.clone()),
                (None, Some(h)) => Bound::Excluded((h.clone().into_boxed_slice(), 0)),
                _ => Bound::Unbounded,
            };
            if matches!(&hi, Bound::Excluded(h) if *h <= first()) {
                return None;
            }
            return ix.map.range((Bound::Included(first()), hi)).rev().find_map(&mut step);
        }
        let lo = match after {
            Some(a) => Bound::Excluded(a.clone()),
            None => Bound::Included(first()),
        };
        for e in ix.map.range((lo, Bound::Unbounded)) {
            if r.hi.as_ref().is_some_and(|h| *e.0 >= **h) {
                return None;
            }
            if let Some(x) = step(e) {
                return Some(x);
            }
        }
        None
    }
    /// Transação que gravou a versão mais recente do registro.
    pub fn version(&self, recno: u64) -> Option<u64> {
        self.read().rows.get(&recno).map(|v| v.tx)
    }
    pub fn has_index(&self, index: u32) -> bool {
        self.read().indexes.iter().any(|i| i.id == index)
    }
    pub fn index_stats(&self, index: u32) -> (usize, u64) {
        let t = self.read();
        t.indexes.iter().find(|i| i.id == index).map_or((0, 0), |i| (i.map.len(), i.distinct_hint))
    }

    fn check_unique(t: &TableData, tip: &Tip, tx: u64, recno: u64, keys: &[Option<Vec<u8>>]) -> Result<(), Conflict> {
        for (ix, k) in t.indexes.iter().zip(keys) {
            let Some(k) = k else { continue };
            // Chave só de nulos não participa da unicidade.
            if !ix.unique || k.iter().all(|b| *b == 0) {
                continue;
            }
            let lo = (k.clone().into_boxed_slice(), 0);
            for e in ix.map.range(lo..) {
                if *e.0 != **k {
                    break;
                }
                if e.1 == recno {
                    continue;
                }
                let Some(h) = t.rows.get(&e.1) else { continue };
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
        let n = t.next;
        Self::check_unique(&t, &rd!(db.tip), tx, n, &keys)?;
        t.next += 1;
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
        if t.rows.contains_key(&recno) {
            drop(g);
            return self.write(db, Snap { tx, cn: u64::MAX >> 1 }, recno, row);
        }
        let Some(row) = row else { return Ok(()) };
        let keys = t.indexes.iter().map(|i| (i.key)(&row)).collect::<Res<Vec<_>>>()?;
        t.next = t.next.max(recno + 1);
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
            let h = t.rows.get(&recno).ok_or(Conflict::Gone)?;
            if h.tx == s.tx && h.data.is_some() {
                return Ok(());
            }
            h.data.clone().ok_or(Conflict::Gone)?
        };
        self.write(db, s, recno, Some(cur))
    }

    /// Existe registro (na versão mais recente) com a chave? Usado pelas chaves estrangeiras.
    pub fn key_exists(&self, db: &Db, tx: u64, index: u32, prefix: &[u8]) -> Result<bool, Conflict> {
        let t = self.read();
        let tip = rd!(db.tip);
        let Some(ix) = t.indexes.iter().find(|i| i.id == index) else { return Ok(false) };
        let mut wait = None;
        for e in ix.map.range((prefix.to_vec().into_boxed_slice(), 0)..) {
            if !e.0.starts_with(prefix) {
                break;
            }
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
            }
        }
        if let Some(d) = dead {
            t.drop_keys(recno, &[d]);
        }
    }

    /// Cria e preenche um índice; falha em duplicidade.
    pub fn add_index(&self, db: &Db, tx: u64, id: u32, unique: bool, key: KeyFn) -> Result<(), Conflict> {
        let mut t = wr!(self.data);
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
        let mut distinct = 0;
        let mut last: Option<&[u8]> = None;
        for (k, _) in &map {
            if last != Some(k) {
                distinct += 1;
                last = Some(k);
            }
        }
        t.indexes.retain(|i| i.id != id);
        t.indexes.push(IndexData { id, unique, key, map, distinct_hint: distinct });
        Ok(())
    }
    pub fn drop_index(&self, id: u32) {
        wr!(self.data).indexes.retain(|i| i.id != id);
    }
    pub fn update_stats(&self, id: u32) {
        let mut t = wr!(self.data);
        if let Some(i) = t.indexes.iter_mut().find(|i| i.id == id) {
            let (mut n, mut last): (u64, Option<&[u8]>) = (0, None);
            for (k, _) in &i.map {
                if last != Some(k) {
                    n += 1;
                    last = Some(k);
                }
            }
            i.distinct_hint = n;
        }
    }
    pub fn clear(&self) {
        let mut t = wr!(self.data);
        t.rows.clear();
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
        lock(&self.undo).push(Undo { table: table.clone(), recno });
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
        let l = Limbo { tx: None, desc: Arc::new(desc.to_vec()), since: crate::datetime::now_utc(), data: Db::changes(&undo).0 };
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
            tip: RwLock::new(Tip { base: 1, states: VecDeque::new(), last_cn: 1 }),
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
                DdlEffect::CreatedIndex(t, id) => t.drop_index(*id),
                DdlEffect::CreatedGen(id) => {
                    wr!(self.gens).remove(id);
                }
                _ => {}
            }
        }
    }

    /// Registros alterados, no formato do log.
    fn changes(undo: &[Undo]) -> (Vec<u8>, Vec<(Arc<Table>, u64)>) {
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
                    put_row(&mut buf, r);
                }
                None => {
                    buf.push(2);
                    put_u32(&mut buf, t.id);
                    put_u64(&mut buf, *n);
                }
            }
        }
        (buf, touched)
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
        let mut wal = lock(&self.wal);
        let (mut buf, touched) = Self::changes(&undo);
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
        if prepared {
            tx.prepared.store(false, AO::Release);
            lock(&self.limbo).remove(&tx.id);
        }
        if let Some(c) = new_cat {
            *wr!(self.catalog) = c;
            for e in &effects {
                match e {
                    DdlEffect::DroppedTable(id) => {
                        wr!(self.tables).remove(id);
                    }
                    DdlEffect::DroppedIndex(t, id) => t.drop_index(*id),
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
        let big = wal.bytes > 64 << 20;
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
        let mut rec = Vec::with_capacity(buf.len() + 8);
        put_u32(&mut rec, buf.len() as u32);
        put_u32(&mut rec, crc32fast::hash(&buf));
        rec.extend(buf);
        let len = f.metadata()?.len();
        let r = f.write_all(&rec).and_then(|()| if self.sync { f.sync_data() } else { Ok(()) });
        if let Err(e) = r {
            // Não deixa meio registro para trás.
            let _ = f.set_len(len);
            return Err(e.into());
        }
        wal.bytes += rec.len() as u64;
        Ok(())
    }

    /// Grava um instantâneo consistente e descarta o WAL anterior a ele.
    pub fn checkpoint(self: &Arc<Self>) -> Res<()> {
        self.image(None)
    }
    /// Cópia consistente do banco em outro arquivo, sem interromper o uso.
    pub fn backup(self: &Arc<Self>, to: &Path) -> Res<()> {
        self.image(Some(to))
    }
    fn image(self: &Arc<Self>, copy: Option<&Path>) -> Res<()> {
        let (snap, cat, mut gens, seq, tables) = {
            let mut wal = lock(&self.wal);
            if copy.is_none() {
                wal.seq += 1;
                wal.file = None;
                wal.bytes = 0;
            }
            let snap = self.take_snap();
            let tables: Vec<_> = rd!(self.tables).values().cloned().collect();
            let mut gens = self.gens_record();
            lock(&self.limbo).iter().for_each(|(id, l)| l.put(*id, &mut gens));
            (snap, self.catalog(), gens, wal.seq, tables)
        };
        if copy.is_some() {
            // Uma cópia não leva transações pendentes nem depende do log.
            gens = self.gens_record();
        }
        let dest = copy.unwrap_or(&self.path);
        let mut tmp = dest.as_os_str().to_owned();
        tmp.push(".tmp");
        let tmp = PathBuf::from(tmp);
        {
            let mut w = BufWriter::with_capacity(1 << 20, File::create(&tmp)?);
            w.write_all(MAGIC)?;
            w.write_all(&seq.to_le_bytes())?;
            let mut put = |b: Vec<u8>| -> Res<()> {
                w.write_all(&(b.len() as u32).to_le_bytes())?;
                w.write_all(&crc32fast::hash(&b).to_le_bytes())?;
                w.write_all(&b)?;
                Ok(())
            };
            let mut b = vec![3];
            let j = serde_json::to_vec(&*cat).map_err(|e| gds("random").s(e.to_string()))?;
            put_u32(&mut b, j.len() as u32);
            b.extend(j);
            put(b)?;
            put(gens)?;
            // tx = 0 nunca coincide com uma transação real.
            let s = Snap { tx: 0, cn: snap.cn };
            for t in tables.iter().filter(|t| !t.temp && cat.relations.values().any(|r| r.id == t.id)) {
                let mut from = Some(0);
                while let Some(f) = from {
                    let mut rows = vec![];
                    from = t.scan(self, s, f, u64::MAX, 1000, &mut rows);
                    let mut b = vec![];
                    for (n, r) in rows {
                        b.push(1);
                        put_u32(&mut b, t.id);
                        put_u64(&mut b, n);
                        put_row(&mut b, &r);
                    }
                    if !b.is_empty() {
                        put(b)?;
                    }
                }
            }
            put(vec![9])?;
            w.flush()?;
            w.get_ref().sync_all()?;
        }
        std::fs::rename(&tmp, dest)?;
        if let Some(d) = dest.parent() {
            if let Ok(d) = File::open(d) {
                let _ = d.sync_all();
            }
        }
        if copy.is_some() {
            return Ok(());
        }
        let mut old = seq - 1;
        while old > 0 && std::fs::remove_file(self.wal_path(old)).is_ok() {
            old -= 1;
        }
        Ok(())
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
        let db = Arc::new(Db::blank(path, sync));
        let mut g = [0u8; 16];
        let _ = getrandom::fill(&mut g);
        let h = crate::lexer::hex(&g);
        let guid = format!("{{{}-{}-{}-{}-{}}}", &h[..8], &h[8..12], &h[12..16], &h[16..20], &h[20..]);
        let mut cat = Catalog { version: 1, next_id: 128, charset, owner: owner.into(), created: crate::datetime::now_utc(), guid, ..Default::default() };
        cat.roles.insert("RDB$ADMIN".into(), Role { owner: "SYSDBA".into(), comment: None });
        *wr!(db.catalog) = Arc::new(cat);
        Self::remove_logs(path);
        db.checkpoint()?;
        Ok(db)
    }

    /// Abre o banco. `make_key` constrói as funções de chave dos índices do catálogo.
    pub fn open(path: &Path, sync: bool, make_key: impl Fn(&Catalog, &Index) -> Res<KeyFn>) -> Res<Arc<Db>> {
        let name = path.display().to_string();
        let mut f = BufReader::with_capacity(1 << 20, File::open(path).map_err(|e| {
            gds("io_error").s("open").s(&name).gds("io_open_err").gds("random").s(e.to_string())
        })?);
        let bad = || gds("bad_db_format").s(&name);
        let mut head = [0u8; 16];
        f.read_exact(&mut head).map_err(|_| bad())?;
        if &head[..8] != MAGIC {
            return Err(bad());
        }
        let mut seq = u64::from_le_bytes(head[8..].try_into().unwrap_or_default());
        let db = Arc::new(Db::blank(path, sync));
        let mut st = Loader::default();
        let mut complete = false;
        while let Some(rec) = read_rec(&mut f) {
            if rec == [9] {
                complete = true;
                break;
            }
            st.apply(&rec).ok_or_else(bad)?;
        }
        if !complete {
            return Err(gds("db_corrupt").s(&name));
        }
        // Reaplica os segmentos do WAL, em ordem.
        let mut bytes = 0;
        loop {
            let p = db.wal_path(seq);
            let Ok(w) = File::open(&p) else { break };
            let total = w.metadata()?.len();
            let mut w = BufReader::with_capacity(1 << 20, w);
            let mut good = 0u64;
            while let Some(rec) = read_rec(&mut w) {
                good += rec.len() as u64 + 8;
                st.apply(&rec).ok_or_else(bad)?;
            }
            bytes = good;
            if good < total {
                // Cauda incompleta de uma queda: elimina antes de voltar a escrever.
                OpenOptions::new().write(true).open(&p)?.set_len(good)?;
            }
            if !db.wal_path(seq + 1).exists() {
                break;
            }
            seq += 1;
        }
        {
            let mut w = lock(&db.wal);
            w.seq = seq;
            w.bytes = bytes;
        }
        let cat = Arc::new(st.catalog.ok_or_else(bad)?);
        for (id, v) in st.gens {
            wr!(db.gens).insert(id, Arc::new(AtomicI64::new(v)));
        }
        for r in cat.relations.values().filter(|r| r.kind == RelKind::Table) {
            let t = db.create_table(r.id);
            let rows = st.tables.remove(&r.id).unwrap_or_default();
            let mut d = wr!(t.data);
            d.next = rows.keys().next_back().map_or(1, |n| n + 1);
            d.rows = rows.into_iter().map(|(n, r)| (n, Ver { tx: 0, data: Some(r), prev: None })).collect();
        }
        *wr!(db.catalog) = cat.clone();
        for i in cat.indexes.values().filter(|i| i.active) {
            let Some(r) = cat.relations.get(&i.table).filter(|r| r.kind == RelKind::Table) else { continue };
            if let Some(t) = db.table(r.id) {
                match t.add_index(&db, 0, i.id, i.unique, make_key(&cat, i)?) {
                    Err(Conflict::Err(e)) => return Err(e),
                    Err(_) => return Err(gds("db_corrupt").s(&i.name)),
                    Ok(()) => {}
                }
            }
        }
        db.revive(st.limbo)?;
        Ok(db)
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
    pub fn drop_files(&self) -> Res<()> {
        self.closed.store(true, AO::Release);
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

const MAGIC: &[u8; 8] = b"RSQLDB01";

#[derive(Default)]
struct Loader {
    catalog: Option<Catalog>,
    gens: HashMap<u32, i64>,
    tables: HashMap<u32, BTreeMap<u64, Row>>,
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
                    self.tables.entry(t).or_default().insert(n, row);
                }
                2 => {
                    let (t, n) = (r.u32()?, r.u64()?);
                    self.tables.entry(t).or_default().remove(&n);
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

fn put_u32(b: &mut Vec<u8>, v: u32) {
    b.extend_from_slice(&v.to_le_bytes());
}
fn put_u64(b: &mut Vec<u8>, v: u64) {
    b.extend_from_slice(&v.to_le_bytes());
}
fn put_bytes(b: &mut Vec<u8>, v: &[u8]) {
    put_u32(b, v.len() as u32);
    b.extend_from_slice(v);
}
pub fn put_row(b: &mut Vec<u8>, r: &[Value]) {
    use crate::decimal::Dec;
    put_u32(b, r.len() as u32);
    for v in r {
        match v {
            Value::Null => b.push(0),
            Value::Bool(x) => b.push(1 + *x as u8),
            Value::Int(x, s) => match i64::try_from(*x) {
                Ok(v) => {
                    b.push(3);
                    b.push(*s as u8);
                    put_u64(b, v as u64);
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
                b.push(10);
                put_bytes(b, s.as_bytes());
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
                b.push(17);
                put_u32(b, x.sub as u16 as u32);
                b.push(x.cs);
                put_bytes(b, &x.data);
            }
        }
    }
}

struct Rd<'a>(&'a [u8]);
impl<'a> Rd<'a> {
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        if n > self.0.len() {
            return None;
        }
        let (a, b) = self.0.split_at(n);
        self.0 = b;
        Some(a)
    }
    fn u8(&mut self) -> Option<u8> {
        Some(self.take(1)?[0])
    }
    fn u32(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.take(4)?.try_into().ok()?))
    }
    fn u64(&mut self) -> Option<u64> {
        Some(u64::from_le_bytes(self.take(8)?.try_into().ok()?))
    }
    fn i128(&mut self) -> Option<i128> {
        Some(i128::from_le_bytes(self.take(16)?.try_into().ok()?))
    }
    fn bytes(&mut self) -> Option<&'a [u8]> {
        let n = self.u32()? as usize;
        self.take(n)
    }
    fn row(&mut self) -> Option<Row> {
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
            c.relations.insert("T".into(), Arc::new(Relation { id, name: "T".into(), kind: RelKind::Table, fields: vec![], next_field: 2, constraints: vec![], view: None, owner: "X".into(), definer: None, comment: None }));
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
        t.scan(db, tx.snap(&tx.snapshot()), 0, u64::MAX, usize::MAX, &mut v);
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
        assert!(matches!(t.insert(&db, b.id, row(1, "dup")), Err(Conflict::Wait(x)) if x == a.id));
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
