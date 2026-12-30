//! Execução: estado da conexão, avaliação de expressões e cursores.

use crate::agg::*;
use crate::ast::{BinOp, ObjKind};
use crate::catalog::*;
use crate::charset;
use crate::compile::Compiler;
use crate::datetime as dt;
use crate::error::*;
use crate::funcs;
use crate::pattern;
use crate::plan::*;
use crate::psql::{self, ProcRun, Unit};
use crate::sec::Security;
use crate::store::*;
use crate::sys;
use crate::value::*;
use std::cell::{Cell, RefCell};
use crate::disk::{Sorted, Sorter, Stash};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::rc::Rc;
use std::sync::atomic::{AtomicBool, Ordering as AO};
use std::sync::Arc;
use std::time::Instant;

/// Registro corrente de um fluxo.
#[derive(Clone, Debug)]
pub struct Rec {
    pub row: Row,
    pub rel: u32,
    pub recno: u64,
}
impl Rec {
    pub fn of(row: Vec<Value>) -> Rec {
        Rec { row: row.into(), rel: 0, recno: 0 }
    }
}
pub type Saved = Vec<Option<Rec>>;

/// Transação e visão sob as quais uma instrução roda.
#[derive(Clone)]
pub struct Ctx {
    pub tx: Arc<Tx>,
    pub snap: Arc<SnapGuard>,
}
impl Ctx {
    pub fn new(tx: &Arc<Tx>) -> Ctx {
        Ctx { tx: tx.clone(), snap: tx.snapshot() }
    }
    pub fn snap(&self) -> Snap {
        self.tx.snap(&self.snap)
    }
}

pub enum Cached {
    Val(Value),
    Set { keys: HashSet<Vec<u8>>, null: bool, empty: bool },
}

/// Quadro de execução de uma instrução ou rotina.
pub struct Frame {
    pub slots: Vec<Option<Rec>>,
    pub vars: Vec<Rc<RefCell<Vec<Value>>>>,
    pub units: Vec<Arc<Unit>>,
    pub params: Rc<[Value]>,
    pub ctx: Ctx,
    pub cache: HashMap<usize, Rc<Cached>>,
    pub row_count: i64,
    pub err: Option<Error>,
    pub action: char,
}
impl Frame {
    pub fn new(ctx: Ctx, nslots: usize, params: Rc<[Value]>) -> Frame {
        Frame { slots: vec![None; nslots], vars: vec![], units: vec![], params, ctx, cache: HashMap::new(), row_count: 0, err: None, action: ' ' }
    }
    fn save(&self, s: &[Slot]) -> Saved {
        s.iter().map(|i| self.slots[*i].clone()).collect()
    }
    fn load(&mut self, s: &[Slot], v: &Saved) {
        for (i, r) in s.iter().zip(v) {
            self.slots[*i] = r.clone();
        }
    }
    fn clear(&mut self, s: &[Slot]) {
        s.iter().for_each(|i| self.slots[*i] = None);
    }
}

/// Dados do cliente, para MON$ e variáveis de contexto.
#[derive(Clone, Debug, Default)]
pub struct Client {
    pub address: String,
    pub host: String,
    pub os_user: String,
    pub process: String,
    pub pid: i32,
    pub version: String,
    pub crypt: String,
    pub compressed: bool,
}

/// Estado de uma conexão.
pub struct Att {
    pub db: Arc<Db>,
    pub id: u64,
    pub user: String,
    /// Usuário autenticado, antes dos mapeamentos.
    pub login: String,
    /// Identidade no servidor: a da autenticação com os mapeamentos globais. Os do banco não a mudam.
    pub server_user: String,
    pub method: String,
    /// Papel trazido por um mapeamento, o de SET TRUSTED ROLE.
    pub trusted_role: Option<String>,
    pub role: RefCell<String>,
    /// Papel informado na conexão.
    pub login_role: String,
    pub admin: Cell<bool>,
    pub cs: Cell<u8>,
    pub tz: Cell<u16>,
    pub orig_tz: u16,
    pub now: Cell<(i32, u32)>,
    pub started: (i32, u32),
    pub cat: RefCell<Arc<Catalog>>,
    pub ctx_session: RefCell<BTreeMap<String, String>>,
    pub ctx_tx: RefCell<HashMap<u64, BTreeMap<String, String>>>,
    pub gtt: RefCell<HashMap<(u64, u32), Arc<Table>>>,
    pub cur_tx: Cell<u64>,
    pub cancel: Arc<AtomicBool>,
    pub deadline: Cell<Option<Instant>>,
    /// O prazo é da instrução, e não o padrão da conexão.
    pub own_timeout: Cell<bool>,
    pub stmt_timeout: Cell<u32>,
    pub idle_timeout: Cell<u32>,
    pub depth: Cell<u32>,
    pub units: RefCell<(u64, HashMap<(ObjKind, String), Arc<Unit>>)>,
    pub rels: RefCell<(u64, HashMap<String, Arc<crate::dml::RelC>>)>,
    similar: RefCell<HashMap<(String, Option<char>), Rc<pattern::Similar>>>,
    /// Eventos aguardando o commit.
    pub events: RefCell<Vec<(u64, String)>>,
    /// Cursores nomeados pelo cliente e o registro em que estão.
    pub named: RefCell<HashMap<String, Option<Rec>>>,
    pub client: Client,
    pub sec: Arc<Security>,
    pub binds: RefCell<BTreeMap<String, String>>,
    /// Evita disparar gatilhos de conexão recursivamente e permite desligá-los.
    pub no_triggers: Cell<bool>,
    /// Servidor que atende a conexão, por onde se chega a outros bancos.
    pub server: RefCell<std::sync::Weak<crate::server::Server>>,
    /// Conexões abertas por EXECUTE STATEMENT ... ON EXTERNAL.
    pub ext: crate::external::ExtConns,
    /// Arquivo externo em que a instrução corrente está gravando.
    pub ext_file: RefCell<Option<crate::extfile::Writer>>,
}

impl Att {
    pub fn new(db: Arc<Db>, user: &str, role: &str, cs: u8, client: Client, sec: Arc<Security>) -> Att {
        let id = db.next_att.fetch_add(1, AO::Relaxed);
        let now = dt::now_utc();
        let cat = db.catalog();
        Att {
            db, id, user: user.into(), login: user.into(), server_user: user.into(), method: "Srp256".into(), trusted_role: None, role: RefCell::new("NONE".into()), login_role: role.into(), admin: Cell::new(false), cs: Cell::new(cs),
            tz: Cell::new(dt::system_zone()), orig_tz: dt::system_zone(), now: Cell::new(now), started: now, cat: RefCell::new(cat),
            ctx_session: RefCell::default(), ctx_tx: RefCell::default(), gtt: RefCell::default(), cur_tx: Cell::new(0),
            cancel: Arc::new(AtomicBool::new(false)), deadline: Cell::new(None), own_timeout: Cell::new(false), stmt_timeout: Cell::new(0), idle_timeout: Cell::new(0),
            depth: Cell::new(0), units: RefCell::default(), rels: RefCell::default(), similar: RefCell::default(), events: RefCell::default(),
            named: RefCell::default(), client, sec, binds: RefCell::default(), no_triggers: Cell::new(false), server: RefCell::default(), ext: RefCell::default(), ext_file: RefCell::default(),
        }
    }
    /// Conexão interna para avaliar expressões de índices.
    fn detached(cat: Arc<Catalog>) -> Att {
        let a = Att::new(Db::detached(), "SYSDBA", "", charset::UTF8, Client::default(), Arc::new(Security::default()));
        *a.cat.borrow_mut() = cat;
        a.admin.set(true);
        a
    }
    pub fn catalog(&self) -> Arc<Catalog> {
        self.cat.borrow().clone()
    }
    pub fn sess(&self) -> Sess {
        Sess { now: self.now.get(), tz: self.tz.get(), cs: self.cs.get() }
    }
    /// Prepara a conexão para executar algo sob `tx`.
    pub fn enter(&self, tx: &Arc<Tx>) {
        self.cur_tx.set(tx.id);
        let c = tx.catalog();
        let v = c.version;
        *self.cat.borrow_mut() = c;
        let mut u = self.units.borrow_mut();
        if u.0 != v {
            *u = (v, HashMap::new());
            *self.rels.borrow_mut() = (v, HashMap::new());
        }
    }
    pub fn check_cancel(&self) -> Res<()> {
        if self.cancel.load(AO::Relaxed) {
            self.cancel.store(false, AO::Relaxed);
            return Err(gds("cancelled"));
        }
        if self.deadline.get().is_some_and(|d| Instant::now() >= d) {
            self.deadline.set(None);
            return Err(gds("cancelled").gds(if self.own_timeout.get() { "req_stmt_timeout" } else { "att_stmt_timeout" }));
        }
        Ok(())
    }

    // ------------------------------------------------------------ privilégios

    pub fn is_admin(&self) -> bool {
        self.admin.get()
    }
    /// Pode mexer no que é do servidor inteiro, como os usuários. Um mapeamento do banco não dá esse poder.
    pub fn is_server_admin(&self) -> bool {
        self.is_admin() && self.sec.is_admin(&self.server_user)
    }
    /// Papéis em vigor: o corrente e os concedidos a ele.
    pub fn active_roles(&self, cat: &Catalog) -> Vec<String> {
        let memberships = |who: &str, k: ObjKind, default: bool, v: &mut Vec<String>| {
            for g in cat.grants.iter().filter(|g| g.privilege == 'M' && g.grantee == who && g.grantee_kind == k && (!default || g.field.as_deref() == Some("D"))) {
                if !v.contains(&g.object) {
                    v.push(g.object.clone());
                }
            }
        };
        // O papel corrente traz tudo o que foi concedido a ele; os concedidos com DEFAULT
        // valem sempre, mas só arrastam outros que também sejam DEFAULT.
        let mut v = vec![];
        let mut d = vec![];
        let r = self.role.borrow().clone();
        if r != "NONE" {
            v.push(r);
        }
        memberships(&self.user, ObjKind::User, true, &mut d);
        for (list, default) in [(&mut v, false), (&mut d, true)] {
            let mut i = 0;
            while i < list.len() {
                let r = list[i].clone();
                memberships(&r, ObjKind::Role, default, list);
                i += 1;
            }
        }
        v.extend(d);
        v
    }
    pub fn role_in_use(&self, r: &str) -> bool {
        self.active_roles(&self.catalog()).iter().any(|x| x == r)
    }
    #[allow(clippy::too_many_arguments)]
    pub fn check_access(&self, cat: &Catalog, grantee: Option<&(ObjKind, String)>, p: char, kind: ObjKind, obj: &str, owner: &str, col: Option<&str>) -> Res<()> {
        if self.admin.get() || owner == self.user || cat.owner == self.user {
            return Ok(());
        }
        let roles = self.active_roles(cat);
        // Uma rotina SQL SECURITY DEFINER age em nome do dono.
        let definer = grantee.and_then(|(k, n)| match k {
            ObjKind::Procedure => cat.procedures.get(n).filter(|r| r.definer == Some(true)).map(|r| r.owner.clone()),
            ObjKind::Function => cat.functions.get(n).filter(|r| r.definer == Some(true)).map(|r| r.owner.clone()),
            ObjKind::Trigger => cat.triggers.get(n).filter(|r| r.definer == Some(true)).map(|r| r.owner.clone()),
            ObjKind::Package => cat.packages.get(n).filter(|r| r.definer == Some(true)).map(|r| r.owner.clone()),
            _ => None,
        });
        let user = definer.as_deref().unwrap_or(&self.user);
        if user == "SYSDBA" || owner == user {
            return Ok(());
        }
        let ok = cat.grants.iter().any(|g| {
            g.object == obj
                && g.privilege == p
                && (g.kind == kind || matches!((g.kind, kind), (ObjKind::Table | ObjKind::View, ObjKind::Table | ObjKind::View)))
                && (g.field.is_none() || col.is_some() && g.field.as_deref() == col)
                && match g.grantee_kind {
                    ObjKind::User | ObjKind::PublicOrUser => g.grantee == user || g.grantee == "PUBLIC",
                    ObjKind::Role => roles.contains(&g.grantee),
                    k => grantee.is_some_and(|(gk, n)| *gk == k && *n == g.grantee),
                }
        });
        if ok {
            return Ok(());
        }
        let what = priv_name(p);
        // Quem só tem direito a algumas colunas é informado da coluna que falta.
        if let Some(c) = col.filter(|_| cat.grants.iter().any(|g| g.object == obj && g.privilege == p && g.field.is_some() && (g.grantee == user || roles.contains(&g.grantee)))) {
            return Err(gds("no_priv").s(what).s("COLUMN").s(format!("{obj}.{c}")).gds("effective_user").s(user));
        }
        let k = match kind {
            ObjKind::Table | ObjKind::View => "TABLE",
            ObjKind::Procedure => "PROCEDURE",
            ObjKind::Function => "FUNCTION",
            ObjKind::Package => "PACKAGE",
            ObjKind::Generator => "GENERATOR",
            _ => "EXCEPTION",
        };
        Err(gds("no_priv").s(what).s(k).s(obj).gds("effective_user").s(user))
    }

    // ------------------------------------------------------------ tabelas

    pub fn table(&self, rel: &Relation, tx: &Tx) -> Res<Arc<Table>> {
        let key = match rel.kind {
            RelKind::Table => return self.db.table(rel.id).ok_or_else(|| gds("relnotdef").s(&rel.name)),
            RelKind::GttPreserve => (0, rel.id),
            RelKind::GttDelete => (tx.id, rel.id),
            RelKind::External => return Err(gds("extfile_uns_op").s(&rel.name)),
            _ => return Err(gds("relnotdef").s(&rel.name)),
        };
        if let Some(t) = self.gtt.borrow().get(&key) {
            return Ok(t.clone());
        }
        let t = Table::new(rel.id, true);
        let cat = self.catalog();
        for i in cat.table_indexes(&rel.name).filter(|i| i.active) {
            let _ = t.add_index(&self.db, tx.id, i.id, i.unique, make_key(&cat, i)?);
        }
        self.gtt.borrow_mut().insert(key, t.clone());
        Ok(t)
    }
    pub fn table_len(&self, rel: &Relation) -> usize {
        match rel.kind {
            RelKind::Table => self.db.table(rel.id).map_or(0, |t| t.read().len()),
            RelKind::External => self.ext_len(rel),
            _ => 100,
        }
    }
    pub fn fetch_cost(&self, rel: &Relation) -> f64 {
        match rel.kind {
            RelKind::Table => self.db.table(rel.id).map_or(1.0, |t| t.fetch_cost()),
            _ => 1.0,
        }
    }
    pub fn index_distinct(&self, rel: &Relation, id: u32) -> u64 {
        match rel.kind {
            RelKind::Table => self.db.table(rel.id).map_or(0, |t| t.index_stats(id).1),
            _ => 0,
        }
    }
    /// Repete uma escrita até que conflitos com transações ativas se resolvam.
    pub fn write<T>(&self, c: &Ctx, t: &Table, op: impl FnMut() -> Result<T, Conflict>) -> Res<Option<T>> {
        self.write_else(c, t, op, |h| concurrent(h))
    }
    /// O mesmo, com o erro a dar quando a espera não é permitida ou se esgota.
    pub fn write_else<T>(&self, c: &Ctx, t: &Table, mut op: impl FnMut() -> Result<T, Conflict>, busy: impl Fn(u64) -> Error) -> Res<Option<T>> {
        let wait = |h: u64| self.db.wait_tx(c.tx.id, h, c.tx.mode.timeout, &self.cancel);
        let blocked = |e: &Error| e.is("lock_conflict") || e.is("lock_timeout");
        c.tx.check_room()?;
        loop {
            match op() {
                Ok(v) => return Ok(Some(v)),
                Err(Conflict::Gone) => return Ok(None),
                Err(Conflict::Err(e)) => return Err(e),
                Err(Conflict::Wait(h)) => wait(h).map_err(|e| if blocked(&e) { busy(h) } else { e })?,
                Err(Conflict::Busy(h, ix, k)) => wait(h).map_err(|e| if blocked(&e) { self.duplicate(t, ix, &k) } else { e })?,
                Err(Conflict::Update(h)) => {
                    let mut e = concurrent(h);
                    e.0.wait_for = Some(h);
                    return Err(e);
                }
                Err(Conflict::Duplicate(ix, k)) => return Err(self.duplicate(t, ix, &k)),
            }
        }
    }
    /// Erro de chave duplicada, com o nome da restrição ou do índice.
    pub fn duplicate(&self, t: &Table, ix: u32, key: &[u8]) -> Error {
        let cat = self.catalog();
        let Some(i) = cat.indexes.values().find(|i| i.id == ix) else { return gds("no_dup").s("?") };
        let e = match cat.constraint_of_index(&i.name) {
            Some((r, c)) => gds("unique_key_violation").s(&c.name).s(&r.name),
            None => gds("no_dup").s(&i.name),
        };
        let _ = t;
        let d = cat.relations.get(&i.table).and_then(|r| describe_key(r, i, key));
        match d {
            Some(d) => e.gds("idx_key_value").s(d),
            None => e,
        }
    }

    // ------------------------------------------------------------ variáveis de contexto

    pub fn get_context(&self, ns: &str, name: &str) -> Res<Value> {
        let tx = self.cur_tx.get();
        let t = |s: &str| Ok(if s.is_empty() { Value::Null } else { str_val(s) });
        match ns {
            "USER_SESSION" => Ok(self.ctx_session.borrow().get(name).map_or(Value::Null, str_val)),
            "USER_TRANSACTION" => Ok(self.ctx_tx.borrow().get(&tx).and_then(|m| m.get(name)).map_or(Value::Null, str_val)),
            "SYSTEM" => match name {
                "ENGINE_VERSION" => t("5.0.5"),
                "NETWORK_PROTOCOL" => t("TCPv4"),
                "WIRE_COMPRESSED" => t(if self.client.compressed { "TRUE" } else { "FALSE" }),
                "WIRE_ENCRYPTED" => t(if self.client.crypt.is_empty() { "FALSE" } else { "TRUE" }),
                "WIRE_CRYPT_PLUGIN" => t(&self.client.crypt),
                "CLIENT_ADDRESS" => t(&self.client.address),
                "CLIENT_HOST" => t(&self.client.host),
                "CLIENT_PID" => t(&self.client.pid.to_string()),
                "CLIENT_PROCESS" => t(&self.client.process),
                "CLIENT_OS_USER" => t(&self.client.os_user),
                "CLIENT_VERSION" => t(&self.client.version),
                "DB_NAME" => t(&self.db.path.display().to_string()),
                "DB_GUID" => t(&self.catalog().guid),
                "DB_FILE_ID" => t(&self.catalog().guid),
                "REPLICATION_SEQUENCE" => t("0"),
                "GLOBAL_CN" => t(&self.db.counters().2.to_string()),
                "ISOLATION_LEVEL" => t(self.tx_mode(tx).1),
                "TRANSACTION_ID" => t(&tx.to_string()),
                "LOCK_TIMEOUT" => t(&self.tx_mode(tx).0),
                "READ_ONLY" => t(self.tx_mode(tx).2),
                "SNAPSHOT_NUMBER" => t(&self.db.counters().2.to_string()),
                "SESSION_ID" => t(&self.id.to_string()),
                "CURRENT_USER" => t(&self.user),
                "CURRENT_ROLE" => t(&self.role.borrow()),
                "EFFECTIVE_USER" => t(&self.user),
                "SESSION_TIMEZONE" => t(&dt::zone_name(self.tz.get())),
                "SESSION_IDLE_TIMEOUT" => t(&self.idle_timeout.get().to_string()),
                "STATEMENT_TIMEOUT" => t(&self.stmt_timeout.get().to_string()),
                "PARALLEL_WORKERS" => t("1"),
                "DECFLOAT_ROUND" => t("HALF_UP"),
                "DECFLOAT_TRAPS" => t("Division_by_zero,Invalid_operation,Overflow"),
                "EXT_CONN_POOL_SIZE" | "EXT_CONN_POOL_IDLE_COUNT" | "EXT_CONN_POOL_ACTIVE_COUNT" | "EXT_CONN_POOL_LIFETIME" => t("0"),
                _ => Err(gds("ctx_var_not_found").s(name).s(ns)),
            },
            "DDL_TRIGGER" => match self.ctx_tx.borrow().get(&u64::MAX) {
                Some(m) => Ok(m.get(name).map_or(Value::Null, str_val)),
                None => Err(gds("sysf_invalid_trig_namespace").s("DDL_TRIGGER").s("RDB$GET_CONTEXT")),
            },
            _ => Err(gds("ctx_namespace_invalid").s(ns).s("RDB$GET_CONTEXT")),
        }
    }
    fn tx_mode(&self, tx: u64) -> (String, &'static str, &'static str) {
        let m = self.ctx_tx.borrow();
        let g = |k: &str| m.get(&tx).and_then(|x| x.get(k)).cloned().unwrap_or_default();
        let iso = match g("\u{1}iso").as_str() {
            "RC" => "READ COMMITTED",
            "TS" => "CONSISTENCY",
            _ => "SNAPSHOT",
        };
        (g("\u{1}wait"), iso, if g("\u{1}ro") == "1" { "TRUE" } else { "FALSE" })
    }
    pub fn set_context(&self, ns: &str, name: &str, v: Option<String>) -> Res<Value> {
        let set = |m: &mut BTreeMap<String, String>| -> Res<Value> {
            if m.len() >= 1000 && !m.contains_key(name) {
                return Err(gds("ctx_too_big"));
            }
            let old = match v {
                Some(v) => m.insert(name.into(), v),
                None => m.remove(name),
            };
            Ok(int(old.is_some() as i32))
        };
        match ns {
            "USER_SESSION" => set(&mut self.ctx_session.borrow_mut()),
            "USER_TRANSACTION" => set(self.ctx_tx.borrow_mut().entry(self.cur_tx.get()).or_default()),
            _ => Err(gds("ctx_namespace_invalid").s(ns).s("RDB$SET_CONTEXT")),
        }
    }

    // ------------------------------------------------------------ expressões

    /// Valor lógico; nulo e desconhecido contam como falso.
    pub fn test(&self, e: &Expr, f: &mut Frame) -> Res<bool> {
        Ok(self.eval(e, f)?.as_bool().unwrap_or(false))
    }

    pub fn eval(&self, e: &Expr, f: &mut Frame) -> Res<Value> {
        use Value::*;
        let tri = |o: Option<bool>| o.map_or(Null, Bool);
        Ok(match e {
            Expr::Const(v) => v.clone(),
            Expr::Param(i) => f.params.get(*i).cloned().unwrap_or(Null),
            Expr::Var(d, i) => f.vars[*d].borrow()[*i].clone(),
            Expr::Field(s, i) => match &f.slots[*s] {
                Some(r) => r.row.get(*i).cloned().unwrap_or(Null),
                None => Null,
            },
            Expr::DbKey(s) => f.slots[*s].as_ref().map_or(Null, |r| funcs::dbkey(r.rel, r.recno)),
            Expr::RecVersion(s) => match &f.slots[*s] {
                Some(r) => self.db.table(r.rel).map_or(int(0), |t| int(t.version(r.recno))),
                None => Null,
            },
            Expr::Guard(s, a) => {
                if s.iter().all(|i| f.slots[*i].is_none()) {
                    Null
                } else {
                    self.eval(a, f)?
                }
            }
            Expr::Cast(a, d) | Expr::Pad(a, d) => {
                let v = self.eval(a, f)?;
                cast(&v, d, &self.sess())?
            }
            Expr::FloatText(a, d) => match self.eval(a, f)? {
                Double(x) => cast(&str_val(fit_double(x, 8, d.text_len() as usize)?), d, &self.sess())?,
                v => cast(&v, d, &self.sess())?,
            },
            Expr::Elem(a, at) => {
                let v = self.eval(a, f)?;
                let at = at.iter().map(|i| self.eval(i, f)).collect::<Res<Vec<_>>>()?;
                crate::array::element(&v, &at)?
            }
            Expr::Recode(a, x, y) => recode(self.eval(a, f)?, *x, *y)?,
            Expr::DomainCheck(a, c) => {
                let v = self.eval(a, f)?;
                self.domain_ok(c, &v, f, || "CAST".into())?;
                v
            }
            Expr::Neg(a) => match self.eval(a, f)? {
                Null => Null,
                Int(v, s) => Int(v.checked_neg().ok_or_else(|| gds("exception_integer_overflow"))?, s),
                Double(x) => Double(-x),
                Dec(d) => Dec(d.neg()),
                v => Double(-v.to_f64()?),
            },
            Expr::Arith(op, a, b, d) => {
                let (x, y) = (self.eval(a, f)?, self.eval(b, f)?);
                arith(*op, &x, &y, d)?
            }
            Expr::ArithDt(op, a, b, d) => {
                let (x, y) = (self.eval(a, f)?, self.eval(b, f)?);
                let r = arith_dt(*op, &x, &y)?;
                if d.ty == Ty::TimestampTz && matches!(r, Ts(..)) { cast(&r, d, &self.sess())? } else { r }
            }
            Expr::Concat(a, b, d) => {
                let (x, y) = (self.eval(a, f)?, self.eval(b, f)?);
                self.concat(x, y, d)?
            }
            Expr::Cmp(op, a, b, c) => {
                let x = self.eval(a, f)?;
                if x.is_null() && *op != Cmp::Same {
                    return Ok(Null);
                }
                let y = self.eval(b, f)?;
                match (x.is_null(), y.is_null()) {
                    (true, true) => Bool(true),
                    (true, _) => Bool(false),
                    (_, true) if *op == Cmp::Same => Bool(false),
                    (_, true) => Null,
                    _ => Bool(op.test(compare(&x, &y, *c))),
                }
            }
            Expr::And(a, b) => {
                let x = self.eval(a, f)?.as_bool();
                if x == Some(false) {
                    return Ok(Bool(false));
                }
                match (x, self.eval(b, f)?.as_bool()) {
                    (_, Some(false)) => Bool(false),
                    (Some(true), Some(true)) => Bool(true),
                    _ => Null,
                }
            }
            Expr::Or(a, b) => {
                let x = self.eval(a, f)?.as_bool();
                if x == Some(true) {
                    return Ok(Bool(true));
                }
                match (x, self.eval(b, f)?.as_bool()) {
                    (_, Some(true)) => Bool(true),
                    (Some(false), Some(false)) => Bool(false),
                    _ => Null,
                }
            }
            Expr::Not(a) => tri(self.eval(a, f)?.as_bool().map(|b| !b)),
            Expr::IsNull(a) => Bool(self.eval(a, f)?.is_null()),
            Expr::Match(m, a, p, esc, c) => {
                let (x, y) = (self.eval(a, f)?, self.eval(p, f)?);
                let esc = match esc {
                    Some(e) => match self.eval(e, f)? {
                        Null => return Ok(Null),
                        v => {
                            let t = v.to_text(&self.sess());
                            let mut it = t.chars();
                            match (it.next(), it.next()) {
                                (Some(c), None) => Some(c),
                                _ => return Err(gds("escape_invalid")),
                            }
                        }
                    },
                    None => None,
                };
                if x.is_null() || y.is_null() {
                    return Ok(Null);
                }
                Bool(self.matches(*m, &x, &y, esc, *c)?)
            }
            Expr::In(a, l, c) => {
                let x = self.eval(a, f)?;
                if x.is_null() {
                    return Ok(Null);
                }
                let mut null = false;
                for i in l {
                    let y = self.eval(i, f)?;
                    if y.is_null() {
                        null = true;
                    } else if compare(&x, &y, *c).is_eq() {
                        return Ok(Bool(true));
                    }
                }
                if null { Null } else { Bool(false) }
            }
            Expr::Case(w, els) => {
                for (c, v) in w {
                    if self.test(c, f)? {
                        return self.eval(v, f);
                    }
                }
                self.eval(els, f)?
            }
            Expr::Coalesce(v) => {
                for e in v {
                    let x = self.eval(e, f)?;
                    if !x.is_null() {
                        return Ok(x);
                    }
                }
                Null
            }
            Expr::Func(d, args, t) => {
                let mut v = Vec::with_capacity(args.len());
                for a in args {
                    v.push(self.eval(a, f)?);
                }
                if d.strict && v.iter().any(|x| x.is_null()) {
                    return Ok(Null);
                }
                (d.eval)(&funcs::Cx { att: self, sess: self.sess(), args: &t.1, desc: &t.0 }, &v)?
            }
            Expr::Ctx(c) => self.ctx_var(*c, f),
            Expr::GenId(id, inc, n) => {
                let step = match n {
                    Some(n) => match self.eval(n, f)? {
                        Null => return Ok(Null),
                        v => v.to_i64()?,
                    },
                    None => *inc,
                };
                if *id == 0 { int(0) } else { int(self.db.gen_add(*id, step)) }
            }
            Expr::Call(r, args, _) => {
                let mut v = Vec::with_capacity(args.len());
                for a in args {
                    v.push(self.eval(a, f)?);
                }
                psql::call_function(self, f, r, v)?
            }
            Expr::Sub(q) => {
                let key = Arc::as_ptr(q) as usize;
                if q.cacheable {
                    if let Some(c) = f.cache.get(&key) {
                        if let Cached::Val(v) = &**c {
                            return Ok(v.clone());
                        }
                    }
                }
                let mut c = Cur::new(&q.plan);
                let mut v = Null;
                c.open(self, f)?;
                if c.next(self, f)? {
                    v = self.eval(&q.outs[0], f)?;
                    if c.next(self, f)? {
                        return Err(gds("sing_select_err"));
                    }
                }
                if q.cacheable {
                    f.cache.insert(key, Rc::new(Cached::Val(v.clone())));
                }
                v
            }
            Expr::Exists(q) | Expr::Singular(q) => {
                let key = Arc::as_ptr(q) as usize;
                if q.cacheable {
                    if let Some(c) = f.cache.get(&key) {
                        if let Cached::Val(v) = &**c {
                            return Ok(v.clone());
                        }
                    }
                }
                let mut c = Cur::new(&q.plan);
                c.open(self, f)?;
                let mut r = c.next(self, f)?;
                if r && matches!(e, Expr::Singular(_)) {
                    r = !c.next(self, f)?;
                }
                if q.cacheable {
                    f.cache.insert(key, Rc::new(Cached::Val(Bool(r))));
                }
                Bool(r)
            }
            Expr::InSet(a, q, class) => {
                let x = self.eval(a, f)?;
                let key = Arc::as_ptr(q) as usize;
                let set = match f.cache.get(&key) {
                    Some(c) => c.clone(),
                    None => {
                        let mut c = Cur::new(&q.plan);
                        let (mut keys, mut null, mut empty) = (HashSet::new(), false, true);
                        c.open(self, f)?;
                        while c.next(self, f)? {
                            empty = false;
                            let v = self.eval(&q.outs[0], f)?;
                            if v.is_null() {
                                null = true;
                            } else {
                                let mut k = vec![];
                                push_key(&mut k, &v, *class);
                                keys.insert(k);
                            }
                        }
                        let r = Rc::new(Cached::Set { keys, null, empty });
                        f.cache.insert(key, r.clone());
                        r
                    }
                };
                let Cached::Set { keys, null, empty } = &*set else { return Ok(Null) };
                if *empty {
                    return Ok(Bool(false));
                }
                if x.is_null() {
                    return Ok(Null);
                }
                let mut k = vec![];
                push_key(&mut k, &x, *class);
                if keys.contains(&k) {
                    Bool(true)
                } else if *null {
                    Null
                } else {
                    Bool(false)
                }
            }
            Expr::Quant(op, all, a, q, coll) => {
                let x = self.eval(a, f)?;
                let mut c = Cur::new(&q.plan);
                c.open(self, f)?;
                let mut null = false;
                while c.next(self, f)? {
                    let y = self.eval(&q.outs[0], f)?;
                    if x.is_null() || y.is_null() {
                        null = true;
                        continue;
                    }
                    if op.test(compare(&x, &y, *coll)) != *all {
                        return Ok(Bool(!*all));
                    }
                }
                if null { Null } else { Bool(*all) }
            }
        })
    }

    fn concat(&self, x: Value, y: Value, d: &Desc) -> Res<Value> {
        if x.is_null() || y.is_null() {
            return Ok(Value::Null);
        }
        Ok(match (&x, &y) {
            (Value::Str(a), Value::Str(b)) => {
                let mut s = String::with_capacity(a.len() + b.len());
                s.push_str(a);
                s.push_str(b);
                if s.len() > 65535 && charset::byte_len(d.cs, &s) > 65535 {
                    return Err(gds("concat_overflow"));
                }
                str_val(s)
            }
            (Value::Blob(a), Value::Blob(b)) => {
                let mut v = a.data()?.into_owned();
                v.extend_from_slice(&b.data()?);
                Value::Blob(Blob::make(a.sub, a.cs, v))
            }
            _ => {
                let s = self.sess();
                let mut v = x.bytes(&s);
                v.extend(y.bytes(&s));
                Value::Bytes(v.into())
            }
        })
    }

    fn matches(&self, m: Match, x: &Value, y: &Value, esc: Option<char>, c: charset::Coll) -> Res<bool> {
        let s = self.sess();
        let raw = |v: &Value| match v {
            Value::Bytes(b) => b.iter().map(|&b| b as char).collect(),
            Value::Blob(b) if b.sub != 1 => b.data_noted().iter().map(|&b| b as char).collect(),
            v => v.to_text(&s),
        };
        let (a, b): (String, String) = (raw(x), raw(y));
        let fold = |t: String| if c.ci || c.ai { charset::fold(&t, c) } else { t };
        Ok(match m {
            Match::Starting => fold(a).starts_with(&fold(b)),
            Match::Containing => {
                let up = |t: String| fold(t).to_uppercase();
                up(a).contains(&up(b))
            }
            Match::Like => {
                let (a, b): (Vec<char>, Vec<char>) = (fold(a).chars().collect(), fold(b).chars().collect());
                pattern::like(&a, &b, esc)?
            }
            Match::Similar => {
                let key = (fold(b), esc);
                let hit = self.similar.borrow().get(&key).cloned();
                let p = match hit {
                    Some(p) => p,
                    None => {
                        let p = Rc::new(pattern::Similar::new(&key.0, esc)?);
                        let mut m = self.similar.borrow_mut();
                        if m.len() > 64 {
                            m.clear();
                        }
                        m.insert(key, p.clone());
                        p
                    }
                };
                p.matches(&fold(a).chars().collect::<Vec<_>>())
            }
        })
    }

    pub fn domain_ok(&self, c: &DomainCheck, v: &Value, f: &mut Frame, what: impl Fn() -> String) -> Res<()> {
        if c.not_null && v.is_null() {
            return Err(gds("not_valid").s(what()).s("*** null ***"));
        }
        if let Some((s, e)) = &c.check {
            let old = f.slots[*s].replace(Rec::of(vec![v.clone()]));
            let ok = self.eval(e, f)?;
            f.slots[*s] = old;
            if ok.as_bool() == Some(false) {
                let t = if v.is_null() { "*** null ***".into() } else { v.to_text(&self.sess()) };
                return Err(gds("not_valid").s(what()).s(t));
            }
        }
        Ok(())
    }

    fn ctx_var(&self, c: CtxVar, f: &Frame) -> Value {
        let s = self.sess();
        let trunc = |t: u32, p: u8| {
            let m = 10u32.pow(4 - (p as u32).min(4));
            t / m * m
        };
        let (ld, lt) = s.local();
        let err = |x: &dyn Fn(&Error) -> Value| f.err.as_ref().map_or(Value::Null, x);
        match c {
            CtxVar::Date => Value::Date(ld),
            CtxVar::Time(p) => Value::TimeTz(dt::time_to_utc(trunc(lt, p), s.tz), s.tz),
            CtxVar::Timestamp(p) => Value::TsTz(s.now.0, trunc(s.now.1, p), s.tz),
            CtxVar::LocalTime(p) => Value::Time(trunc(lt, p)),
            CtxVar::LocalTimestamp(p) => Value::Ts(ld, trunc(lt, p)),
            CtxVar::User => str_val(&self.user),
            CtxVar::Role => str_val(&*self.role.borrow()),
            CtxVar::Connection => int(self.id),
            CtxVar::Transaction => int(f.ctx.tx.id),
            CtxVar::RowCount => int(f.row_count),
            CtxVar::SqlCode => f.err.as_ref().map_or(int(0), |e| int(e.sqlcode())),
            CtxVar::GdsCode => f.err.as_ref().map_or(int(0), |e| int(e.gdscode())),
            CtxVar::SqlState => str_val(f.err.as_ref().map_or("00000", |e| e.sqlstate())),
            CtxVar::ErrException => err(&|e| e.0.exception.as_ref().map_or(Value::Null, str_val)),
            CtxVar::ErrMessage => err(&|e| str_val(e.message())),
            CtxVar::Inserting => Value::Bool(f.action == 'I'),
            CtxVar::Updating => Value::Bool(f.action == 'U'),
            CtxVar::Deleting => Value::Bool(f.action == 'D'),
            CtxVar::Resetting => Value::Bool(f.action == 'R'),
        }
    }
}

fn describe_key(r: &Relation, i: &Index, key: &[u8]) -> Option<String> {
    let _ = key;
    if i.expr.is_some() {
        return None;
    }
    // Os valores são decodificados de volta a partir da chave.
    let mut p = key;
    let mut v = vec![];
    for c in &i.cols {
        let d = r.field(c)?.desc;
        v.push(format!("\"{c}\" = {}", unkey(&mut p, &d)?));
    }
    Some(format!("({})", v.join(", ")))
}
/// Texto do próximo componente de uma chave codificada.
fn unkey(p: &mut &[u8], d: &Desc) -> Option<String> {
    let (&t, rest) = p.split_first()?;
    *p = rest;
    if t == 0 {
        return Some("NULL".into());
    }
    let mut take = |n: usize| -> Option<&[u8]> {
        let (a, b) = p.split_at_checked(n)?;
        *p = b;
        Some(a)
    };
    let s = Sess::default();
    Some(match KeyClass::of(d) {
        KeyClass::Int(sc) => {
            if take(1)?[0] != 0x80 {
                let x = u128::from_be_bytes(take(16)?.try_into().ok()?) ^ (1 << 127);
                return Some(fmt_scaled(x as i128, sc));
            }
            let x = u64::from_be_bytes(take(8)?.try_into().ok()?) ^ (1 << 63);
            fmt_scaled(x as i64 as i128, sc)
        }
        KeyClass::Text(c) if c == Default::default() => {
            let mut o = vec![];
            loop {
                let b = take(1)?[0];
                if b == 0 {
                    if take(1)?[0] == 0 {
                        break;
                    }
                }
                o.push(b);
            }
            format!("'{}'", String::from_utf8(o).ok()?)
        }
        KeyClass::Dt => {
            let day = |b: &[u8]| Some((u32::from_be_bytes(b.try_into().ok()?) ^ (1 << 31)) as i32);
            let v = match d.ty {
                Ty::Date => Value::Date(day(take(4)?)?),
                Ty::Timestamp => Value::Ts(day(take(4)?)?, u32::from_be_bytes(take(4)?.try_into().ok()?)),
                Ty::Time => Value::Time(u32::from_be_bytes(take(4)?.try_into().ok()?)),
                Ty::Bool => return Some(if take(1)?[0] == 1 { "TRUE" } else { "FALSE" }.into()),
                _ => return None,
            };
            format!("'{}'", v.to_text(&s))
        }
        _ => return None,
    })
}

// ---------------------------------------------------------------- índices

struct KeyEval {
    att: Att,
    frame: Frame,
}
thread_local! {
    /// Avaliadores de índices por expressão, por thread.
    static KEYS: RefCell<HashMap<usize, KeyEval>> = RefCell::default();
}

/// Função de chave de um índice.
pub fn make_key(cat: &Catalog, ix: &Index) -> Res<KeyFn> {
    let rel = cat.relations.get(&ix.table).cloned().ok_or_else(|| gds("relnotdef").s(&ix.table))?;
    let simple: Option<Vec<(usize, KeyClass)>> = if ix.expr.is_none() && ix.cond.is_none() {
        ix.cols.iter().map(|c| rel.field(c).filter(|f| !f.retyped && f.computed.is_none()).map(|f| (f.id, KeyClass::of(&f.desc)))).collect()
    } else {
        None
    };
    if let Some(v) = simple {
        return Ok(Arc::new(move |r: &[Value]| {
            let mut k = Vec::with_capacity(16);
            for (i, c) in &v {
                push_key(&mut k, r.get(*i).unwrap_or(&Value::Null), *c);
            }
            Ok(Some(k))
        }));
    }
    let cat = Arc::new(cat.clone());
    let att = Att::detached(cat.clone());
    let mut c = Compiler::new(&att, cat.clone(), "");
    let slot = c.slot();
    let exprs = Arc::new(c.index_exprs(ix, &rel, slot)?);
    let cond = Arc::new(c.index_cond(ix, &rel, slot)?);
    let n = c.nslots;
    if exprs.iter().any(|e| e.0.volatile()) {
        return Err(gds("no_meta_update").gds("wish_list"));
    }
    let id = Arc::as_ptr(&exprs) as usize;
    Ok(Arc::new(move |r: &[Value]| {
        KEYS.with(|m| {
            let mut m = m.borrow_mut();
            if m.len() > 256 {
                m.clear();
            }
            let KeyEval { att, frame } = m.entry(id).or_insert_with(|| {
                let att = Att::detached(cat.clone());
                let tx = Arc::new(att.db.begin(0, TxMode { read_only: true, timeout: Some(0), read_committed: false, opts: 0 }));
                KeyEval { frame: Frame::new(Ctx::new(&tx), n, Rc::new([])), att }
            });
            frame.slots.resize(n.max(frame.slots.len()), None);
            frame.slots[slot] = Some(Rec::of(r.to_vec()));
            if let Some(c) = &*cond {
                if !att.test(c, frame)? {
                    return Ok(None);
                }
            }
            let mut k = vec![];
            for (e, d) in exprs.iter() {
                let v = att.eval(e, frame).map_err(|e| gds("expression_eval_index").s("").s("").chain(&e))?;
                push_key(&mut k, &v, KeyClass::of(d));
            }
            Ok(Some(k))
        })
    }))
}

/// Adapta um valor de busca à codificação da coluna indexada.
fn probe_value(v: Value, d: &Desc) -> Value {
    match (d.ty, v) {
        (Ty::Date, Value::Ts(x, _)) => Value::Date(x),
        (Ty::Timestamp, Value::Date(x)) => Value::Ts(x, 0),
        (_, v) => v,
    }
}

// ---------------------------------------------------------------- cursores

struct ScanSt {
    table: Arc<Table>,
    snap: Snap,
    index: Option<u32>,
    rev: bool,
    ranges: Vec<Range>,
    after: Option<(Box<[u8]>, u64)>,
    next: Option<u64>,
    /// Registros criados depois da abertura não são vistos.
    end: u64,
    buf: Vec<(u64, Row)>,
    pos: usize,
    batch: usize,
}

struct Level {
    parent: Rec,
    cur: Cur,
    inner: Saved,
    open: bool,
}

enum St {
    Closed,
    Dual(bool),
    Scan(Box<ScanSt>),
    File(Box<crate::extfile::Scan>),
    Rows(Vec<Rec>, usize),
    Saved(Vec<Saved>, usize),
    /// Ordenados, com os blobs que os arquivos temporários citam.
    Sorted(Sorted<Saved>, Vec<Arc<Blob>>),
    /// Distintos que não couberam na memória: iguais vêm juntos.
    Unique(Sorted<Saved>, Vec<Arc<Blob>>, Option<Vec<u8>>),
    Proc(Box<ProcRun>),
    Join { left: bool, matched: bool },
    Full { right: Vec<(Saved, bool)>, pos: usize, left: bool, matched: bool, tail: bool },
    Hash { map: Chains, rows: Stash<Saved>, blobs: Vec<Arc<Blob>>, hit: u32, left: bool, matched: bool },
    Concat(usize),
    Limit(i64, i64),
    Rec(Vec<Level>),
    Once(bool),
}

pub struct Cur {
    pub plan: Arc<Plan>,
    st: St,
    kids: Vec<Cur>,
}

const NIL: u32 = u32::MAX;
/// Tabela de junção: linhas com o mesmo hash encadeadas na ordem de chegada. Chaves
/// diferentes podem cair na mesma cadeia, porque a condição da junção é sempre refeita.
#[derive(Default)]
struct Chains {
    ends: HashMap<u64, (u32, u32), std::hash::BuildHasherDefault<Direct>>,
    next: Vec<u32>,
    seed: std::hash::RandomState,
}
impl Chains {
    fn hash(&self, k: &[u8]) -> u64 {
        std::hash::BuildHasher::hash_one(&self.seed, k)
    }
    /// Acrescenta a próxima linha.
    fn push(&mut self, k: &[u8]) -> Res<()> {
        let n = self.next.len() as u32;
        if n == NIL {
            return Err(gds("random").s("hash join too large"));
        }
        let h = self.hash(k);
        self.next.push(NIL);
        let e = self.ends.entry(h).or_insert((n, n));
        if e.1 != n {
            self.next[e.1 as usize] = n;
            e.1 = n;
        }
        Ok(())
    }
    fn first(&self, k: &[u8]) -> u32 {
        self.ends.get(&self.hash(k)).map_or(NIL, |e| e.0)
    }
}
/// O hash já vem pronto.
#[derive(Default)]
struct Direct(u64);
impl std::hash::Hasher for Direct {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, _: &[u8]) {}
    fn write_u64(&mut self, v: u64) {
        self.0 = v;
    }
}

const MAX_RECURSION: usize = 1024;

impl Cur {
    pub fn new(p: &Arc<Plan>) -> Cur {
        // Membros recursivos são abertos por nível, sob demanda.
        let kids = match &**p {
            Plan::Recursive { anchor, .. } => vec![Cur::new(anchor)],
            p => p.children().into_iter().map(Cur::new).collect(),
        };
        Cur { plan: p.clone(), st: St::Closed, kids }
    }

    pub fn open(&mut self, a: &Att, f: &mut Frame) -> Res<()> {
        let plan = self.plan.clone();
        self.st = match &*plan {
            Plan::Dual => St::Dual(true),
            Plan::Empty => St::Dual(false),
            Plan::Scan { rel, access, .. } if rel.kind == RelKind::External => {
                let mut s = a.ext_scan(rel)?;
                if let Access::DbKey(e) = access {
                    let v = a.eval(e, f)?;
                    let k = if v.is_null() { None } else { funcs::split_dbkey(&v.bytes(&a.sess())) };
                    s.only(k.filter(|k| k.0 == rel.id).map(|k| k.1))?;
                }
                St::File(Box::new(s))
            }
            Plan::Scan { rel, access, .. } => St::Scan(Box::new(open_scan(a, f, rel, access)?)),
            Plan::Sys { rel, .. } => St::Rows(sys::rows(a, f, rel)?.into_iter().enumerate().map(|(i, row)| Rec { row, rel: rel.id, recno: i as u64 + 1 }).collect(), 0),
            Plan::Proc { call, args, .. } => {
                let mut v = vec![];
                for e in args {
                    v.push(a.eval(e, f)?);
                }
                St::Proc(Box::new(psql::open_procedure(a, f, call, v)?))
            }
            Plan::RecRef { .. } | Plan::Filter(..) | Plan::Project { .. } | Plan::Lock { .. } => {
                if let Some(k) = self.kids.first_mut() {
                    k.open(a, f)?;
                }
                St::Once(true)
            }
            Plan::Loop(..) | Plan::Left(..) => {
                self.kids[0].open(a, f)?;
                St::Join { left: false, matched: false }
            }
            Plan::Full(_, _, _, _, rs) => {
                let mut right = vec![];
                self.kids[1].open(a, f)?;
                while self.kids[1].next(a, f)? {
                    right.push((f.save(rs), false));
                }
                self.kids[0].open(a, f)?;
                St::Full { right, pos: 0, left: false, matched: false, tail: false }
            }
            Plan::Hash { rk, colls, slots, .. } => {
                let mut map = Chains::default();
                let (mut rows, mut blobs) = (Stash::new(&a.db.work_dir()), vec![]);
                self.kids[1].open(a, f)?;
                while self.kids[1].next(a, f)? {
                    if let Some(k) = hash_key(a, f, rk, colls)? {
                        map.push(&k)?;
                        rows.push(&mut blobs, f.save(slots))?;
                    }
                }
                self.kids[0].open(a, f)?;
                St::Hash { map, rows, blobs, hit: NIL, left: false, matched: false }
            }
            Plan::Agg { keys, aggs, grouped, .. } => {
                let c = &mut self.kids[0];
                c.open(a, f)?;
                let mut groups: BTreeMap<Vec<u8>, (Vec<Value>, Vec<Acc>)> = BTreeMap::new();
                let fresh = || aggs.iter().map(Acc::new).collect::<Vec<_>>();
                if !*grouped {
                    groups.insert(vec![], (vec![], fresh()));
                }
                let mut n = 0u32;
                while c.next(a, f)? {
                    n = n.wrapping_add(1);
                    if n % 4096 == 0 {
                        a.check_cancel()?;
                    }
                    let mut k = vec![];
                    let mut vals = Vec::with_capacity(keys.len());
                    for (e, class) in keys {
                        let v = a.eval(e, f)?;
                        push_key(&mut k, &v, *class);
                        vals.push(v);
                    }
                    let g = groups.entry(k).or_insert_with(|| (vals, fresh()));
                    for (x, d) in g.1.iter_mut().zip(aggs) {
                        x.step(a, f, d)?;
                    }
                }
                let mut rows = Vec::with_capacity(groups.len());
                for (_, (mut v, accs)) in groups {
                    for (x, d) in accs.iter().zip(aggs) {
                        v.push(x.finish(d)?);
                    }
                    rows.push(Rec::of(v));
                }
                St::Rows(rows, 0)
            }
            Plan::Window { wins, slots, .. } => {
                let mut rows = vec![];
                self.kids[0].open(a, f)?;
                while self.kids[0].next(a, f)? {
                    rows.push(f.save(slots));
                }
                St::Saved(windows(a, f, rows, wins, slots)?, 0)
            }
            Plan::Distinct { slot, classes, .. } => {
                let mut m: BTreeMap<Vec<u8>, Rec> = BTreeMap::new();
                let (mut bytes, mut blobs) = (0, vec![]);
                let mut spill: Option<Sorter<Saved>> = None;
                self.kids[0].open(a, f)?;
                while self.kids[0].next(a, f)? {
                    let Some(r) = f.slots[*slot].clone() else { continue };
                    let mut k = vec![];
                    for (v, c) in r.row.iter().zip(classes) {
                        push_key(&mut k, v, *c);
                    }
                    if let std::collections::btree_map::Entry::Vacant(e) = m.entry(k) {
                        bytes += e.key().len() + crate::disk::row_size(&r.row) + 64;
                        e.insert(r);
                    }
                    if bytes > crate::disk::work_mem() {
                        let s = spill.get_or_insert_with(|| Sorter::new(&a.db.work_dir()));
                        for (k, r) in std::mem::take(&mut m) {
                            s.push(&mut blobs, k, vec![Some(r)])?;
                        }
                        bytes = 0;
                    }
                }
                if let Some(mut s) = spill {
                    for (k, r) in m {
                        s.push(&mut blobs, k, vec![Some(r)])?;
                    }
                    self.st = St::Unique(s.finish(&mut blobs)?, blobs, None);
                    return Ok(());
                }
                St::Rows(m.into_values().collect(), 0)
            }
            Plan::Concat(_) => {
                if let Some(k) = self.kids.first_mut() {
                    k.open(a, f)?;
                }
                St::Concat(0)
            }
            Plan::Sort { keys, slots, .. } => {
                let (mut rows, mut blobs) = (Sorter::new(&a.db.work_dir()), vec![]);
                self.kids[0].open(a, f)?;
                while self.kids[0].next(a, f)? {
                    rows.push(&mut blobs, sort_bytes(a, f, keys)?, f.save(slots))?;
                }
                St::Sorted(rows.finish(&mut blobs)?, blobs)
            }
            Plan::Limit { skip, first, to, .. } => {
                let mut num = |e: &Option<Expr>, err: &str| -> Res<Option<i64>> {
                    let Some(e) = e else { return Ok(None) };
                    let v = a.eval(e, f)?;
                    let n = if v.is_null() { 0 } else { v.to_i64()? };
                    if n < 0 && !*to { Err(gds(err)) } else { Ok(Some(n)) }
                };
                let (s, n) = (num(skip, "bad_skip_param")?, num(first, "bad_limit_param")?);
                let (s, n) = if *to {
                    let (lo, hi) = (s.unwrap_or(1), n.unwrap_or(0));
                    if lo < 1 {
                        return Err(gds("bad_skip_param"));
                    }
                    (lo - 1, (hi - lo + 1).max(0))
                } else {
                    (s.unwrap_or(0), n.unwrap_or(i64::MAX))
                };
                self.kids[0].open(a, f)?;
                St::Limit(s, n)
            }
            Plan::Recursive { .. } => {
                self.kids[0].open(a, f)?;
                St::Rec(vec![])
            }
        };
        Ok(())
    }

    pub fn next(&mut self, a: &Att, f: &mut Frame) -> Res<bool> {
        let Cur { plan, st, kids } = self;
        match &**plan {
            Plan::Dual | Plan::Empty | Plan::RecRef { .. } => {
                let St::Dual(b) = st else {
                    let St::Once(b) = st else { return Ok(false) };
                    return Ok(std::mem::take(b));
                };
                Ok(std::mem::take(b))
            }
            Plan::Scan { slot, rel, .. } => {
                if let St::File(s) = st {
                    f.slots[*slot] = s.next()?.map(|(recno, row)| Rec { row: row.into(), rel: rel.id, recno });
                    return Ok(f.slots[*slot].is_some());
                }
                let St::Scan(s) = st else { return Ok(false) };
                if s.pos >= s.buf.len() && !s.refill(a)? {
                    f.slots[*slot] = None;
                    return Ok(false);
                }
                let (n, r) = &mut s.buf[s.pos];
                let row = std::mem::replace(r, empty_row());
                f.slots[*slot] = Some(Rec { row, rel: rel.id, recno: *n });
                s.pos += 1;
                Ok(true)
            }
            Plan::Sys { slot, .. } | Plan::Agg { slot, .. } | Plan::Distinct { slot, .. } => {
                if let St::Unique(v, blobs, last) = st {
                    while let Some((k, mut r)) = v.next(blobs)? {
                        if last.as_ref() != Some(&k) {
                            *last = Some(k);
                            f.slots[*slot] = r.pop().flatten();
                            return Ok(true);
                        }
                    }
                    f.slots[*slot] = None;
                    return Ok(false);
                }
                let St::Rows(v, i) = st else { return Ok(false) };
                let r = v.get(*i).cloned();
                *i += 1;
                f.slots[*slot] = r;
                Ok(f.slots[*slot].is_some())
            }
            Plan::Proc { slot, .. } => {
                let St::Proc(p) = st else { return Ok(false) };
                f.slots[*slot] = p.next(a)?.map(Rec::of);
                Ok(f.slots[*slot].is_some())
            }
            Plan::Filter(_, e) => {
                while kids[0].next(a, f)? {
                    if a.test(e, f)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Plan::Project { exprs, slot, .. } => {
                if !kids[0].next(a, f)? {
                    f.slots[*slot] = None;
                    return Ok(false);
                }
                let mut v = Vec::with_capacity(exprs.len());
                for e in exprs {
                    v.push(a.eval(e, f)?);
                }
                f.slots[*slot] = Some(Rec::of(v));
                Ok(true)
            }
            Plan::Lock { slot, rel, skip_locked, .. } => {
                while kids[0].next(a, f)? {
                    let Some(r) = f.slots[*slot].clone() else { continue };
                    if lock_record(a, &f.ctx, rel, r.recno, *skip_locked)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Plan::Loop(..) => {
                let St::Join { left, .. } = st else { return Ok(false) };
                loop {
                    if !*left {
                        if !kids[0].next(a, f)? {
                            return Ok(false);
                        }
                        kids[1].open(a, f)?;
                        *left = true;
                    }
                    if kids[1].next(a, f)? {
                        return Ok(true);
                    }
                    *left = false;
                }
            }
            Plan::Left(_, _, rs) => {
                let St::Join { left, matched } = st else { return Ok(false) };
                loop {
                    if !*left {
                        if !kids[0].next(a, f)? {
                            return Ok(false);
                        }
                        kids[1].open(a, f)?;
                        (*left, *matched) = (true, false);
                    }
                    if kids[1].next(a, f)? {
                        *matched = true;
                        return Ok(true);
                    }
                    *left = false;
                    if !*matched {
                        f.clear(rs);
                        return Ok(true);
                    }
                }
            }
            Plan::Full(_, _, on, ls, rs) => {
                let St::Full { right, pos, left, matched, tail } = st else { return Ok(false) };
                loop {
                    if *tail {
                        while *pos < right.len() {
                            *pos += 1;
                            if !right[*pos - 1].1 {
                                f.clear(ls);
                                f.load(rs, &right[*pos - 1].0);
                                return Ok(true);
                            }
                        }
                        return Ok(false);
                    }
                    if !*left {
                        *pos = 0;
                        if !kids[0].next(a, f)? {
                            *tail = true;
                            continue;
                        }
                        (*left, *matched) = (true, false);
                    }
                    while *pos < right.len() {
                        *pos += 1;
                        f.load(rs, &right[*pos - 1].0);
                        if a.test(on, f)? {
                            right[*pos - 1].1 = true;
                            *matched = true;
                            return Ok(true);
                        }
                    }
                    *left = false;
                    if !*matched {
                        f.clear(rs);
                        return Ok(true);
                    }
                }
            }
            Plan::Hash { lk, colls, slots, on, outer, .. } => {
                let St::Hash { map, rows, blobs, hit, left, matched } = st else { return Ok(false) };
                loop {
                    if !*left {
                        if !kids[0].next(a, f)? {
                            return Ok(false);
                        }
                        *hit = hash_key(a, f, lk, colls)?.map_or(NIL, |k| map.first(&k));
                        (*left, *matched) = (true, false);
                    }
                    'probe: while *hit != NIL {
                        f.load(slots, &rows.get(blobs, *hit as usize)?);
                        *hit = map.next[*hit as usize];
                        for c in on {
                            if !a.test(c, f)? {
                                continue 'probe;
                            }
                        }
                        *matched = true;
                        return Ok(true);
                    }
                    *left = false;
                    if *outer && !*matched {
                        f.clear(slots);
                        return Ok(true);
                    }
                }
            }
            Plan::Window { slot, slots, .. } => {
                let St::Saved(v, i) = st else { return Ok(false) };
                let Some(r) = v.get_mut(*i).map(std::mem::take) else { return Ok(false) };
                *i += 1;
                f.load(slots, &r);
                f.slots[*slot] = r.last().cloned().flatten();
                Ok(true)
            }
            Plan::Sort { slots, .. } => {
                let St::Sorted(v, blobs) = st else { return Ok(false) };
                let Some((_, r)) = v.next(blobs)? else { return Ok(false) };
                f.load(slots, &r);
                Ok(true)
            }
            Plan::Concat(_) => {
                let St::Concat(i) = st else { return Ok(false) };
                loop {
                    let Some(k) = kids.get_mut(*i) else { return Ok(false) };
                    if k.next(a, f)? {
                        return Ok(true);
                    }
                    *i += 1;
                    if let Some(k) = kids.get_mut(*i) {
                        k.open(a, f)?;
                    }
                }
            }
            Plan::Limit { .. } => {
                let St::Limit(skip, n) = st else { return Ok(false) };
                if *n <= 0 {
                    return Ok(false);
                }
                while *skip > 0 {
                    *skip -= 1;
                    if !kids[0].next(a, f)? {
                        *n = 0;
                        return Ok(false);
                    }
                }
                *n -= 1;
                kids[0].next(a, f)
            }
            Plan::Recursive { member, out, parent, inner, .. } => {
                let St::Rec(stack) = st else { return Ok(false) };
                // O registro pai pertence também a uma eventual recursão externa.
                while let Some(l) = stack.last_mut() {
                    f.slots[*parent] = Some(l.parent.clone());
                    if l.open {
                        f.load(inner, &l.inner);
                    } else {
                        l.cur.open(a, f)?;
                        l.open = true;
                    }
                    if l.cur.next(a, f)? {
                        l.inner = f.save(inner);
                        if stack.len() >= MAX_RECURSION {
                            return Err(gds("req_depth_exceeded").n(MAX_RECURSION as i32));
                        }
                        if let Some(r) = f.slots[*out].clone() {
                            stack.push(Level { parent: r, cur: Cur::new(member), inner: vec![], open: false });
                        }
                        return Ok(true);
                    }
                    stack.pop();
                }
                if kids[0].next(a, f)? {
                    if let Some(r) = f.slots[*out].clone() {
                        stack.push(Level { parent: r, cur: Cur::new(member), inner: vec![], open: false });
                    }
                    return Ok(true);
                }
                Ok(false)
            }
        }
    }
}

fn concurrent(h: u64) -> Error {
    gds("deadlock").gds("update_conflict").gds("concurrent_transaction").n(h as i32)
}

pub fn priv_name(p: char) -> &'static str {
    match p {
        'S' => "SELECT",
        'I' => "INSERT",
        'U' => "UPDATE",
        'D' => "DELETE",
        'R' => "REFERENCES",
        'X' => "EXECUTE",
        _ => "USAGE",
    }
}

fn empty_row() -> Row {
    thread_local!(static E: Row = Vec::new().into());
    E.with(|e| e.clone())
}

/// Bloqueia um registro; `false` se ele deve ser pulado.
pub fn lock_record(a: &Att, c: &Ctx, rel: &Relation, recno: u64, skip: bool) -> Res<bool> {
    if c.tx.mode.read_only {
        return Err(gds("read_only_trans"));
    }
    let t = a.table(rel, &c.tx)?;
    let mut fresh = false;
    let r = a.write(c, &t, || {
        let own = t.version(recno) == c.tx.id;
        match t.lock_row(&a.db, c.snap(), recno) {
            Err(Conflict::Wait(_)) if skip => Err(Conflict::Gone),
            Ok(()) => {
                fresh = !own;
                Ok(())
            }
            r => r,
        }
    })?;
    if fresh {
        c.tx.log(&t, recno);
    }
    Ok(r.is_some())
}

fn open_scan(a: &Att, f: &mut Frame, rel: &Relation, access: &Access) -> Res<ScanSt> {
    let table = a.table(rel, &f.ctx.tx)?;
    let end = table.read().next_recno();
    let mut s = ScanSt { table, snap: f.ctx.snap(), index: None, rev: false, ranges: vec![], after: None, next: Some(0), end, buf: vec![], pos: 0, batch: 16 };
    match access {
        Access::Full => {}
        Access::DbKey(e) => {
            s.next = None;
            let v = a.eval(e, f)?;
            if !v.is_null() {
                if let Some((r, n)) = funcs::split_dbkey(&v.bytes(&a.sess())) {
                    if r == rel.id {
                        s.buf.extend(s.table.get(&a.db, s.snap, n)?.map(|r| (n, r)));
                    }
                }
            }
        }
        Access::Index { id, eq, last, descs, order, .. } => {
            s.index = Some(*id);
            s.rev = *order == Some(true);
            s.next = None;
            let mut p = vec![];
            for (e, d) in eq.iter().zip(descs) {
                let v = a.eval(e, f)?;
                push_key(&mut p, &probe_value(v, d), KeyClass::of(d));
            }
            let d = descs.get(eq.len()).copied().unwrap_or(Desc::new(Ty::Long));
            let class = KeyClass::of(&d);
            let full = |mut lo: Vec<u8>, hi: Option<Vec<u8>>| {
                lo.shrink_to_fit();
                Range { lo, hi }
            };
            match last {
                Last::None => s.ranges.push(full(p.clone(), prefix_end(&p))),
                Last::Range(lo, hi) => {
                    let mut key = |e: &Option<Expr>| -> Res<Option<Value>> { e.as_ref().map(|e| a.eval(e, f)).transpose() };
                    let (lo, hi) = (key(lo)?, key(hi)?);
                    if lo.as_ref().is_some_and(Value::is_null) || hi.as_ref().is_some_and(Value::is_null) {
                        return Ok(s);
                    }
                    let mk = |v: Value| {
                        let mut k = p.clone();
                        push_key(&mut k, &probe_value(v, &d), class);
                        k
                    };
                    let lo = lo.map(mk).unwrap_or_else(|| {
                        let mut k = p.clone();
                        k.push(1);
                        k
                    });
                    let hi = hi.map_or_else(|| prefix_end(&p), |v| prefix_end(&mk(v)));
                    s.ranges.push(full(lo, hi));
                }
                Last::Starting(e) => {
                    let v = a.eval(e, f)?;
                    if v.is_null() {
                        return Ok(s);
                    }
                    let mut k = p;
                    push_key(&mut k, &v, class);
                    k.truncate(k.len() - 2);
                    s.ranges.push(full(k.clone(), prefix_end(&k)));
                }
                Last::In(l) => {
                    let mut keys = std::collections::BTreeSet::new();
                    for e in l {
                        let v = a.eval(e, f)?;
                        if !v.is_null() {
                            let mut k = p.clone();
                            push_key(&mut k, &probe_value(v, &d), class);
                            keys.insert(k);
                        }
                    }
                    s.ranges.extend(keys.into_iter().map(|k| full(k.clone(), prefix_end(&k))));
                }
            }
            s.ranges.reverse();
        }
    }
    Ok(s)
}

impl ScanSt {
    fn refill(&mut self, a: &Att) -> Res<bool> {
        self.pos = 0;
        self.buf.clear();
        a.check_cancel()?;
        while self.buf.is_empty() {
            if let Some(ix) = self.index {
                let Some(r) = self.ranges.last() else { return Ok(false) };
                self.after = self.table.index_scan(&a.db, self.snap, ix, r, self.after.as_ref(), self.rev, self.batch, &mut self.buf)?;
                if self.after.is_none() {
                    self.ranges.pop();
                }
                let end = self.end;
                self.buf.retain(|r| r.0 < end);
            } else {
                let Some(n) = self.next else { return Ok(false) };
                self.next = self.table.scan(&a.db, self.snap, n, self.end, self.batch, &mut self.buf)?;
            }
        }
        self.batch = (self.batch * 4).min(1024);
        Ok(true)
    }
}

/// Chave de junção; `None` se algum componente é nulo. Igualdades verdadeiras sempre
/// produzem chaves iguais, mas o inverso não vale: quem usa refaz a comparação.
fn hash_key(a: &Att, f: &mut Frame, e: &[Expr], colls: &[charset::Coll]) -> Res<Option<Vec<u8>>> {
    let mut k = vec![];
    for (e, c) in e.iter().zip(colls) {
        let num = |k: &mut Vec<u8>, x: f64| {
            if x.fract() == 0.0 && x.abs() < 9e15 {
                k.extend_from_slice(&(x as i64).to_be_bytes());
            } else {
                k.extend_from_slice(&(x as f32).to_bits().to_be_bytes());
            }
        };
        match a.eval(e, f)? {
            Value::Null => return Ok(None),
            Value::Int(v, 0) if v.unsigned_abs() < 9_000_000_000_000_000 => k.extend_from_slice(&(v as i64).to_be_bytes()),
            v @ (Value::Int(..) | Value::Double(_) | Value::Dec(_)) => num(&mut k, v.to_f64()?),
            Value::Bytes(b) => {
                let t: String = b.iter().map(|&b| b as char).collect();
                push_key(&mut k, &str_val(t.trim_end_matches('\0')), KeyClass::Text(*c));
            }
            v @ (Value::Str(_) | Value::Blob(_)) => push_key(&mut k, &v, KeyClass::Text(*c)),
            Value::Date(d) => push_key(&mut k, &Value::Ts(d, 0), KeyClass::Dt),
            Value::TsTz(d, t, _) => push_key(&mut k, &Value::Ts(d, t), KeyClass::Dt),
            v => push_key(&mut k, &v, KeyClass::Dt),
        }
        k.push(0xFE);
    }
    Ok(Some(k))
}

/// Chave de ordenação composta, já considerando direção e posição dos nulos.
pub fn sort_bytes(a: &Att, f: &mut Frame, keys: &[SortKey]) -> Res<Vec<u8>> {
    let mut out = vec![];
    for k in keys {
        let v = a.eval(&k.expr, f)?;
        if v.is_null() {
            out.push(if k.nulls_first { 0 } else { 2 });
            continue;
        }
        out.push(1);
        let mut b = vec![];
        push_key(&mut b, &v, k.class);
        if k.desc {
            b.iter_mut().for_each(|x| *x = !*x);
        }
        out.extend(b);
    }
    Ok(out)
}

/// Operador de comparação textual, para mensagens.
pub fn op_name(o: BinOp) -> &'static str {
    match o {
        BinOp::Eq => "=",
        BinOp::Ne => "<>",
        _ => "",
    }
}
