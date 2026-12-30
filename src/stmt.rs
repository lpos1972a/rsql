//! Preparação e execução de instruções, transações e sessão.

use crate::ast::*;
use crate::catalog::*;
use crate::compile::*;
use crate::datetime as dt;
use crate::dml::{self, Dml};
use crate::error::*;
use crate::exec::*;
use crate::plan::*;
use crate::psql::{self, Spec, Unit};
use crate::store::*;
use crate::value::*;
use std::collections::{BTreeMap, HashMap, VecDeque};
use std::rc::Rc;
use std::sync::Arc;
use std::time::{Duration, Instant};

#[derive(Debug)]
pub enum What {
    Select(SelectC),
    Dml(Dml),
    Proc(RoutineRef, Vec<Expr>),
    Block(Arc<Unit>, Vec<Expr>),
    Simple(Box<Stmt>),
}

#[derive(Debug)]
pub struct Prepared {
    /// Código `isc_info_sql_stmt_*`.
    pub kind: u32,
    pub what: What,
    pub params: Vec<Desc>,
    /// Tabela e coluna dos parâmetros do tipo array.
    pub array_params: HashMap<usize, (String, String)>,
    pub cols: Vec<OutCol>,
    pub nslots: usize,
    pub sql: Arc<str>,
    pub version: u64,
    names: Option<Vec<String>>,
}
impl Prepared {
    /// A instrução devolve um conjunto de linhas por cursor.
    pub fn has_cursor(&self) -> bool {
        matches!(self.kind, 1 | 12)
    }
    pub fn plan(&self) -> String {
        match &self.what {
            What::Select(s) => format!("\n{}", s.plan.text()),
            What::Dml(d) => d.plan_text(),
            _ => String::new(),
        }
    }
    pub fn explain(&self) -> String {
        match &self.what {
            What::Select(s) => format!("\nSelect Expression\n{}", s.plan.explain(1)).trim_end().to_string(),
            _ => String::new(),
        }
    }
    pub fn target(&self) -> Option<&(Slot, Arc<Relation>)> {
        match &self.what {
            What::Select(s) => s.target.as_ref(),
            _ => None,
        }
    }
}

enum State {
    Select(Cur),
    Rows(VecDeque<Vec<Value>>),
    Run(Box<psql::ProcRun>),
    Done,
}

/// Resultado aberto de uma instrução.
pub struct Cursor {
    pub p: Arc<Prepared>,
    f: Frame,
    st: State,
    pub counts: dml::Counts,
    /// Transação autônoma a confirmar quando o cursor terminar.
    auto: bool,
    /// Nome dado pelo cliente, para WHERE CURRENT OF.
    pub name: Option<String>,
}
impl Cursor {
    pub fn cols(&self) -> &[OutCol] {
        &self.p.cols
    }
    pub fn affected(&self) -> u64 {
        self.counts.ins + self.counts.upd + self.counts.del
    }
    pub fn tx(&self) -> &Arc<Tx> {
        &self.f.ctx.tx
    }
    pub fn next(&mut self, att: &Att) -> Res<Option<Vec<Value>>> {
        if att.cur_tx.get() != self.f.ctx.tx.id {
            att.enter(&self.f.ctx.tx);
        }
        let r = self.step(att);
        let end = !matches!(r, Ok(Some(_)));
        if let Some(n) = &self.name {
            let rec = if end { None } else { self.p.target().and_then(|(s, _)| self.f.slots[*s].clone()) };
            att.named.borrow_mut().insert(n.clone(), rec);
        }
        if end {
            self.st = State::Done;
            if std::mem::take(&mut self.auto) {
                let tx = self.f.ctx.tx.clone();
                if r.is_ok() { att.commit(&tx)? } else { att.rollback(&tx) }
            }
        }
        r
    }
    fn step(&mut self, att: &Att) -> Res<Option<Vec<Value>>> {
        match &mut self.st {
            State::Select(c) => {
                let What::Select(s) = &self.p.what else { return Ok(None) };
                if !c.next(att, &mut self.f)? {
                    return Ok(None);
                }
                self.counts.sel += 1;
                // O Firebird calcula a lista da última coluna para a primeira.
                let mut v = Vec::with_capacity(s.outs.len());
                for e in s.outs.iter().rev() {
                    v.push(att.eval(e, &mut self.f)?);
                }
                v.reverse();
                crate::value::read_failure()?;
                Ok(Some(v))
            }
            State::Rows(v) => {
                let r = v.pop_front();
                self.counts.sel += (r.is_some() && self.p.has_cursor()) as u64;
                Ok(r)
            }
            State::Run(r) => {
                let v = r.next(att);
                self.counts = dml::Counts { sel: self.counts.sel + matches!(v, Ok(Some(_))) as u64, ..r.0.counts };
                v
            }
            State::Done => Ok(None),
        }
    }
}

fn recode_param(v: Value, from: &Desc, to: &Desc, s: &Sess) -> Res<Value> {
    if v.is_null() {
        return Ok(v);
    }
    let v = if from.is_text() && to.is_text() && from.cs != to.cs && from.cs > 1 && to.cs > 1 { recode(v, from.cs, to.cs)? } else { v };
    cast(&v, to, s)
}

fn proc_cols(name: &str, owner: &str, outs: &[Param]) -> Vec<OutCol> {
    outs.iter()
        .map(|p| OutCol { desc: p.desc.null_if(true), name: p.name.clone(), alias: p.name.clone(), relation: name.into(), rel_alias: name.into(), owner: owner.into() })
        .collect()
}

impl Att {
    // ------------------------------------------------------------ preparação

    pub fn prepare(&self, tx: &Arc<Tx>, sql: &str) -> Res<Arc<Prepared>> {
        self.enter(tx);
        self.compile(sql, None).map(Arc::new)
    }

    fn compile(&self, sql: &str, names: Option<&[String]>) -> Res<Prepared> {
        let (st, _) = crate::parser::parse(sql)?;
        let cat = self.catalog();
        let version = cat.version;
        let mut c = Compiler::new(self, cat.clone(), sql);
        c.named = names.map(|n| n.to_vec());
        let mut cols = vec![];
        let (kind, what) = match st {
            Stmt::Query(q) => {
                let s = c.query(&q)?;
                cols = s.cols.clone();
                (if q.for_update { 12 } else { 1 }, What::Select(s))
            }
            Stmt::Insert(_) | Stmt::Update(_) | Stmt::Delete(_) | Stmt::UpdateOrInsert(_) | Stmt::Merge(_) => {
                let d = c.dml(&st)?;
                cols = d.cols.clone();
                let k = match (&st, cols.is_empty(), d.singleton) {
                    (_, false, true) => 8,
                    (_, false, false) => 1,
                    (Stmt::Update(_), ..) => 3,
                    (Stmt::Delete(_), ..) => 4,
                    _ => 2,
                };
                (k, What::Dml(d))
            }
            Stmt::ExecProc { pkg, name, args, .. } => {
                let (r, ins, _) = c.routine(pkg.as_deref(), &name, false)?;
                let args = c.args(&ins, &args, &name, false)?;
                if let RoutineRef::Stored(k) = &r {
                    if let Some(p) = cat.procedures.get(k) {
                        cols = proc_cols(&p.name, &p.owner, &p.outs);
                    }
                }
                (8, What::Proc(r, args))
            }
            Stmt::ExecBlock(d) => {
                let sig = psql::sig_of(&c, &d)?;
                let mut args = vec![];
                for (p, i) in d.ins.iter().zip(&sig.ins) {
                    let b = p.bind.as_ref().ok_or_else(|| gds("eds_input_prm_mismatch"))?;
                    args.push(c.to(b, &i.desc)?);
                }
                cols = sig.outs.iter().map(|p| out_col(&p.name, &p.name, p.desc.null_if(true))).collect();
                let body = d.body.as_ref().ok_or_else(|| dsql(-104).gds("command_end_err"))?;
                let mut b = Compiler::new(self, cat.clone(), sql);
                let u = psql::compile_unit(&mut b, Spec { kind: None, name: "", sig, body, line: 1, col: 1, trigger: None, func: false })?;
                (if cols.is_empty() { 8 } else { 1 }, What::Block(Arc::new(u), args))
            }
            s => {
                let k = match &s {
                    Stmt::Ddl(_) | Stmt::SetSession(_) => 5,
                    Stmt::SetTransaction(_) => 9,
                    Stmt::Commit(_) => 10,
                    Stmt::Rollback(_) => 11,
                    Stmt::SetGenerator(..) => 13,
                    _ => 14,
                };
                (k, What::Simple(Box::new(s)))
            }
        };
        let params = c.check_params()?;
        let names = c.named.take();
        let array_params = std::mem::take(&mut c.array_params);
        Ok(Prepared { kind, what, params, array_params, cols, nslots: c.nslots, sql: sql.into(), version, names })
    }

    // ------------------------------------------------------------ execução

    /// Executa uma instrução do cliente, com savepoint próprio e reinício em READ COMMITTED.
    pub fn execute(&self, p: &mut Arc<Prepared>, tx: &Arc<Tx>, params: Vec<(Value, Desc)>) -> Res<Cursor> {
        self.enter(tx);
        self.now.set(dt::now_utc());
        self.depth.set(0);
        // O arquivo pode ter sido trocado por outro com o mesmo nome.
        self.ext_file.take();
        let t = self.stmt_timeout.get();
        self.deadline.set((t > 0).then(|| Instant::now() + Duration::from_millis(t as u64)));
        let mut tries = 0;
        loop {
            // A visão vem antes da conferência: o que for eliminado depois dela é preservado.
            let c = Ctx::new(tx);
            if p.version != self.catalog().version && !matches!(p.what, What::Simple(_)) {
                let n = self.compile(&p.sql, None)?;
                if n.cols.len() == p.cols.len() && n.params.len() == p.params.len() {
                    *p = Arc::new(n);
                }
            }
            let v = self.bind(p, params.clone())?;
            let sp = tx.mark("");
            match self.begin_stmt(p, &c, v) {
                Ok(c) => return Ok(c),
                Err(e) => {
                    tx.rollback_to(&sp);
                    self.enter(tx);
                    let retry = tx.mode.read_committed && e.0.wait_for.is_some() && tries < 10;
                    if !retry {
                        return Err(e);
                    }
                    tries += 1;
                }
            }
        }
    }
    fn bind(&self, p: &Prepared, v: Vec<(Value, Desc)>) -> Res<Rc<[Value]>> {
        if v.is_empty() && !p.params.is_empty() {
            return Err(gds("dsql_error").gds("dsql_sqlda_err").gds("dsql_no_input_sqlda"));
        }
        if v.len() != p.params.len() {
            return Err(dsql(-804).gds("dsql_wrong_param_num").n(p.params.len() as i32).n(v.len() as i32));
        }
        let s = self.sess();
        v.into_iter().zip(&p.params).map(|((v, d), t)| recode_param(v, &d, t, &s)).collect::<Res<Vec<_>>>().map(Into::into)
    }

    fn begin_stmt(&self, p: &Arc<Prepared>, c: &Ctx, params: Rc<[Value]>) -> Res<Cursor> {
        let mut f = Frame::new(c.clone(), p.nslots, params);
        let mut counts = dml::Counts::default();
        let args = |f: &mut Frame, v: &[Expr]| v.iter().map(|e| self.eval(e, f)).collect::<Res<Vec<_>>>();
        let st = match &p.what {
            What::Select(s) => {
                let mut cur = Cur::new(&s.plan);
                cur.open(self, &mut f)?;
                State::Select(cur)
            }
            What::Dml(d) => {
                let mut rows = VecDeque::new();
                counts = dml::run(self, &mut f, d, &mut |r| {
                    rows.push_back(r);
                    Ok(())
                })?;
                if d.singleton && rows.len() > 1 {
                    return Err(gds("sing_select_err"));
                }
                if rows.is_empty() && d.singleton && !p.cols.is_empty() {
                    State::Done
                } else {
                    State::Rows(rows)
                }
            }
            What::Proc(r, a) => {
                let v = args(&mut f, a)?;
                let (v, _) = psql::call_procedure(self, &f, r, v)?;
                if p.cols.is_empty() { State::Done } else { State::Rows([v].into()) }
            }
            What::Block(u, a) => {
                let v = args(&mut f, a)?;
                let mut run = psql::Run::new(self, u.clone(), c.clone(), v, None, 0)?;
                if p.cols.is_empty() {
                    run.resume(self)?;
                    counts = run.counts;
                    State::Done
                } else {
                    State::Run(Box::new(psql::ProcRun(run)))
                }
            }
            What::Simple(s) => {
                self.simple(s, c, &p.sql, &mut f)?;
                State::Done
            }
        };
        self.enter(&c.tx);
        Ok(Cursor { p: p.clone(), f, st, counts, auto: false, name: None })
    }

    /// EXECUTE STATEMENT. `None` quando a instrução não devolve linhas.
    pub fn dynamic(&self, sql: &str, names: Option<&[String]>, vals: Vec<(Value, Desc)>, c: &Ctx, auto: bool) -> Res<Option<Cursor>> {
        self.enter(&c.tx);
        let run = || {
            let p = self.compile(sql, names)?;
            if matches!(p.kind, 9..=11 | 14) {
                return Err(gds("exec_sql_invalid_req").s(sql));
            }
            // Parâmetros nomeados podem se repetir ou vir fora de ordem.
            let vals = match (&p.names, names) {
                (Some(want), Some(given)) => {
                    let pick = |n: &String| given.iter().position(|g| g == n).map(|i| vals[i].clone()).ok_or_else(|| gds("eds_input_prm_mismatch"));
                    want.iter().take(p.params.len()).map(pick).collect::<Res<Vec<_>>>()?
                }
                _ => vals.clone(),
            };
            if vals.len() != p.params.len() {
                return Err(gds("eds_input_prm_mismatch"));
            }
            let v = self.bind(&p, vals)?;
            self.begin_stmt(&Arc::new(p), c, v)
        };
        match run() {
            Ok(mut cur) => {
                if cur.p.cols.is_empty() {
                    if auto {
                        self.commit(&c.tx)?;
                    }
                } else {
                    cur.auto = auto;
                }
                Ok(Some(cur))
            }
            Err(e) => {
                if auto {
                    self.rollback(&c.tx);
                }
                Err(e)
            }
        }
    }

    /// Instrução sem linhas, vinda de PSQL.
    pub fn run_simple(&self, s: &Stmt, c: &Ctx) -> Res<()> {
        self.simple(s, c, "", &mut Frame::new(c.clone(), 0, Rc::new([])))
    }
    fn simple(&self, s: &Stmt, c: &Ctx, sql: &str, f: &mut Frame) -> Res<()> {
        let sp = || c.tx.savepoints.lock().unwrap_or_else(|e| e.into_inner());
        let find = |n: &str| sp().iter().rposition(|x| x.name == n).ok_or_else(|| gds("invalid_savepoint").s(n));
        match s {
            Stmt::Ddl(d) => self.ddl(d, c, sql),
            Stmt::Savepoint(n) => {
                let m = c.tx.mark(n);
                let mut v = sp();
                v.retain(|x| x.name != *n);
                v.push(m);
                Ok(())
            }
            Stmt::ReleaseSavepoint(n, only) => {
                let i = find(n)?;
                let mut v = sp();
                if *only {
                    v.remove(i);
                } else {
                    v.truncate(i);
                }
                Ok(())
            }
            Stmt::RollbackTo(n) => {
                let i = find(n)?;
                let mut v = sp();
                c.tx.rollback_to(&v[i]);
                v.truncate(i + 1);
                drop(v);
                self.enter(&c.tx);
                Ok(())
            }
            Stmt::SetGenerator(n, e) => {
                let cat = self.catalog();
                let g = cat.generators.get(n).ok_or_else(|| gds("no_meta_update").gds("gennotdef").s(n))?;
                self.check_access(&cat, None, 'G', ObjKind::Generator, n, &g.owner, None)?;
                let mut k = Compiler::new(self, cat.clone(), sql);
                let e = k.to(e, &Desc::new(Ty::Int64))?;
                if let Value::Int(v, _) = self.eval(&e, f)? {
                    self.db.gen_set(g.id, v as i64);
                }
                Ok(())
            }
            Stmt::SetSession(x) => self.session(x),
            _ => Err(gds("exec_sql_invalid_req").s(sql)),
        }
    }

    fn session(&self, x: &Session) -> Res<()> {
        match x {
            Session::Role(None) => self.set_role("NONE"),
            Session::Role(Some(r)) => {
                if r != "NONE" && !self.may_use(r) {
                    return Err(gds("set_invalid_role").s(r));
                }
                self.set_role(r)
            }
            Session::TrustedRole => self.set_role(self.trusted_role.as_deref().ok_or_else(|| gds("miss_trusted_role"))?),
            Session::TimeZone(z) => {
                self.tz.set(match z {
                    Some(z) => dt::parse_zone(z).ok_or_else(|| gds("invalid_timezone_region").s(z))?,
                    None => self.orig_tz,
                });
                Ok(())
            }
            Session::Bind(a, b) => {
                self.binds.borrow_mut().insert(a.clone(), b.clone());
                Ok(())
            }
            Session::StatementTimeout(n) => {
                self.stmt_timeout.set((*n).clamp(0, u32::MAX as i64) as u32);
                Ok(())
            }
            Session::IdleTimeout(n) => {
                self.idle_timeout.set((*n).clamp(0, u32::MAX as i64) as u32);
                Ok(())
            }
            Session::Reset => {
                self.ctx_session.borrow_mut().clear();
                self.binds.borrow_mut().clear();
                self.gtt.borrow_mut().retain(|k, _| k.0 != 0);
                self.tz.set(self.orig_tz);
                self.stmt_timeout.set(0);
                self.idle_timeout.set(0);
                let r = self.login_role.clone();
                self.set_role(if !r.is_empty() && self.may_use(&r) { &r } else { self.trusted_role.as_deref().unwrap_or("NONE") })
            }
            Session::DecfloatRound(_) | Session::DecfloatTraps | Session::Optimize | Session::Debug => Ok(()),
        }
    }
    fn set_role(&self, r: &str) -> Res<()> {
        *self.role.borrow_mut() = r.into();
        let sys = self.user == "SYSDBA" || self.catalog().owner == self.user;
        self.admin.set(sys || r == "RDB$ADMIN");
        self.db.with_att(self.id, |a| a.role = r.into());
        Ok(())
    }
    fn may_use(&self, r: &str) -> bool {
        let cat = self.catalog();
        cat.roles.contains_key(r) && ({
            // Nem o dono do papel nem SYSDBA o usam sem GRANT.
            r == "RDB$ADMIN" && (self.user == "SYSDBA" || self.user == self.server_user && self.sec.get(&self.user).is_some_and(|u| u.admin))
                || cat.grants.iter().any(|g| g.privilege == 'M' && g.object == r && (g.grantee == self.user || g.grantee == "PUBLIC"))
        })
    }
    /// Papel inicial e registro da conexão.
    pub fn login(&self) -> Res<()> {
        if self.catalog().roles.contains_key(&self.user) {
            return Err(gds("login_same_as_role_name").s(&self.user));
        }
        let r = ident_case(&self.login_role);
        self.set_role(if !r.is_empty() && self.may_use(&r) { &r } else { self.trusted_role.as_deref().unwrap_or("NONE") })
    }

    /// Gatilhos ON CONNECT / ON DISCONNECT.
    pub fn connection_triggers(&self, connect: bool) -> Res<()> {
        let v = self.catalog().event_triggers(|e| *e == if connect { TrigEvents::Connect } else { TrigEvents::Disconnect });
        if v.is_empty() || self.no_triggers.get() {
            return Ok(());
        }
        let tx = Arc::new(self.db.begin(self.id, dml::INTERNAL));
        self.enter(&tx);
        self.now.set(dt::now_utc());
        let c = Ctx::new(&tx);
        match v.iter().try_for_each(|t| psql::fire_trigger(self, &c, t, ' ', None, &mut None)) {
            Ok(()) => self.commit(&tx),
            Err(e) => {
                self.rollback(&tx);
                Err(e)
            }
        }
    }

    // ------------------------------------------------------------ transações

    pub fn begin(&self, o: &TxOpts) -> Res<Arc<Tx>> {
        let timeout = match (o.wait, o.lock_timeout) {
            (Some(false), _) => Some(0),
            (_, t) => t,
        };
        let (rc, opts) = match o.isolation {
            Isolation::Snapshot => (false, 0),
            Isolation::TableStability => (false, 1),
            Isolation::ReadCommitted { .. } => (true, 0),
        };
        let mode = TxMode { read_only: o.read_only, timeout, read_committed: rc, opts };
        let tx = Arc::new(self.db.begin(self.id, mode));
        self.describe_tx(&tx);
        self.enter(&tx);
        self.tx_triggers(&tx, &TrigEvents::TxStart)?;
        Ok(tx)
    }
    fn describe_tx(&self, tx: &Tx) {
        let mut m = BTreeMap::new();
        let iso = if tx.mode.read_committed { "RC" } else if tx.mode.opts == 1 { "TS" } else { "SN" };
        m.insert("\u{1}iso".to_string(), iso.to_string());
        m.insert("\u{1}wait".into(), tx.mode.timeout.map_or(-1, |t| t as i64).to_string());
        m.insert("\u{1}ro".into(), (tx.mode.read_only as u8).to_string());
        self.ctx_tx.borrow_mut().insert(tx.id, m);
    }
    fn tx_triggers(&self, tx: &Arc<Tx>, ev: &TrigEvents) -> Res<()> {
        if self.no_triggers.get() {
            return Ok(());
        }
        let v = tx.catalog().event_triggers(|e| e == ev);
        if v.is_empty() {
            return Ok(());
        }
        self.enter(tx);
        let c = Ctx::new(tx);
        v.iter().try_for_each(|t| psql::fire_trigger(self, &c, t, ' ', None, &mut None))
    }
    pub fn commit(&self, tx: &Arc<Tx>) -> Res<()> {
        self.tx_triggers(tx, &TrigEvents::TxCommit)?;
        self.end_external(tx.id, true)?;
        tx.commit()?;
        self.after_commit(tx, true);
        Ok(())
    }
    pub fn rollback(&self, tx: &Arc<Tx>) {
        let _ = self.tx_triggers(tx, &TrigEvents::TxRollback);
        let _ = self.end_external(tx.id, false);
        tx.rollback();
        self.after_commit(tx, false);
    }
    /// COMMIT/ROLLBACK RETAIN: nova transação com o mesmo contexto.
    pub fn retain(&self, tx: &Arc<Tx>, commit: bool) -> Res<Arc<Tx>> {
        self.end_external(tx.id, commit)?;
        let vars = self.ctx_tx.borrow().get(&tx.id).cloned();
        let temps: Vec<_> = self.gtt.borrow().iter().filter(|(k, _)| k.0 == tx.id).map(|(k, t)| (k.1, t.clone())).collect();
        if commit {
            tx.commit()?;
        } else {
            tx.rollback();
        }
        self.after_commit(tx, commit);
        let n = Arc::new(self.db.begin(self.id, tx.mode));
        if let Some(v) = vars {
            self.ctx_tx.borrow_mut().insert(n.id, v);
        }
        for (id, t) in temps {
            self.gtt.borrow_mut().insert((n.id, id), t);
        }
        self.enter(&n);
        Ok(n)
    }
    /// Limpeza do estado ligado à transação e entrega dos eventos.
    pub fn after_commit(&self, tx: &Arc<Tx>, ok: bool) {
        self.ctx_tx.borrow_mut().remove(&tx.id);
        self.gtt.borrow_mut().retain(|k, _| k.0 != tx.id);
        let mut mine = vec![];
        self.events.borrow_mut().retain(|(t, n)| {
            if *t == tx.id {
                mine.push(n.clone());
            }
            *t != tx.id
        });
        if ok && !mine.is_empty() {
            crate::events::post(&self.db.path, &mine);
        }
    }

    /// Registro corrente de um cursor nomeado pelo cliente.
    pub fn cursor_rec(&self, n: &str) -> Res<Option<Rec>> {
        self.named.borrow().get(n).cloned().ok_or_else(|| dsql(-504).gds("dsql_cursor_err").gds("dsql_cursor_not_found").s(n))
    }
}

/// Nome vindo do cliente: entre aspas é literal, senão vai para maiúsculas.
pub fn ident_case(s: &str) -> String {
    let s = s.trim();
    match s.strip_prefix('"').and_then(|x| x.strip_suffix('"')) {
        Some(x) => x.replace("\"\"", "\""),
        // Aspas simples apenas delimitam; só as duplas preservam maiúsculas e minúsculas.
        None => s.strip_prefix('\'').and_then(|x| x.strip_suffix('\'')).map_or(s.to_uppercase(), |x| x.replace("''", "'").to_uppercase()),
    }
}
