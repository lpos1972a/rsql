//! Usuários do servidor, guardados em um arquivo JSON com verificadores SRP (nunca a senha).

use crate::ast::{Mode, UserDef};
use crate::error::*;
use crate::srp;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, MutexGuard};

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct User {
    pub name: String,
    pub first: Option<String>,
    pub middle: Option<String>,
    pub last: Option<String>,
    pub active: bool,
    pub admin: bool,
    pub comment: Option<String>,
    pub tags: BTreeMap<String, String>,
    pub salt: String,
    pub verifier: String,
}

#[derive(Default)]
pub struct Security {
    path: Option<PathBuf>,
    users: Mutex<BTreeMap<String, User>>,
    /// Falhas de login recentes por usuário, para frear força bruta.
    failures: Mutex<BTreeMap<String, u32>>,
}

fn hash(u: &mut User, password: &str) {
    u.salt = crate::lexer::hex(&srp::random(32));
    u.verifier = srp::verifier(&u.name, password, &u.salt);
}

impl Security {
    pub fn open(path: &Path) -> std::io::Result<Security> {
        let users = match std::fs::read(path) {
            Ok(b) => serde_json::from_slice(&b)?,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => BTreeMap::new(),
            Err(e) => return Err(e),
        };
        Ok(Security { path: Some(path.into()), users: Mutex::new(users), failures: Mutex::default() })
    }
    fn lock(&self) -> MutexGuard<'_, BTreeMap<String, User>> {
        self.users.lock().unwrap_or_else(|e| e.into_inner())
    }
    fn save(&self, m: &BTreeMap<String, User>) -> Res<()> {
        let Some(p) = &self.path else { return Ok(()) };
        let b = serde_json::to_vec_pretty(m).map_err(|e| gds("random").s(e.to_string()))?;
        let tmp = p.with_extension("tmp");
        {
            use std::io::Write;
            let mut o = std::fs::OpenOptions::new();
            o.write(true).create(true).truncate(true);
            #[cfg(unix)]
            std::os::unix::fs::OpenOptionsExt::mode(&mut o, 0o600);
            let mut f = o.open(&tmp)?;
            f.write_all(&b)?;
            f.sync_all()?;
        }
        std::fs::rename(&tmp, p)?;
        Ok(())
    }
    fn change(&self, f: impl FnOnce(&mut BTreeMap<String, User>) -> Res<()>) -> Res<()> {
        let mut m = self.lock();
        let mut n = m.clone();
        f(&mut n)?;
        self.save(&n)?;
        *m = n;
        Ok(())
    }
    pub fn list(&self) -> Vec<User> {
        self.lock().values().cloned().collect()
    }
    pub fn get(&self, n: &str) -> Option<User> {
        self.lock().get(n).cloned()
    }
    pub fn is_empty(&self) -> bool {
        self.lock().is_empty()
    }
    pub fn set_password(&self, name: &str, password: &str) -> Res<()> {
        self.change(|m| {
            let u = m.entry(name.into()).or_insert_with(|| User { name: name.into(), active: true, admin: name == "SYSDBA", ..Default::default() });
            hash(u, password);
            Ok(())
        })
    }
    pub fn apply(&self, mode: Mode, d: &UserDef) -> Res<()> {
        self.change(|m| {
            let exists = m.contains_key(&d.name);
            match mode {
                Mode::Create if exists => return Err(gds("no_dup").s("PLG$SRP_USER_NAME")),
                Mode::Alter if !exists => return Err(gds("random").s(format!("record not found for user: {}", d.name))),
                Mode::Recreate => {
                    m.remove(&d.name);
                }
                _ => {}
            }
            if !m.contains_key(&d.name) && d.password.is_none() {
                return Err(gds("dyn_create_user_no_password"));
            }
            if d.password.as_deref() == Some("") {
                return Err(gds("dyn_no_empty_pw"));
            }
            let u = m.entry(d.name.clone()).or_insert_with(|| User { name: d.name.clone(), active: true, ..Default::default() });
            if let Some(p) = &d.password {
                hash(u, p);
            }
            let set = |t: &mut Option<String>, v: &Option<Option<String>>| {
                if let Some(v) = v {
                    *t = v.clone().filter(|s| !s.is_empty());
                }
            };
            set(&mut u.first, &d.first);
            set(&mut u.middle, &d.middle);
            set(&mut u.last, &d.last);
            u.active = d.active.unwrap_or(u.active);
            u.admin = d.admin.unwrap_or(u.admin);
            for (k, v) in &d.tags {
                match v {
                    Some(v) => u.tags.insert(k.clone(), v.clone()),
                    None => u.tags.remove(k),
                };
            }
            Ok(())
        })
    }
    pub fn remove(&self, n: &str) -> Res<()> {
        if n == "SYSDBA" {
            return Err(gds("dyn_cant_modify_sysobj").s("user").s(n));
        }
        self.change(|m| m.remove(n).map(|_| ()).ok_or_else(|| gds("random").s(format!("record not found for user: {n}"))))
    }
    pub fn comment(&self, n: &str, t: Option<String>) -> Res<()> {
        self.change(|m| {
            m.get_mut(n).ok_or_else(|| gds("random").s(format!("record not found for user: {n}")))?.comment = t;
            Ok(())
        })
    }

    /// Confere uma senha, com a mesma espera de um login recusado.
    pub fn check(&self, user: &str, password: &str) -> bool {
        let ok = self.get(user).is_some_and(|u| u.active && srp::verifier(user, password, &u.salt) == u.verifier);
        std::thread::sleep(self.attempt(user, ok));
        ok
    }
    /// Registra o resultado de um login e devolve quanto esperar antes de responder.
    pub fn attempt(&self, n: &str, ok: bool) -> std::time::Duration {
        let mut f = self.failures.lock().unwrap_or_else(|e| e.into_inner());
        if ok {
            f.remove(n);
            return std::time::Duration::ZERO;
        }
        if f.len() > 1000 {
            f.clear();
        }
        let c = f.entry(n.into()).or_default();
        *c += 1;
        std::time::Duration::from_millis(if *c > 4 { 2000 } else { 50 })
    }
}
