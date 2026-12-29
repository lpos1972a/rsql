//! Entrega de eventos de POST_EVENT entre conexões do mesmo banco.

use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, MutexGuard, OnceLock};

type Notify = Box<dyn FnOnce(&[(String, u32)]) + Send>;

struct Wait {
    att: u64,
    id: u32,
    events: Vec<(String, u32)>,
    notify: Notify,
}
#[derive(Default)]
struct Hub {
    counts: HashMap<String, u32>,
    waits: Vec<Wait>,
}
impl Hub {
    /// Retira as esperas já satisfeitas, com as contagens correntes.
    fn ready(&mut self) -> Vec<(Notify, Vec<(String, u32)>)> {
        let mut out = vec![];
        let mut i = 0;
        while i < self.waits.len() {
            let cur = |n: &str| self.counts.get(n).copied().unwrap_or(0);
            if self.waits[i].events.iter().any(|(n, c)| cur(n) > *c) {
                let v = self.waits[i].events.iter().map(|(n, _)| (n.clone(), cur(n))).collect();
                out.push((self.waits.swap_remove(i).notify, v));
            } else {
                i += 1;
            }
        }
        out
    }
}

fn hubs() -> MutexGuard<'static, HashMap<PathBuf, Hub>> {
    static H: OnceLock<Mutex<HashMap<PathBuf, Hub>>> = OnceLock::new();
    H.get_or_init(Mutex::default).lock().unwrap_or_else(|e| e.into_inner())
}
fn fire(v: Vec<(Notify, Vec<(String, u32)>)>) {
    for (f, c) in v {
        f(&c);
    }
}

pub fn post(db: &Path, names: &[String]) {
    let r = {
        let mut h = hubs();
        let h = h.entry(db.into()).or_default();
        for n in names {
            *h.counts.entry(n.clone()).or_default() += 1;
        }
        h.ready()
    };
    fire(r);
}
/// Avisa uma única vez, quando alguma contagem passar da informada.
pub fn wait(db: &Path, att: u64, id: u32, events: Vec<(String, u32)>, notify: Notify) {
    let r = {
        let mut h = hubs();
        let h = h.entry(db.into()).or_default();
        h.waits.push(Wait { att, id, events, notify });
        h.ready()
    };
    fire(r);
}
/// Cancela uma espera, ou todas as da conexão.
pub fn cancel(db: &Path, att: u64, id: Option<u32>) {
    if let Some(h) = hubs().get_mut(db) {
        h.waits.retain(|w| w.att != att || id.is_some_and(|i| i != w.id));
    }
}
