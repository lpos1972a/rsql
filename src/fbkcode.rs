//! Compila para o Firebird tudo o que o catálogo guarda em texto, e separa o que pode ir numa
//! cópia `.fbk` do que precisa ir em SQL no script que a acompanha.

use crate::ast::ObjKind;
use crate::blrgen::{Gen, Routine5, View};
use crate::catalog::*;
use crate::error::*;
use crate::exec::Att;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

type Bytes = Vec<u8>;
type Pair = (String, String);

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Key {
    DomainDefault(String),
    DomainCheck(String),
    Default(Pair),
    Computed(Pair),
    View(String),
    Index(String),
    Check(Pair),
    Trigger(String),
    Routine(bool, String),
    Package(String),
}
impl std::fmt::Display for Key {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            Key::DomainDefault(n) => write!(f, "default of domain {n}"),
            Key::DomainCheck(n) => write!(f, "check of domain {n}"),
            Key::Default((t, c)) => write!(f, "default of column {t}.{c}"),
            Key::Computed((t, c)) => write!(f, "computed column {t}.{c}"),
            Key::View(n) => write!(f, "view {n}"),
            Key::Index(n) => write!(f, "index {n}"),
            Key::Check((t, c)) => write!(f, "constraint {c} of table {t}"),
            Key::Trigger(n) => write!(f, "trigger {n}"),
            Key::Routine(true, n) => write!(f, "function {n}"),
            Key::Routine(false, n) => write!(f, "procedure {n}"),
            Key::Package(n) => write!(f, "package {n}"),
        }
    }
}

/// Código de cada objeto que pode ir na cópia. As rotinas de pacotes têm nome `pacote.rotina`.
#[derive(Default)]
pub struct Code {
    pub domain_default: HashMap<String, Bytes>,
    pub domain_check: HashMap<String, Bytes>,
    pub default: HashMap<Pair, Bytes>,
    pub computed: HashMap<Pair, Bytes>,
    pub views: HashMap<String, View>,
    /// Expressão e condição.
    pub indexes: HashMap<String, (Option<Bytes>, Option<Bytes>)>,
    pub checks: HashMap<Pair, Bytes>,
    pub triggers: HashMap<String, Routine5>,
    pub routines: HashMap<(bool, String), Routine5>,
    /// Valores padrão dos parâmetros: função, rotina e parâmetro.
    pub params: HashMap<(bool, String, String), Bytes>,
    pub packages: HashSet<String>,
    /// O que ficou de fora e por quê.
    pub left: Vec<(String, String)>,
}

/// Os nomes que um texto cita.
fn cites(texts: &[&str]) -> HashSet<String> {
    let toks = texts.iter().filter_map(|t| crate::lexer::lex(t).ok()).flatten();
    toks.filter_map(|t| if let crate::lexer::Tok::Id(n, _) = t.tok { Some(n) } else { None }).collect()
}

struct Work {
    code: Code,
    /// Objetos compilados, o que citam e os nomes que oferecem aos outros.
    done: Vec<(Key, HashSet<String>, Vec<String>)>,
    bad: HashSet<String>,
    /// Nada compilado vai na cópia.
    script: bool,
}
impl Work {
    fn add(&mut self, key: Key, texts: &[&str], names: &[&str], r: Res<()>) {
        let names: Vec<String> = names.iter().map(|n| n.to_string()).collect();
        match r {
            Ok(()) if self.script && !matches!(&key, Key::Index(n) if self.code.indexes.get(n) == Some(&(None, None))) => {
                self.bad.extend(names);
                self.code.drop(&key);
            }
            Ok(()) => self.done.push((key, cites(texts), names)),
            Err(e) => {
                self.bad.extend(names);
                self.code.left.push((key.to_string(), e.message()));
                self.code.drop(&key);
            }
        }
    }
    /// Tira o que depende de algo que ficou de fora, até não sobrar nada assim.
    fn close(&mut self) {
        loop {
            let Some(i) = self.done.iter().position(|d| !d.1.is_disjoint(&self.bad)) else { break };
            let (key, cites, names) = self.done.swap_remove(i);
            let on = cites.intersection(&self.bad).next().cloned().unwrap_or_default();
            self.bad.extend(names);
            self.code.left.push((key.to_string(), format!("depends on {on}")));
            self.code.drop(&key);
        }
        if self.script {
            // Foi um pedido; não há o que explicar.
            self.code.left.clear();
        }
    }
}
impl Code {
    fn drop(&mut self, k: &Key) {
        match k {
            Key::DomainDefault(n) => drop(self.domain_default.remove(n)),
            Key::DomainCheck(n) => drop(self.domain_check.remove(n)),
            Key::Default(p) => drop(self.default.remove(p)),
            Key::Computed(p) => drop(self.computed.remove(p)),
            Key::View(n) => drop(self.views.remove(n)),
            Key::Index(n) => drop(self.indexes.remove(n)),
            Key::Check(p) => drop(self.checks.remove(p)),
            Key::Trigger(n) => drop(self.triggers.remove(n)),
            Key::Routine(f, n) => {
                self.routines.remove(&(*f, n.clone()));
                self.params.retain(|k, _| k.0 != *f || k.1 != *n);
            }
            Key::Package(p) => {
                let mine = |n: &str| n.split_once('.').is_some_and(|x| x.0 == p);
                self.routines.retain(|k, _| !mine(&k.1));
                self.params.retain(|k, _| !mine(&k.1));
                self.packages.remove(p);
            }
        }
    }
    /// O objeto está na cópia, ou nada tem de compilado.
    pub fn has(&self, cat: &Catalog, kind: ObjKind, n: &str) -> bool {
        match kind {
            ObjKind::Table | ObjKind::View => !cat.relations.get(n).is_some_and(|r| r.is_view()) || self.views.contains_key(n),
            ObjKind::Procedure => self.routines.contains_key(&(false, n.into())),
            ObjKind::Function => self.routines.contains_key(&(true, n.into())),
            ObjKind::Package => self.packages.contains(n),
            ObjKind::Trigger => self.triggers.contains_key(n),
            _ => true,
        }
    }
    fn routine(&mut self, a: &Att, cat: &Arc<Catalog>, colls: &HashMap<u16, i64>, key: &str, r: &Routine) -> Res<()> {
        // O que não compila nem aqui faria a restauração inteira falhar.
        a.compile_stored(if r.func { ObjKind::Function } else { ObjKind::Procedure }, key)?;
        let code = Gen::new(a, cat, &r.text, colls)?.routine(r)?;
        for p in &r.ins {
            if let Some(d) = &p.default {
                self.params.insert((r.func, key.into(), p.name.clone()), Gen::new(a, cat, d, colls)?.default(d)?);
            }
        }
        self.routines.insert((r.func, key.into()), code);
        Ok(())
    }
}

/// A consulta de uma visão ainda vale para o catálogo de agora.
fn readable(a: &Att, cat: &Arc<Catalog>, text: &str) -> Res<()> {
    let q = crate::parser::parse_query(text)?;
    crate::compile::Compiler::new(a, cat.clone(), text).stored().query(&q).map(drop)
}

/// `colls` são os números das collations do banco no Firebird.
pub fn compile(a: &Att, cat: &Arc<Catalog>, colls: &HashMap<u16, i64>, script: bool) -> Code {
    let mut w = Work { code: Code::default(), done: vec![], bad: HashSet::new(), script };
    let gen = |t| Gen::new(a, cat, t, colls);
    for d in cat.domains.values() {
        if let Some(t) = &d.default {
            let r = gen(t).and_then(|g| g.default(t)).map(|b| drop(w.code.domain_default.insert(d.name.clone(), b)));
            w.add(Key::DomainDefault(d.name.clone()), &[t], &[], r);
        }
        if let Some(t) = &d.check {
            let r = gen(t).and_then(|g| g.domain_check(t, &d.desc)).map(|b| drop(w.code.domain_check.insert(d.name.clone(), b)));
            w.add(Key::DomainCheck(d.name.clone()), &[t], &[], r);
        }
    }
    for r in cat.relations.values() {
        if let Some(v) = &r.view {
            let c = readable(a, cat, &v.text).and_then(|()| gen(&v.text)).and_then(|g| g.view(v, r)).map(|b| drop(w.code.views.insert(r.name.clone(), b)));
            w.add(Key::View(r.name.clone()), &[&v.text], &[&r.name], c);
            continue;
        }
        for f in &r.fields {
            let key = (r.name.clone(), f.name.clone());
            if let Some(t) = &f.computed {
                let c = gen(t).and_then(|g| g.on_row(t, r)).map(|b| drop(w.code.computed.insert(key.clone(), b)));
                w.add(Key::Computed(key), &[t], &[&r.name, &f.name], c);
            } else if let (Some(t), None, false) = (&f.default, &f.identity, f.desc.is_array()) {
                let c = gen(t).and_then(|g| g.default(t)).map(|b| drop(w.code.default.insert(key.clone(), b)));
                w.add(Key::Default(key), &[t], &[], c);
            }
        }
        for k in &r.constraints {
            if let ConType::Check { text, .. } = &k.kind {
                let key = (r.name.clone(), k.name.clone());
                let c = gen(text).and_then(|g| g.check(text, r)).map(|b| drop(w.code.checks.insert(key.clone(), b)));
                w.add(Key::Check(key), &[text], &[], c);
            }
        }
    }
    for i in cat.indexes.values() {
        let Some(r) = cat.relations.get(&i.table) else { continue };
        let mut c = || {
            let e = i.expr.as_ref().map(|t| gen(t)?.on_row(t, r)).transpose()?;
            let k = i.cond.as_ref().map(|t| gen(t)?.index_cond(t, r)).transpose()?;
            w.code.indexes.insert(i.name.clone(), (e, k));
            Ok(())
        };
        let c = c();
        let mut texts: Vec<&str> = i.cols.iter().map(|c| c.as_str()).collect();
        let quoted: Vec<String> = texts.iter().map(|c| format!("\"{c}\"")).collect();
        texts = quoted.iter().map(|c| c.as_str()).chain(i.expr.as_deref()).chain(i.cond.as_deref()).collect();
        w.add(Key::Index(i.name.clone()), &texts, &[], c);
    }
    for (key, r) in cat.functions.iter().chain(&cat.procedures).filter(|r| r.1.package.is_none()) {
        let c = w.code.routine(a, cat, colls, key, r);
        w.add(Key::Routine(r.func, key.clone()), &[&r.text], &[&r.name], c);
    }
    for p in cat.packages.values() {
        let mut c = || {
            for (key, r) in cat.functions.iter().chain(&cat.procedures).filter(|r| r.1.package.as_ref() == Some(&p.name)) {
                w.code.routine(a, cat, colls, key, r)?;
            }
            w.code.packages.insert(p.name.clone());
            Ok(())
        };
        let c = c();
        w.add(Key::Package(p.name.clone()), &[&p.header, p.body.as_deref().unwrap_or("")], &[&p.name], c);
    }
    for t in cat.triggers.values() {
        let rel = t.table.as_ref().and_then(|n| cat.relations.get(n));
        let c = a.compile_stored(ObjKind::Trigger, &t.name).and_then(|_| gen(&t.text)).and_then(|g| g.trigger(t, rel.map(|r| &**r))).map(|b| drop(w.code.triggers.insert(t.name.clone(), b)));
        let on = rel.filter(|r| r.is_view()).map_or(String::new(), |r| format!("\"{}\"", r.name));
        w.add(Key::Trigger(t.name.clone()), &[&t.text, &on], &[], c);
    }
    w.close();
    w.code
}
