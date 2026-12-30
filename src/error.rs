//! Erros no formato do Firebird: uma sequência de códigos GDS com argumentos.
//!
//! O cliente recebe o vetor de status tal como o Firebird o enviaria, de modo que
//! `SQLCODE`, `SQLSTATE` e as mensagens são os mesmos que as aplicações já tratam.

use std::collections::HashMap;
use std::fmt;
use std::sync::OnceLock;

#[derive(Clone, Debug, PartialEq)]
pub enum Arg {
    Gds(u32),
    Str(String),
    Num(i32),
}

#[derive(Clone, PartialEq)]
pub struct Error(pub Box<Inner>);

#[derive(Clone, PartialEq, Default)]
pub struct Inner {
    pub args: Vec<Arg>,
    /// Nome da exceção PSQL, quando o erro veio de `EXCEPTION nome`.
    pub exception: Option<String>,
    /// Transação que detém o registro disputado (sinal interno para esperar).
    pub wait_for: Option<u64>,
}

pub type Res<T> = Result<T, Error>;

pub struct Msg {
    pub code: u32,
    pub name: &'static str,
    pub sqlcode: i32,
    pub sqlstate: &'static str,
    pub text: &'static str,
}

struct Tables {
    by_code: HashMap<u32, Msg>,
    by_name: HashMap<&'static str, u32>,
}

fn tables() -> &'static Tables {
    static T: OnceLock<Tables> = OnceLock::new();
    T.get_or_init(|| {
        let mut by_code = HashMap::new();
        let mut by_name = HashMap::new();
        for l in include_str!("../data/messages.tsv").lines() {
            let mut p = l.splitn(5, '\t');
            let (Some(c), Some(n), Some(sc), Some(ss), Some(t)) =
                (p.next(), p.next(), p.next(), p.next(), p.next())
            else {
                continue;
            };
            let code = c.parse().unwrap_or(0);
            if !n.is_empty() {
                by_name.insert(n, code);
            }
            by_code.insert(code, Msg { code, name: n, sqlcode: sc.parse().unwrap_or(-901), sqlstate: ss, text: t });
        }
        Tables { by_code, by_name }
    })
}

/// Código numérico a partir do nome simbólico (`arith_except`, `unique_key_violation`...).
pub fn code_of(name: &str) -> Option<u32> {
    tables().by_name.get(name).copied()
}

pub fn msg_of(code: u32) -> Option<&'static Msg> {
    tables().by_code.get(&code)
}

/// Cria um erro com o código GDS de nome `name`.
pub fn gds(name: &str) -> Error {
    Error(Box::default()).gds(name)
}

/// Erro de SQL preparado: `Dynamic SQL Error` + `SQL error code = n`.
pub fn dsql(sqlcode: i32) -> Error {
    gds("dsql_error").gds("sqlerr").n(sqlcode)
}

/// Recurso do Firebird que o RSQL ainda não implementa.
pub fn unsupported<T>(what: &str) -> Res<T> {
    Err(gds("wish_list").gds("random").s(what))
}

impl Error {
    pub fn gds(mut self, name: &str) -> Self {
        let c = code_of(name).unwrap_or_else(|| {
            debug_assert!(false, "código GDS desconhecido: {name}");
            335544382
        });
        self.0.args.push(Arg::Gds(c));
        self
    }
    pub fn s(mut self, s: impl Into<String>) -> Self {
        self.0.args.push(Arg::Str(s.into()));
        self
    }
    pub fn n(mut self, n: i32) -> Self {
        self.0.args.push(Arg::Num(n));
        self
    }
    /// Acrescenta uma linha à pilha de chamadas.
    pub fn trace(mut self, s: String) -> Self {
        let st = code_of("stack_trace").unwrap_or(0);
        if let [.., Arg::Gds(c), Arg::Str(t)] = self.0.args.as_mut_slice() {
            if *c == st {
                t.push('\n');
                t.push_str(&s);
                return self;
            }
        }
        self.gds("stack_trace").s(s)
    }
    /// Anexa todos os itens de outro erro.
    pub fn chain(mut self, o: &Error) -> Self {
        self.0.args.extend(o.0.args.iter().cloned());
        self
    }
    pub fn first(&self) -> u32 {
        match self.0.args.first() {
            Some(Arg::Gds(c)) => *c,
            _ => 0,
        }
    }
    pub fn is(&self, name: &str) -> bool {
        code_of(name).is_some_and(|c| self.has(c))
    }
    pub fn has(&self, code: u32) -> bool {
        self.0.args.iter().any(|a| *a == Arg::Gds(code))
    }
    /// GDSCODE visto pelo PSQL.
    pub fn gdscode(&self) -> u32 {
        self.first()
    }
    pub fn sqlcode(&self) -> i32 {
        let sqlerr = code_of("sqlerr").unwrap_or(0);
        for w in self.0.args.windows(2) {
            if let (Arg::Gds(c), Arg::Num(n)) = (&w[0], &w[1]) {
                if *c == sqlerr {
                    return *n;
                }
            }
        }
        msg_of(self.first()).map_or(-901, |m| m.sqlcode)
    }
    pub fn sqlstate(&self) -> &'static str {
        let mut generic = "";
        for a in &self.0.args {
            if let Arg::Gds(c) = a {
                if let Some(m) = msg_of(*c) {
                    if !matches!(m.sqlstate, "42000" | "HY000" | "00000" | "22000") {
                        return m.sqlstate;
                    }
                    if generic.is_empty() {
                        generic = m.sqlstate;
                    }
                }
            }
        }
        if generic.is_empty() { "HY000" } else { generic }
    }
    /// Texto legível, uma linha por código GDS.
    pub fn message(&self) -> String {
        self.lines().into_iter().map(|l| l.1).collect::<Vec<_>>().join("\n")
    }
    /// Cada código GDS com o seu texto.
    pub fn lines(&self) -> Vec<(u32, String)> {
        let mut out = vec![];
        let a = &self.0.args;
        let mut i = 0;
        while i < a.len() {
            let Arg::Gds(c) = a[i] else {
                i += 1;
                continue;
            };
            let mut ps = vec![];
            i += 1;
            while i < a.len() {
                match &a[i] {
                    Arg::Str(s) => ps.push(s.clone()),
                    Arg::Num(n) => ps.push(n.to_string()),
                    Arg::Gds(_) => break,
                }
                i += 1;
            }
            let mut t = msg_of(c).map_or_else(|| format!("unknown ISC error {c}"), |m| m.text.to_string());
            for (k, p) in ps.iter().enumerate() {
                t = t.replace(&format!("@{}", k + 1), p);
            }
            out.push((c, t));
        }
        out
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message())
    }
}
impl fmt::Debug for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{} {}] {}", self.sqlstate(), self.sqlcode(), self.message())
    }
}
impl std::error::Error for Error {}

impl From<std::io::Error> for Error {
    fn from(e: std::io::Error) -> Self {
        gds("io_error").s("file access").s("database").gds("random").s(e.to_string())
    }
}
