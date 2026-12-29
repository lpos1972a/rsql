//! Requisições BLR de leitura, como as que o isql usa nos comandos SHOW.
//!
//! Só o formato gerado pelo GPRE para um laço FOR é aceito: receber parâmetros, percorrer um
//! RSE enviando uma mensagem por registro e enviar uma última mensagem de fim. O RSE é
//! traduzido para SQL, e daí em diante segue o caminho comum.

use crate::value::Value;
use crate::wire::Fmt;
use std::collections::HashMap;

/// De onde vem cada campo da mensagem de saída.
#[derive(Clone, Debug)]
pub enum From {
    Col(usize),
    /// Indicador de nulo da coluna.
    Null(usize),
    Const(Value),
}

#[derive(Debug, Default)]
pub struct Request {
    pub msgs: HashMap<u8, Vec<Fmt>>,
    pub sql: String,
    /// Campo da mensagem de entrada usado por cada `?`.
    pub binds: Vec<(usize, Option<usize>)>,
    pub input: Option<u8>,
    pub output: u8,
    pub row: Vec<(usize, From)>,
    pub tail: Vec<(usize, From)>,
}

#[derive(Default)]
struct P<'a> {
    b: &'a [u8],
    r: Request,
    cols: Vec<String>,
    binds: Vec<(usize, Option<usize>)>,
    /// Dentro de um condicional o tipo do parâmetro precisa ser explícito.
    typed: bool,
}

pub fn compile(b: &[u8]) -> Option<Request> {
    let mut p = P { b, ..Default::default() };
    if !matches!(p.u8()?, 4 | 5) {
        return None;
    }
    p.need(2)?;
    while p.peek() == Some(4) {
        p.u8()?;
        let n = p.u8()?;
        let k = p.u16()?;
        let mut v = vec![];
        for _ in 0..k {
            v.push(p.fmt()?);
        }
        p.r.msgs.insert(n, v);
    }
    if p.peek() == Some(12) {
        p.u8()?;
        p.r.input = Some(p.u8()?);
    }
    p.need(2)?;
    p.need(7)?;
    let (first, tail) = p.rse()?;
    p.r.output = p.send(true)?;
    if p.send(false)? != p.r.output {
        return None;
    }
    p.need(255)?;
    p.need(255)?;
    p.need(76)?;
    if p.cols.is_empty() {
        p.cols.push("1".into());
    }
    p.r.sql = format!("select {first}{} {tail}", p.cols.join(", "));
    p.r.binds = p.binds;
    Some(p.r)
}

fn quote(n: &str) -> String {
    format!("\"{}\"", n.replace('"', "\"\""))
}

impl P<'_> {
    fn peek(&self) -> Option<u8> {
        self.b.first().copied()
    }
    fn take(&mut self, n: usize) -> Option<&[u8]> {
        if self.b.len() < n {
            return None;
        }
        let (a, b) = self.b.split_at(n);
        self.b = b;
        Some(a)
    }
    fn u8(&mut self) -> Option<u8> {
        Some(self.take(1)?[0])
    }
    fn u16(&mut self) -> Option<usize> {
        let b = self.take(2)?;
        Some(u16::from_le_bytes([b[0], b[1]]) as usize)
    }
    fn need(&mut self, c: u8) -> Option<()> {
        (self.u8()? == c).then_some(())
    }
    fn name(&mut self) -> Option<String> {
        let n = self.u8()? as usize;
        String::from_utf8(self.take(n)?.to_vec()).ok()
    }
    fn fmt(&mut self) -> Option<Fmt> {
        let blr = self.u8()?;
        let mut f = Fmt { blr, len: 0, scale: 0, cs: 0 };
        match blr {
            14 | 37 | 40 => f.len = self.u16()?,
            15 | 38 | 41 => {
                f.cs = self.u16()? as u8;
                f.len = self.u16()?;
            }
            7 | 8 | 9 | 16 | 26 => f.scale = self.u8()? as i8,
            17 => {
                self.take(4)?;
            }
            10..=13 | 23..=25 | 27..=31 | 35 => {}
            _ => return None,
        }
        Some(f)
    }
    /// Devolve o `FIRST n` e o que vem a partir do FROM.
    fn rse(&mut self) -> Option<(String, String)> {
        self.need(67)?;
        let n = self.u8()?;
        let mut from = vec![];
        for _ in 0..n {
            self.need(74)?;
            let r = self.name()?;
            from.push(format!("{} C{}", quote(&r), self.u8()?));
        }
        let (mut first, mut cond, mut order) = (String::new(), String::new(), String::new());
        loop {
            match self.u8()? {
                255 => break,
                68 => first = format!("first {} ", self.value()?),
                69 => {
                    for _ in 0..self.u8()? {
                        self.value()?;
                    }
                    first += "distinct ";
                }
                70 => {
                    let mut v = vec![];
                    for _ in 0..self.u8()? {
                        let dir = match self.u8()? {
                            72 => "asc",
                            73 => "desc",
                            _ => return None,
                        };
                        v.push(format!("{} {dir}", self.value()?));
                    }
                    order = format!(" order by {}", v.join(", "));
                }
                71 => cond = format!(" where {}", self.cond()?),
                _ => return None,
            }
        }
        Some((first, format!("from {}{cond}{order}", from.join(" cross join "))))
    }
    fn literal(&mut self) -> Option<Value> {
        let f = self.fmt()?;
        Some(match f.blr {
            7 => Value::Int(self.u16()? as i16 as i128, f.scale),
            8 => {
                let b = self.take(4)?;
                Value::Int(i32::from_le_bytes([b[0], b[1], b[2], b[3]]) as i128, f.scale)
            }
            14 | 15 => Value::Str(String::from_utf8(self.take(f.len)?.to_vec()).ok()?.into()),
            _ => return None,
        })
    }
    fn value(&mut self) -> Option<String> {
        Some(match self.u8()? {
            21 => match self.literal()? {
                Value::Int(n, 0) => n.to_string(),
                Value::Str(s) => format!("'{}'", s.replace('\'', "''")),
                _ => return None,
            },
            23 => {
                let c = self.u8()?;
                format!("C{c}.{}", quote(&self.name()?))
            }
            c @ (25 | 41) => {
                let m = self.u8()?;
                if Some(m) != self.r.input {
                    return None;
                }
                let i = self.u16()?;
                let n = if c == 41 { Some(self.u16()?) } else { None };
                self.binds.push((i, n));
                match self.r.msgs.get(&m).and_then(|f| f.get(i)).filter(|f| self.typed && f.is_text()) {
                    Some(f) => format!("cast(? as varchar({}))", f.len.max(1)),
                    None => "?".into(),
                }
            }
            105 => {
                let keep = std::mem::replace(&mut self.typed, true);
                let v = format!("case when {} then {} else {} end", self.cond()?, self.value()?, self.value()?);
                self.typed = keep;
                v
            }
            c @ (34 | 35 | 36 | 39) => {
                let (a, b) = (self.value()?, self.value()?);
                format!("({a} {} {b})", ["+", "-", "*", "", "", "||"][c as usize - 34])
            }
            38 => format!("(-{})", self.value()?),
            44 => "current_user".into(),
            45 => "null".into(),
            _ => return None,
        })
    }
    fn cond(&mut self) -> Option<String> {
        let op = self.u8()?;
        let bin = |p: &mut Self, w: &str| Some(format!("({} {w} {})", p.value()?, p.value()?));
        match op {
            46 => bin(self, "is not distinct from"),
            47 => bin(self, "="),
            48 => bin(self, "<>"),
            49 => bin(self, ">"),
            50 => bin(self, ">="),
            51 => bin(self, "<"),
            52 => bin(self, "<="),
            53 => bin(self, "containing"),
            55 => bin(self, "starting with"),
            63 => bin(self, "like"),
            56 => Some(format!("({} between {} and {})", self.value()?, self.value()?, self.value()?)),
            57 => Some(format!("({} or {})", self.cond()?, self.cond()?)),
            58 => Some(format!("({} and {})", self.cond()?, self.cond()?)),
            59 => Some(format!("(not {})", self.cond()?)),
            60 => {
                let (_, t) = self.rse()?;
                Some(format!("exists(select 1 {t})"))
            }
            // MATCHING ... USING: só o padrão dos nomes gerados pelo servidor.
            106 => {
                let (a, b, c) = (self.value()?, self.value()?, self.value()?);
                (matches!(b.as_str(), "'RDB$+'" | "'SQL$+'") && c == "'+=[0-9][0-9]* *'").then(|| format!("({a} similar to '{}[0-9]+ *')", &b[1..5]))
            }
            61 => Some(format!("({} is null)", self.value()?)),
            _ => None,
        }
    }
    /// `SEND n` com as atribuições a seus campos.
    fn send(&mut self, row: bool) -> Option<u8> {
        self.need(14)?;
        let m = self.u8()?;
        let many = self.peek() == Some(2);
        if many {
            self.u8()?;
        }
        loop {
            self.need(1)?;
            let from = if self.peek() == Some(21) {
                self.u8()?;
                From::Const(self.literal()?)
            } else if row {
                let v = self.value()?;
                self.cols.push(v);
                From::Col(self.cols.len() - 1)
            } else {
                return None;
            };
            let two = match self.u8()? {
                25 => false,
                41 => true,
                _ => return None,
            };
            if self.u8()? != m {
                return None;
            }
            let i = self.u16()?;
            let null = if two { Some(self.u16()?) } else { None };
            let out = if row { &mut self.r.row } else { &mut self.r.tail };
            if let (From::Col(c), Some(n)) = (&from, null) {
                out.push((n, From::Null(*c)));
            }
            out.push((i, from));
            if !many {
                break;
            }
            if self.peek() == Some(255) {
                self.u8()?;
                break;
            }
        }
        Some(m)
    }
}
