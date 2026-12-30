//! Valores, descritores de tipo, conversões e aritmética.

use crate::charset::{self, Coll};
use crate::datetime as dt;
use crate::decimal::Dec;
use crate::error::*;
use serde::{Deserialize, Serialize};
use std::borrow::Cow;
use std::cmp::Ordering;
use std::sync::atomic::{AtomicU64, Ordering as AO};
use std::sync::Arc;

pub type Row = Arc<[Value]>;

#[derive(Debug)]
pub struct Blob {
    pub id: u64,
    pub sub: i16,
    pub cs: u8,
    body: Body,
}
/// Conteúdo de um blob: em memória ou ainda no arquivo do banco.
#[derive(Debug)]
enum Body {
    Mem(Vec<u8>),
    Disk(Arc<crate::disk::BlobRef>),
}

static BLOB_ID: AtomicU64 = AtomicU64::new(1 << 32 | 1);

impl Blob {
    pub fn make(sub: i16, cs: u8, data: Vec<u8>) -> Arc<Blob> {
        Self::with_id(BLOB_ID.fetch_add(1, AO::Relaxed), sub, cs, data)
    }
    pub fn with_id(id: u64, sub: i16, cs: u8, data: Vec<u8>) -> Arc<Blob> {
        Arc::new(Blob { id, sub, cs, body: Body::Mem(data) })
    }
    pub fn stored(sub: i16, cs: u8, r: Arc<crate::disk::BlobRef>) -> Arc<Blob> {
        Arc::new(Blob { id: BLOB_ID.fetch_add(1, AO::Relaxed), sub, cs, body: Body::Disk(r) })
    }
    /// O mesmo conteúdo com outro subtipo ou charset.
    pub fn retag(&self, sub: i16, cs: u8) -> Arc<Blob> {
        let body = match &self.body {
            Body::Mem(d) => Body::Mem(d.clone()),
            Body::Disk(r) => Body::Disk(r.clone()),
        };
        Arc::new(Blob { id: self.id, sub, cs, body })
    }
    pub fn stored_as(&self) -> Option<&crate::disk::BlobRef> {
        match &self.body {
            Body::Disk(r) => Some(r),
            Body::Mem(_) => None,
        }
    }
    pub fn len(&self) -> usize {
        match &self.body {
            Body::Mem(d) => d.len(),
            Body::Disk(r) => r.len,
        }
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    pub fn data(&self) -> Res<Cow<'_, [u8]>> {
        Ok(match &self.body {
            Body::Mem(d) => Cow::Borrowed(d),
            Body::Disk(r) => Cow::Owned(r.read()?),
        })
    }
    /// Conteúdo para contas que não podem falhar no meio. Uma falha de leitura fica anotada
    /// e é devolvida por `read_failure`, que toda gravação e toda linha entregue consultam.
    pub fn data_noted(&self) -> Cow<'_, [u8]> {
        self.data().unwrap_or_else(|e| {
            READ_FAILURE.with(|f| *f.borrow_mut() = Some(e));
            Cow::Borrowed(&[])
        })
    }
    pub fn text(&self) -> String {
        let d = self.data_noted();
        charset::decode(self.cs, &d).unwrap_or_else(|| d.iter().map(|&b| b as char).collect())
    }
}
thread_local!(static READ_FAILURE: std::cell::RefCell<Option<Error>> = const { std::cell::RefCell::new(None) });
/// Falha de leitura de blob ocorrida nesta thread desde a última consulta.
pub fn read_failure() -> Res<()> {
    READ_FAILURE.with(|f| f.borrow_mut().take()).map_or(Ok(()), Err)
}
impl PartialEq for Blob {
    fn eq(&self, o: &Blob) -> bool {
        self.len() == o.len() && matches!((self.data(), o.data()), (Ok(a), Ok(b)) if a == b)
    }
}

#[derive(Clone, Debug, PartialEq, Default)]
pub enum Value {
    #[default]
    Null,
    Bool(bool),
    /// Inteiro com escala (<= 0).
    Int(i128, i8),
    Double(f64),
    Dec(Dec),
    Str(Arc<str>),
    Bytes(Arc<[u8]>),
    Date(i32),
    Time(u32),
    Ts(i32, u32),
    /// Hora UTC e fuso.
    TimeTz(u32, u16),
    TsTz(i32, u32, u16),
    Blob(Arc<Blob>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Ty {
    Null,
    Bool,
    Short,
    Long,
    Int64,
    Int128,
    Float,
    Double,
    Dec16,
    Dec34,
    /// Comprimento em caracteres.
    Text(u32),
    Varying(u32),
    Date,
    Time,
    Timestamp,
    TimeTz,
    TimestampTz,
    Blob(i16),
    Array(crate::array::ArrayTy),
}

#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
pub struct Desc {
    pub ty: Ty,
    pub scale: i8,
    /// 1 = NUMERIC, 2 = DECIMAL.
    pub sub: i16,
    pub cs: u8,
    pub coll: Coll,
    pub nullable: bool,
    #[serde(default)]
    pub precision: u8,
}

impl Desc {
    pub const fn new(ty: Ty) -> Desc {
        Desc { ty, scale: 0, sub: 0, cs: 0, coll: Coll { id: 0, ci: false, ai: false, ling: false }, nullable: true, precision: 0 }
    }
    pub fn scaled(ty: Ty, scale: i8) -> Desc {
        Desc { scale, ..Desc::new(ty) }
    }
    pub fn text(n: u32, cs: u8) -> Desc {
        Desc { cs, ..Desc::new(Ty::Varying(n)) }
    }
    pub fn chars(n: u32, cs: u8) -> Desc {
        Desc { cs, ..Desc::new(Ty::Text(n)) }
    }
    pub fn not_null(mut self) -> Desc {
        self.nullable = false;
        self
    }
    pub fn null_if(mut self, n: bool) -> Desc {
        self.nullable = n;
        self
    }
    pub fn with_cs(mut self, cs: u8) -> Desc {
        self.cs = cs;
        self
    }
    pub fn is_text(&self) -> bool {
        matches!(self.ty, Ty::Text(_) | Ty::Varying(_))
    }
    pub fn is_blob(&self) -> bool {
        matches!(self.ty, Ty::Blob(_))
    }
    pub fn is_array(&self) -> bool {
        matches!(self.ty, Ty::Array(_))
    }
    pub fn is_exact(&self) -> bool {
        matches!(self.ty, Ty::Short | Ty::Long | Ty::Int64 | Ty::Int128)
    }
    pub fn is_dec(&self) -> bool {
        matches!(self.ty, Ty::Dec16 | Ty::Dec34)
    }
    pub fn is_num(&self) -> bool {
        self.is_exact() || self.is_dec() || matches!(self.ty, Ty::Float | Ty::Double)
    }
    pub fn is_dt(&self) -> bool {
        matches!(self.ty, Ty::Date | Ty::Time | Ty::Timestamp | Ty::TimeTz | Ty::TimestampTz)
    }
    /// Comprimento em caracteres ao virar texto.
    pub fn text_len(&self) -> u32 {
        match self.ty {
            Ty::Text(n) | Ty::Varying(n) => n,
            Ty::Null => 1,
            Ty::Bool => 5,
            Ty::Short => 6 + (self.scale != 0) as u32,
            Ty::Long => 11 + (self.scale != 0) as u32,
            Ty::Int64 => 20 + (self.scale != 0) as u32,
            Ty::Int128 => 45,
            Ty::Float => 15,
            Ty::Double => 24,
            Ty::Dec16 => 23,
            Ty::Dec34 => 42,
            Ty::Date => 10,
            Ty::Time => 13,
            Ty::Timestamp => 24,
            Ty::TimeTz => 46,
            Ty::TimestampTz => 57,
            Ty::Blob(_) => 32765,
            Ty::Array(_) => 8,
        }
    }
    /// Bytes ocupados na mensagem do protocolo.
    pub fn byte_len(&self) -> u32 {
        match self.ty {
            Ty::Text(n) | Ty::Varying(n) => n * charset::bpc(self.cs),
            Ty::Null | Ty::Bool => 1,
            Ty::Short => 2,
            Ty::Long | Ty::Float | Ty::Date | Ty::Time => 4,
            Ty::Int64 | Ty::Double | Ty::Dec16 | Ty::Timestamp | Ty::Blob(_) | Ty::Array(_) | Ty::TimeTz => 8,
            Ty::TimestampTz => 12,
            Ty::Int128 | Ty::Dec34 => 16,
        }
    }
    pub fn name(&self) -> String {
        match self.ty {
            _ if self.is_exact() && (self.sub != 0 || self.scale != 0) => {
                format!("{}({}, {})", if self.sub == 2 { "DECIMAL" } else { "NUMERIC" }, self.precision, -self.scale)
            }
            Ty::Null => "NULL".into(),
            Ty::Bool => "BOOLEAN".into(),
            Ty::Short => "SMALLINT".into(),
            Ty::Long => "INTEGER".into(),
            Ty::Int64 => "BIGINT".into(),
            Ty::Int128 => "INT128".into(),
            Ty::Float => "FLOAT".into(),
            Ty::Double => "DOUBLE PRECISION".into(),
            Ty::Dec16 => "DECFLOAT(16)".into(),
            Ty::Dec34 => "DECFLOAT(34)".into(),
            Ty::Text(n) => format!("CHAR({n})"),
            Ty::Varying(n) => format!("VARCHAR({n})"),
            Ty::Date => "DATE".into(),
            Ty::Time => "TIME".into(),
            Ty::Timestamp => "TIMESTAMP".into(),
            Ty::TimeTz => "TIME WITH TIME ZONE".into(),
            Ty::TimestampTz => "TIMESTAMP WITH TIME ZONE".into(),
            Ty::Blob(s) => format!("BLOB SUB_TYPE {s}"),
            Ty::Array(_) => "ARRAY".into(),
        }
    }
}

/// Dados de sessão de que as conversões dependem.
#[derive(Clone, Copy, Debug)]
pub struct Sess {
    /// Instante UTC da instrução corrente.
    pub now: (i32, u32),
    pub tz: u16,
    pub cs: u8,
}
impl Default for Sess {
    fn default() -> Self {
        Sess { now: dt::now_utc(), tz: dt::system_zone(), cs: 0 }
    }
}
impl Sess {
    pub fn local(&self) -> (i32, u32) {
        dt::utc_to_local(self.now.0, self.now.1, self.tz)
    }
}

pub fn overflow() -> Error {
    gds("arith_except").gds("numeric_out_of_range")
}
pub fn conv_err(s: &str) -> Error {
    gds("convert_error").s(s)
}
pub fn truncation(max: usize, got: usize) -> Error {
    gds("arith_except").gds("string_truncation").gds("trunc_limits").n(max as i32).n(got as i32)
}

pub fn str_val(s: impl AsRef<str>) -> Value {
    Value::Str(Arc::from(s.as_ref()))
}
pub fn int(v: impl Into<i128>) -> Value {
    Value::Int(v.into(), 0)
}

fn p10(n: u32) -> Option<i128> {
    10i128.checked_pow(n)
}
/// Muda a escala com arredondamento half-up.
pub fn rescale(v: i128, from: i8, to: i8) -> Option<i128> {
    match from.cmp(&to) {
        Ordering::Equal => Some(v),
        Ordering::Greater => v.checked_mul(p10((from as i32 - to as i32) as u32)?),
        Ordering::Less => {
            let p = p10((to as i32 - from as i32) as u32)?;
            let (q, r) = (v / p, v % p);
            Some(q + if r.abs() >= p - r.abs() { v.signum() } else { 0 })
        }
    }
}
fn fits(ty: Ty, v: i128) -> bool {
    match ty {
        Ty::Short => i16::try_from(v).is_ok(),
        Ty::Long => i32::try_from(v).is_ok(),
        Ty::Int64 => i64::try_from(v).is_ok(),
        _ => true,
    }
}
pub fn check_int(v: Option<i128>, d: &Desc) -> Res<Value> {
    match v {
        Some(v) if fits(d.ty, v) => Ok(Value::Int(v, d.scale)),
        _ => Err(overflow()),
    }
}

pub fn fmt_scaled(v: i128, scale: i8) -> String {
    if scale == 0 {
        return v.to_string();
    }
    let n = -scale as usize;
    let s = format!("{:0>1$}", v.unsigned_abs(), n + 1);
    format!("{}{}.{}", if v < 0 { "-" } else { "" }, &s[..s.len() - n], &s[s.len() - n..])
}
/// Texto de ponto flutuante com `prec` dígitos significativos, no estilo do Firebird.
pub fn fmt_double(f: f64, prec: usize) -> String {
    if f.is_nan() {
        return "NaN".into();
    }
    if f.is_infinite() {
        return if f < 0.0 { "-Infinity" } else { "Infinity" }.into();
    }
    if f == 0.0 {
        return format!("{:.*}", prec - 1, 0.0);
    }
    let e = format!("{:.*e}", prec - 1, f);
    let (m, x) = e.split_once('e').unwrap_or((&e, "0"));
    let x: i32 = x.parse().unwrap_or(0);
    if (-4..prec as i32).contains(&x) {
        let n = (prec as i32 - 1 - x) as usize;
        return format!("{f:.n$}{}", if n == 0 { "." } else { "" });
    }
    format!("{m}e{}{:02}", if x < 0 { '-' } else { '+' }, x.abs())
}
/// Texto que cabe em `n` posições: reduz a precisão como o Firebird, que reserva
/// uma posição para o sinal e não desce a menos de dois dígitos.
pub fn fit_double(f: f64, prec: usize, n: usize) -> Res<String> {
    let mut p = prec;
    loop {
        let t = fmt_double(f, p);
        let len = t.len() + usize::from(!t.starts_with('-'));
        if len <= n {
            return Ok(t);
        }
        match p.checked_sub(len - n) {
            Some(q) if q >= 2 => p = q,
            _ => return Err(overflow()),
        }
    }
}

impl Value {
    pub fn is_null(&self) -> bool {
        matches!(self, Value::Null)
    }
    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Value::Bool(b) => Some(*b),
            _ => None,
        }
    }
    /// Texto de exibição, sem limite de tamanho.
    pub fn to_text(&self, s: &Sess) -> String {
        match self {
            Value::Null => String::new(),
            Value::Bool(b) => if *b { "TRUE" } else { "FALSE" }.into(),
            Value::Int(v, sc) => fmt_scaled(*v, *sc),
            Value::Double(f) => fmt_double(*f, 16),
            Value::Dec(d) => d.to_string(),
            Value::Str(x) => x.to_string(),
            Value::Bytes(b) => b.iter().map(|&x| x as char).collect(),
            Value::Date(d) => dt::fmt_date(*d),
            Value::Time(t) => dt::fmt_time(*t),
            Value::Ts(d, t) => format!("{} {}", dt::fmt_date(*d), dt::fmt_time(*t)),
            Value::TimeTz(t, z) => format!("{} {}", dt::fmt_time(dt::time_to_local(*t, *z)), dt::zone_name(*z)),
            Value::TsTz(d, t, z) => {
                let (d, t) = dt::utc_to_local(*d, *t, *z);
                format!("{} {} {}", dt::fmt_date(d), dt::fmt_time(t), dt::zone_name(*z))
            }
            Value::Blob(b) => {
                let _ = s;
                b.text()
            }
        }
    }
    pub fn to_f64(&self) -> Res<f64> {
        Ok(match self {
            Value::Int(v, 0) => *v as f64,
            Value::Int(v, s) => *v as f64 / 10f64.powi(-*s as i32),
            Value::Double(f) => *f,
            Value::Dec(d) => d.to_f64(),
            Value::Str(s) => parse_f64(s)?,
            Value::Bool(_) => return Err(conv_err("BOOLEAN")),
            _ => return Err(conv_err(&self.to_text(&Sess::default()))),
        })
    }
    pub fn to_dec(&self) -> Res<Dec> {
        Ok(match self {
            Value::Int(v, s) => Dec::from_int(*v, *s),
            Value::Double(f) => Dec::from_f64(*f),
            Value::Dec(d) => *d,
            Value::Str(s) => Dec::parse(s).ok_or_else(|| conv_err(s))?,
            _ => return Err(conv_err(&self.to_text(&Sess::default()))),
        })
    }
    /// Valor inteiro (arredondado) para argumentos de função.
    pub fn to_i64(&self) -> Res<i64> {
        match cast(self, &Desc::new(Ty::Int64), &Sess::default())? {
            Value::Int(v, _) => Ok(v as i64),
            _ => Ok(0),
        }
    }
    pub fn bytes(&self, s: &Sess) -> Vec<u8> {
        match self {
            Value::Bytes(b) => b.to_vec(),
            Value::Blob(b) => b.data_noted().into_owned(),
            v => v.to_text(s).into_bytes(),
        }
    }
}

fn parse_f64(s: &str) -> Res<f64> {
    let t = s.trim();
    if t.is_empty() {
        return Err(conv_err(s));
    }
    if let Some(h) = t.strip_prefix("0x").or(t.strip_prefix("0X")) {
        return i128::from_str_radix(h, 16).map(|v| v as f64).map_err(|_| conv_err(s));
    }
    if t.bytes().any(|c| c.is_ascii_alphabetic() && !matches!(c, b'e' | b'E')) {
        return Err(conv_err(s));
    }
    t.parse().map_err(|_| conv_err(s))
}
/// Texto -> inteiro escalado, com arredondamento.
fn parse_scaled(s: &str, scale: i8) -> Res<Option<i128>> {
    let t = s.trim();
    if let Ok(v) = t.parse::<i128>() {
        return Ok(rescale(v, 0, scale));
    }
    if let Some(h) = t.strip_prefix("0x").or(t.strip_prefix("0X")) {
        // Até 8 dígitos hexadecimais representam um INTEGER com sinal; até 16, BIGINT.
        let v = u128::from_str_radix(h, 16).map_err(|_| conv_err(s))?;
        let v = if h.len() <= 8 { v as u32 as i32 as i128 } else if h.len() <= 16 { v as u64 as i64 as i128 } else { v as i128 };
        return Ok(rescale(v, 0, scale));
    }
    match Dec::parse(t) {
        Some(d @ Dec::Num(..)) => Ok(d.to_scaled(scale)),
        _ => Err(conv_err(s)),
    }
}

/// Ajusta um texto ao tipo de destino: charset, truncamento e preenchimento.
fn fit_text(s: &str, d: &Desc, n: u32, pad: bool) -> Res<Value> {
    if d.cs == charset::OCTETS {
        let mut b: Vec<u8> = s.chars().map(|c| c as u32 as u8).collect();
        return fit_bytes(&mut b, n, pad);
    }
    let len = if s.is_ascii() { s.len() } else { s.chars().count() };
    let n = n as usize;
    if len > n {
        let t = s.trim_end_matches(' ');
        let tl = t.chars().count();
        if tl > n {
            return Err(truncation(n, len));
        }
        return Ok(str_val(s.chars().take(n).collect::<String>()));
    }
    if pad && len < n {
        let mut o = String::with_capacity(s.len() + n - len);
        o.push_str(s);
        o.extend(std::iter::repeat_n(' ', n - len));
        return Ok(Value::Str(o.into()));
    }
    Ok(str_val(s))
}
fn fit_bytes(b: &mut Vec<u8>, n: u32, pad: bool) -> Res<Value> {
    let n = n as usize;
    if b.len() > n {
        if b[n..].iter().any(|&c| c != 0) {
            return Err(truncation(n, b.len()));
        }
        b.truncate(n);
    }
    if pad {
        b.resize(n, 0);
    }
    Ok(Value::Bytes(Arc::from(&b[..])))
}

/// Converte `v` para o tipo `d`. O charset de origem do texto deve ser compatível
/// (a reinterpretação de NONE é feita por `recode`).
pub fn cast(v: &Value, d: &Desc, s: &Sess) -> Res<Value> {
    let bad = || conv_err(&v.to_text(s));
    Ok(match (d.ty, v) {
        (_, Value::Null) => Value::Null,
        (Ty::Null, v) => v.clone(),
        (Ty::Array(_), Value::Blob(b)) if b.sub == crate::array::SUB => v.clone(),
        (Ty::Array(_), _) => return Err(gds("array_convert_error")),
        (_, Value::Blob(b)) if b.sub == crate::array::SUB => return Err(conv_err("ARRAY")),
        (Ty::Short | Ty::Long | Ty::Int64 | Ty::Int128, _) => {
            let r = match v {
                Value::Int(x, sc) => rescale(*x, *sc, d.scale),
                Value::Double(f) => {
                    let x = f * 10f64.powi(-d.scale as i32);
                    if !x.is_finite() || x.abs() > 1.7e38 {
                        return Err(overflow());
                    }
                    Some(x.round() as i128)
                }
                Value::Dec(x) => x.to_scaled(d.scale),
                Value::Str(x) => parse_scaled(x, d.scale)?,
                Value::Bytes(_) => parse_scaled(&v.to_text(s), d.scale)?,
                Value::Blob(b) => parse_scaled(&b.text(), d.scale)?,
                _ => return Err(bad()),
            };
            check_int(r, d)?
        }
        (Ty::Float, _) => {
            let f = match v {
                Value::Blob(b) => parse_f64(&b.text())?,
                v => v.to_f64()?,
            };
            let g = f as f32;
            if g.is_infinite() && f.is_finite() {
                return Err(gds("arith_except").gds("exception_float_overflow"));
            }
            Value::Double(g as f64)
        }
        (Ty::Double, Value::Blob(b)) => Value::Double(parse_f64(&b.text())?),
        (Ty::Double, _) => Value::Double(v.to_f64()?),
        (Ty::Dec16, _) => Value::Dec(v.to_dec()?.round_to(16)),
        (Ty::Dec34, _) => Value::Dec(v.to_dec()?),
        (Ty::Bool, Value::Bool(_)) => v.clone(),
        (Ty::Bool, Value::Str(x)) => match x.trim().to_ascii_uppercase().as_str() {
            "TRUE" => Value::Bool(true),
            "FALSE" => Value::Bool(false),
            _ => return Err(bad()),
        },
        (Ty::Bool, _) => return Err(bad()),
        (Ty::Text(n) | Ty::Varying(n), _) => {
            let pad = matches!(d.ty, Ty::Text(_));
            match v {
                Value::Str(x) => fit_text(x, d, n, pad)?,
                Value::Bytes(b) if d.cs == charset::OCTETS => fit_bytes(&mut b.to_vec(), n, pad)?,
                Value::Bytes(b) => {
                    let t = charset::decode(d.cs, b).ok_or_else(|| gds("malformed_string"))?;
                    fit_text(&t, d, n, pad)?
                }
                Value::Blob(b) => {
                    if d.cs == charset::OCTETS {
                        fit_bytes(&mut b.data()?.into_owned(), n, pad)?
                    } else {
                        let t = charset::convert(&b.text(), b.cs, d.cs).ok_or_else(|| gds("transliteration_failed"))?;
                        fit_text(&t, d, n, pad)?
                    }
                }
                Value::Double(f) => fit_text(&fit_double(*f, 16, n as usize)?, d, n, pad)?,
                Value::Int(..) => {
                    let t = v.to_text(s);
                    if t.len() > n as usize {
                        return Err(conv_err(&t));
                    }
                    fit_text(&t, d, n, pad)?
                }
                _ => fit_text(&v.to_text(s), d, n, pad)?,
            }
        }
        (Ty::Blob(sub), _) => match v {
            Value::Blob(b) if b.sub == sub && (sub != 1 || b.cs == d.cs) => v.clone(),
            Value::Blob(b) => {
                let data = if sub == 1 && b.sub == 1 {
                    let t = charset::convert(&b.text(), b.cs, d.cs).ok_or_else(|| gds("transliteration_failed"))?;
                    charset::encode(d.cs, &t).ok_or_else(|| gds("transliteration_failed"))?
                } else {
                    b.data()?.into_owned()
                };
                Value::Blob(Blob::make(sub, d.cs, data))
            }
            Value::Bytes(b) => Value::Blob(Blob::make(sub, d.cs, b.to_vec())),
            v => {
                let cs = if sub == 1 { d.cs } else { s.cs };
                let data = charset::encode(cs, &v.to_text(s)).ok_or_else(|| gds("transliteration_failed"))?;
                Value::Blob(Blob::make(sub, cs, data))
            }
        },
        (_, Value::Str(x)) => parse_dt(x, d, s)?,
        (_, Value::Blob(b)) => parse_dt(&b.text(), d, s)?,
        (Ty::Date, Value::Date(_)) => v.clone(),
        (Ty::Date, Value::Ts(x, _)) => Value::Date(*x),
        (Ty::Date, Value::TsTz(x, t, _)) => Value::Date(dt::utc_to_local(*x, *t, s.tz).0),
        (Ty::Time, Value::Time(_)) => v.clone(),
        (Ty::Time, Value::Ts(_, t)) => Value::Time(*t),
        (Ty::Time, Value::TimeTz(t, _)) => Value::Time(dt::time_to_local(*t, s.tz)),
        (Ty::Time, Value::TsTz(x, t, _)) => Value::Time(dt::utc_to_local(*x, *t, s.tz).1),
        (Ty::Timestamp, Value::Ts(..)) => v.clone(),
        (Ty::Timestamp, Value::Date(x)) => Value::Ts(*x, 0),
        (Ty::Timestamp, Value::Time(t)) => Value::Ts(s.local().0, *t),
        (Ty::Timestamp, Value::TimeTz(t, _)) => Value::Ts(s.local().0, dt::time_to_local(*t, s.tz)),
        (Ty::Timestamp, Value::TsTz(x, t, _)) => {
            let (a, b) = dt::utc_to_local(*x, *t, s.tz);
            Value::Ts(a, b)
        }
        (Ty::TimeTz, Value::TimeTz(..)) => v.clone(),
        (Ty::TimeTz, Value::Time(t)) => Value::TimeTz(dt::time_to_utc(*t, s.tz), s.tz),
        (Ty::TimeTz, Value::Ts(_, t)) => Value::TimeTz(dt::time_to_utc(*t, s.tz), s.tz),
        (Ty::TimeTz, Value::TsTz(x, t, z)) => Value::TimeTz(dt::time_to_utc(dt::utc_to_local(*x, *t, *z).1, *z), *z),
        (Ty::TimestampTz, Value::TsTz(..)) => v.clone(),
        (Ty::TimestampTz, _) => {
            let (a, b, z) = match v {
                Value::Date(x) => (*x, 0, s.tz),
                Value::Ts(x, t) => (*x, *t, s.tz),
                Value::Time(t) => (s.local().0, *t, s.tz),
                Value::TimeTz(t, z) => (dt::utc_to_local(s.now.0, s.now.1, *z).0, dt::time_to_local(*t, *z), *z),
                _ => return Err(bad()),
            };
            let (a, b) = dt::local_to_utc(a, b, z);
            Value::TsTz(a, b, z)
        }
        _ => return Err(bad()),
    })
}

fn parse_dt(x: &str, d: &Desc, s: &Sess) -> Res<Value> {
    let bad = || conv_err(x);
    let p = dt::parse(x, s.local()).ok_or_else(bad)?;
    Ok(match d.ty {
        Ty::Date => match p {
            dt::Parsed { date: Some(a), zone: None, .. } => Value::Date(a),
            _ => return Err(bad()),
        },
        Ty::Time => Value::Time(p.time.filter(|_| p.zone.is_none()).ok_or_else(bad)?),
        Ty::Timestamp if p.zone.is_none() => Value::Ts(p.date.ok_or_else(bad)?, p.time.unwrap_or(0)),
        Ty::TimeTz => {
            let z = p.zone.unwrap_or(s.tz);
            Value::TimeTz(dt::time_to_utc(p.time.ok_or_else(bad)?, z), z)
        }
        Ty::TimestampTz => {
            let z = p.zone.unwrap_or(s.tz);
            let (a, b) = dt::local_to_utc(p.date.ok_or_else(bad)?, p.time.unwrap_or(0), z);
            Value::TsTz(a, b, z)
        }
        _ => return Err(bad()),
    })
}

/// Reinterpreta texto ao trocar de charset (NONE <-> outros).
pub fn recode(v: Value, from: u8, to: u8) -> Res<Value> {
    if from == to {
        return Ok(v);
    }
    Ok(match v {
        Value::Str(ref s) if s.is_ascii() => v,
        Value::Str(s) => Value::Str(
            charset::convert(&s, from, to)
                .ok_or_else(|| if from <= 1 { gds("malformed_string") } else { gds("arith_except").gds("transliteration_failed") })?
                .into(),
        ),
        v => v,
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Add,
    Sub,
    Mul,
    Div,
}

pub fn div_zero(float: bool) -> Error {
    gds("arith_except").gds(if float { "exception_float_divide_by_zero" } else { "exception_integer_divide_by_zero" })
}

/// Aritmética numérica no tipo de resultado `d`.
pub fn arith(op: Op, a: &Value, b: &Value, d: &Desc) -> Res<Value> {
    if a.is_null() || b.is_null() {
        return Ok(Value::Null);
    }
    match d.ty {
        Ty::Dec16 | Ty::Dec34 => {
            let p = if d.ty == Ty::Dec16 { 16 } else { 34 };
            let (x, y) = (a.to_dec()?, b.to_dec()?);
            let r = match op {
                Op::Add => x.add(y, p),
                Op::Sub => x.add(y.neg(), p),
                Op::Mul => x.mul(y, p),
                Op::Div => x.div(y, p).ok_or_else(|| gds("arith_except").gds("decfloat_divide_by_zero"))?,
            };
            if matches!(r, Dec::Inf(_)) && !matches!(x, Dec::Inf(_)) && !matches!(y, Dec::Inf(_)) {
                return Err(gds("arith_except").gds("decfloat_overflow"));
            }
            Ok(Value::Dec(r))
        }
        Ty::Double | Ty::Float => {
            let (x, y) = (a.to_f64()?, b.to_f64()?);
            let r = match op {
                Op::Add => x + y,
                Op::Sub => x - y,
                Op::Mul => x * y,
                Op::Div => {
                    if y == 0.0 {
                        return Err(div_zero(true));
                    }
                    x / y
                }
            };
            if r.is_infinite() && x.is_finite() && y.is_finite() {
                return Err(gds("arith_except").gds("exception_float_overflow"));
            }
            Ok(Value::Double(r))
        }
        _ => {
            let conv = |v: &Value| -> Res<(i128, i8)> {
                match v {
                    Value::Int(v, s) => Ok((*v, *s)),
                    v => match cast(v, &Desc::scaled(Ty::Int128, d.scale), &Sess::default())? {
                        Value::Int(v, s) => Ok((v, s)),
                        _ => Err(overflow()),
                    },
                }
            };
            let ((x, sx), (y, sy)) = (conv(a)?, conv(b)?);
            let r = match op {
                Op::Add | Op::Sub => {
                    let x = rescale(x, sx, d.scale).ok_or_else(overflow)?;
                    let y = rescale(y, sy, d.scale).ok_or_else(overflow)?;
                    if op == Op::Add { x.checked_add(y) } else { x.checked_sub(y) }
                }
                Op::Mul => x.checked_mul(y).and_then(|r| rescale(r, sx + sy, d.scale)),
                Op::Div => {
                    if y == 0 {
                        return Err(div_zero(false));
                    }
                    // Resultado com escala sx + sy, truncado.
                    p10((-2 * sy as i32) as u32).and_then(|p| x.checked_mul(p)).map(|x| x / y).and_then(|r| rescale(r, sx + sy, d.scale))
                }
            };
            match r {
                Some(v) if fits(d.ty, v) => Ok(Value::Int(v, d.scale)),
                _ => Err(if op == Op::Div { overflow() } else { gds("exception_integer_overflow") }),
            }
        }
    }
}

/// Aritmética com datas e horas.
pub fn arith_dt(op: Op, a: &Value, b: &Value) -> Res<Value> {
    use Value::*;
    if a.is_null() || b.is_null() {
        return Ok(Null);
    }
    let range = || gds("date_range_exceeded");
    let days = |v: &Value| -> Res<i64> {
        // Dias em unidades de 1e-4 s.
        Ok(match v {
            Int(x, 0) => (*x as i64).checked_mul(dt::DAY).ok_or_else(range)?,
            Int(x, s) => rescale(*x * dt::DAY as i128, *s, 0).ok_or_else(range)? as i64,
            v => (v.to_f64()? * dt::DAY as f64).round() as i64,
        })
    };
    let ts = |v: i64| -> Res<(i32, u32)> {
        let (d, t) = dt::split(v);
        if dt::valid_date(d as i64) { Ok((d, t)) } else { Err(range()) }
    };
    let sub = op == Op::Sub;
    let sign = if sub { -1 } else { 1 };
    // Diferenças em dias com 9 casas decimais.
    let diff = |x: i64| Int((x as i128 * 1_000_000_000 + (x.signum() * dt::DAY / 2) as i128) / dt::DAY as i128, -9);
    Ok(match (a, b) {
        (Date(x), Date(y)) if sub => int(x - y),
        (Time(x), Time(y)) | (TimeTz(x, _), TimeTz(y, _)) if sub => Int(*x as i128 - *y as i128, -4),
        (Ts(x, t), Ts(y, u)) | (TsTz(x, t, _), TsTz(y, u, _)) if sub => diff(dt::join(*x, *t) - dt::join(*y, *u)),
        (Ts(x, t), Date(y)) if sub => diff(dt::join(*x, *t) - dt::join(*y, 0)),
        (Date(x), Ts(y, u)) if sub => diff(dt::join(*x, 0) - dt::join(*y, *u)),
        (Date(x), Time(t)) | (Time(t), Date(x)) if !sub => Ts(*x, *t),
        (Date(x), TimeTz(t, z)) | (TimeTz(t, z), Date(x)) if !sub => {
            let (a, b) = dt::local_to_utc(*x, dt::time_to_local(*t, *z), *z);
            TsTz(a, b, *z)
        }
        (Date(x), n) | (n, Date(x)) => {
            let r = *x as i64 + sign * match cast(n, &Desc::new(Ty::Int64), &Sess::default())? {
                Int(v, _) => v as i64,
                _ => 0,
            };
            if !dt::valid_date(r) {
                return Err(range());
            }
            Date(r as i32)
        }
        (Ts(x, t), n) | (n, Ts(x, t)) => {
            let (d, t) = ts(dt::join(*x, *t) + sign * days(n)?)?;
            Ts(d, t)
        }
        (TsTz(x, t, z), n) | (n, TsTz(x, t, z)) => {
            let (d, t) = ts(dt::join(*x, *t) + sign * days(n)?)?;
            TsTz(d, t, *z)
        }
        (Time(t), n) | (n, Time(t)) | (TimeTz(t, _), n) | (n, TimeTz(t, _)) => {
            // Segundos, módulo um dia.
            let secs = match cast(n, &Desc::scaled(Ty::Int64, -4), &Sess::default())? {
                Int(v, _) => v as i64,
                _ => 0,
            };
            let r = (*t as i64 + sign * secs).rem_euclid(dt::DAY) as u32;
            match (a, b) {
                (TimeTz(_, z), _) | (_, TimeTz(_, z)) => TimeTz(r, *z),
                _ => Time(r),
            }
        }
        _ => return Err(gds("expression_eval_err")),
    })
}

/// Compara valores não nulos de classes compatíveis.
pub fn compare(a: &Value, b: &Value, c: Coll) -> Ordering {
    use Value::*;
    match (a, b) {
        (Int(x, s), Int(y, t)) => {
            if s == t {
                return x.cmp(y);
            }
            let m = (*s).min(*t);
            match (rescale(*x, *s, m), rescale(*y, *t, m)) {
                (Some(x), Some(y)) => x.cmp(&y),
                _ => crate::decimal::Dec::from_int(*x, *s).cmp(crate::decimal::Dec::from_int(*y, *t)),
            }
        }
        (Dec(x), y) => y.to_dec().map_or(Ordering::Less, |y| x.cmp(y)),
        (x, Dec(y)) => x.to_dec().map_or(Ordering::Greater, |x| x.cmp(*y)),
        (Double(_), _) | (_, Double(_)) => {
            let (x, y) = (a.to_f64().unwrap_or(f64::NAN), b.to_f64().unwrap_or(f64::NAN));
            x.partial_cmp(&y).unwrap_or_else(|| x.is_nan().cmp(&y.is_nan()))
        }
        (Str(x), Str(y)) => charset::compare(x, y, c),
        (Bytes(x), Bytes(y)) => {
            let n = x.len().max(y.len());
            let g = |v: &[u8], i: usize| v.get(i).copied().unwrap_or(0);
            (0..n).map(|i| g(x, i).cmp(&g(y, i))).find(|o| *o != Ordering::Equal).unwrap_or(Ordering::Equal)
        }
        (Bool(x), Bool(y)) => x.cmp(y),
        (Date(x), Date(y)) => x.cmp(y),
        (Date(x), Ts(y, t)) => (*x, 0).cmp(&(*y, *t)),
        (Ts(x, t), Date(y)) => (*x, *t).cmp(&(*y, 0)),
        (Ts(x, t), Ts(y, u)) | (TsTz(x, t, _), TsTz(y, u, _)) => (x, t).cmp(&(y, u)),
        (Time(x), Time(y)) | (TimeTz(x, _), TimeTz(y, _)) => x.cmp(y),
        (Blob(_), _) | (_, Blob(_)) => {
            let s = Sess::default();
            let raw = |v: &Value| match v {
                Blob(b) if b.sub != 1 => Some(b.data_noted().into_owned()),
                _ => None,
            };
            if let (Some(x), Some(y)) = (raw(a), raw(b)) {
                return x.cmp(&y);
            }
            charset::compare(&a.to_text(&s), &b.to_text(&s), c)
        }
        (Str(x), Bytes(y)) => {
            let t: std::string::String = y.iter().map(|&b| b as char).collect();
            charset::compare(x, &t, c)
        }
        (Bytes(_), Str(_)) => compare(b, a, c).reverse(),
        _ => Ordering::Equal,
    }
}

/// Classe de chave: define a codificação que preserva a ordem.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum KeyClass {
    Int(i8),
    F64,
    Dec,
    Text(Coll),
    Raw,
    Dt,
}

impl KeyClass {
    pub fn of(d: &Desc) -> KeyClass {
        match d.ty {
            Ty::Short | Ty::Long | Ty::Int64 | Ty::Int128 => KeyClass::Int(d.scale),
            Ty::Float | Ty::Double => KeyClass::F64,
            Ty::Dec16 | Ty::Dec34 => KeyClass::Dec,
            Ty::Text(_) | Ty::Varying(_) if d.cs == charset::OCTETS => KeyClass::Raw,
            Ty::Blob(1) | Ty::Text(_) | Ty::Varying(_) => KeyClass::Text(d.coll),
            Ty::Blob(_) => KeyClass::Raw,
            _ => KeyClass::Dt,
        }
    }
    /// Classe comum para junção por hash entre dois tipos numéricos.
    pub fn common(a: &Desc, b: &Desc) -> Option<KeyClass> {
        let (x, y) = (KeyClass::of(a), KeyClass::of(b));
        if a.is_dt() && a.ty != b.ty {
            return None;
        }
        match (x, y) {
            _ if x == y => Some(x),
            (KeyClass::Int(a), KeyClass::Int(b)) => Some(KeyClass::Int(a.min(b))),
            (KeyClass::Text(_), KeyClass::Text(_)) => None,
            (KeyClass::F64, KeyClass::Int(_)) | (KeyClass::Int(_), KeyClass::F64) => Some(KeyClass::F64),
            (KeyClass::Dec, KeyClass::Int(_) | KeyClass::F64) | (KeyClass::Int(_) | KeyClass::F64, KeyClass::Dec) => Some(KeyClass::Dec),
            _ => None,
        }
    }
}

/// Acrescenta `v` à chave `k`. Nulos ordenam primeiro. Valores sem representação exata
/// na classe são arredondados para baixo (quem consulta refaz o filtro).
pub fn push_key(k: &mut Vec<u8>, v: &Value, c: KeyClass) {
    if v.is_null() {
        k.push(0);
        return;
    }
    k.push(1);
    let escaped = |k: &mut Vec<u8>, b: &[u8]| {
        for &x in b {
            k.push(x);
            if x == 0 {
                k.push(0xFF);
            }
        }
        k.extend_from_slice(&[0, 0]);
    };
    match c {
        KeyClass::Int(sc) => {
            let x = match v {
                Value::Int(x, s) if *s == sc => *x,
                Value::Int(x, s) if *s > sc => rescale(*x, *s, sc).unwrap_or(if *x < 0 { i128::MIN } else { i128::MAX }),
                Value::Int(x, s) => p10((sc - *s) as u32).map_or(0, |p| x.div_euclid(p)),
                Value::Dec(d) => match d {
                    Dec::Num(c, e) if *e < sc as i32 => {
                        let n = (sc as i32 - e) as u32;
                        p10(n).map_or(if *c < 0 { -1 } else { 0 }, |p| c.div_euclid(p))
                    }
                    Dec::Num(c, _) => d.to_scaled(sc).unwrap_or(if *c < 0 { i128::MIN } else { i128::MAX }),
                    Dec::Inf(true) => i128::MIN,
                    _ => i128::MAX,
                },
                v => (v.to_f64().unwrap_or(0.0) * 10f64.powi(-sc as i32)).floor() as i128,
            };
            // 16 bytes seriam desperdício para valores comuns: comprimento + magnitude.
            let u = (x as u128) ^ (1 << 127);
            let b = u.to_be_bytes();
            if let Ok(s) = i64::try_from(x) {
                k.push(0x80);
                k.extend_from_slice(&((s as u64) ^ (1 << 63)).to_be_bytes());
            } else {
                k.push(if x < 0 { 0x40 } else { 0xC0 });
                k.extend_from_slice(&b);
            }
        }
        KeyClass::F64 => {
            let mut f = v.to_f64().unwrap_or(f64::NAN);
            if f == 0.0 {
                f = 0.0;
            }
            let b = f.to_bits();
            k.extend_from_slice(&(if b >> 63 == 1 { !b } else { b | 1 << 63 }).to_be_bytes());
        }
        KeyClass::Dec => {
            let mut b: Vec<u8> = vec![];
            let neg = match v.to_dec().unwrap_or(Dec::NaN).normalize() {
                Dec::Inf(true) => {
                    k.push(0);
                    return;
                }
                Dec::Inf(false) => {
                    k.push(4);
                    return;
                }
                Dec::NaN => {
                    k.push(5);
                    return;
                }
                Dec::Num(0, _) => {
                    k.push(2);
                    return;
                }
                Dec::Num(c, e) => {
                    let s = c.unsigned_abs().to_string();
                    b.extend_from_slice(&((e + s.len() as i32 + 10000) as u16).to_be_bytes());
                    b.extend(format!("{s:0<38}").bytes());
                    c < 0
                }
            };
            k.push(if neg { 1 } else { 3 });
            k.extend(b.iter().map(|x| if neg { !x } else { *x }));
        }
        KeyClass::Text(col) => {
            let t;
            let s: &str = match v {
                Value::Str(s) => s,
                v => {
                    t = v.to_text(&Sess::default());
                    &t
                }
            };
            escaped(k, &charset::coll_key(s, col));
        }
        KeyClass::Raw => {
            let b = v.bytes(&Sess::default());
            let n = if matches!(v, Value::Blob(_)) { b.len() } else { b.iter().rposition(|&x| x != 0).map_or(0, |p| p + 1) };
            escaped(k, &b[..n]);
        }
        KeyClass::Dt => match v {
            Value::Bool(b) => k.push(*b as u8),
            Value::Date(d) => k.extend_from_slice(&((*d as u32) ^ (1 << 31)).to_be_bytes()),
            Value::Time(t) | Value::TimeTz(t, _) => k.extend_from_slice(&t.to_be_bytes()),
            Value::Ts(d, t) | Value::TsTz(d, t, _) => {
                k.extend_from_slice(&((*d as u32) ^ (1 << 31)).to_be_bytes());
                k.extend_from_slice(&t.to_be_bytes());
            }
            _ => {}
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn key(v: &Value, c: KeyClass) -> Vec<u8> {
        let mut k = vec![];
        push_key(&mut k, v, c);
        k
    }
    #[test]
    fn keys_preserve_order() {
        let ints: Vec<_> = [i128::MIN, -(1 << 70), i64::MIN as i128, -5, 0, 7, i64::MAX as i128, 1 << 80].iter().map(|v| key(&int(*v), KeyClass::Int(0))).collect();
        assert!(ints.windows(2).all(|w| w[0] < w[1]));
        let decs: Vec<_> = ["-Infinity", "-1E10", "-2", "-1.5", "0", "1E-20", "3", "20", "Infinity"].iter().map(|s| key(&Value::Dec(Dec::parse(s).unwrap()), KeyClass::Dec)).collect();
        assert!(decs.windows(2).all(|w| w[0] < w[1]));
        let fl: Vec<_> = [-1e300, -1.0, -0.0, 1e-9, 5.0].iter().map(|f| key(&Value::Double(*f), KeyClass::F64)).collect();
        assert!(fl.windows(2).all(|w| w[0] < w[1]));
    }
    #[test]
    fn casts() {
        let s = Sess::default();
        let c = |v: Value, d: Desc| cast(&v, &d, &s);
        assert_eq!(c(str_val("1.255"), Desc::scaled(Ty::Long, -2)).unwrap(), Value::Int(126, -2));
        assert_eq!(c(Value::Int(-15, -1), Desc::new(Ty::Long)).unwrap(), int(-2));
        assert!(c(str_val("abc"), Desc::new(Ty::Long)).is_err());
        assert!(c(int(40000), Desc::new(Ty::Short)).is_err());
        assert_eq!(c(str_val("ab"), Desc::chars(4, 4)).unwrap(), str_val("ab  "));
        assert!(c(str_val("abcde"), Desc::text(4, 4)).is_err());
        assert_eq!(fmt_scaled(-5, -2), "-0.05");
        assert_eq!(fmt_double(0.1, 16), "0.1000000000000000");
    }
}
