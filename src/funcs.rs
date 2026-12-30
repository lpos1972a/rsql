//! Funções internas escalares.

use crate::charset;
use crate::crypto::{self, rsa};
use crate::datetime as dt;
use crate::decimal::Dec;
use crate::error::*;
use crate::exec::Att;
use crate::lexer::{hex, unhex};
use crate::value::*;
use num_bigint::BigInt;
use sha1::Digest;
use std::collections::HashMap;
use std::sync::OnceLock;

pub struct Cx<'a> {
    pub att: &'a Att,
    pub sess: Sess,
    pub args: &'a [Desc],
    pub desc: &'a Desc,
}

type TyFn = fn(&[Desc]) -> Desc;
type EvalFn = fn(&Cx, &[Value]) -> Res<Value>;

pub struct FuncDef {
    pub name: &'static str,
    pub min: usize,
    pub max: usize,
    /// Determinística: pode ser reaproveitada e comparada estruturalmente.
    pub det: bool,
    /// Qualquer argumento nulo produz nulo.
    pub strict: bool,
    pub ty: TyFn,
    pub eval: EvalFn,
    /// Tipo presumido para argumentos `?`.
    pub hint: Ty,
}
impl std::fmt::Debug for FuncDef {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.name)
    }
}

pub fn lookup(name: &str) -> Option<&'static FuncDef> {
    static M: OnceLock<HashMap<&'static str, &'static FuncDef>> = OnceLock::new();
    M.get_or_init(|| table().iter().map(|f| (f.name, f)).collect()).get(name).copied()
}

const SHORT: Desc = Desc::new(Ty::Short);
const LONG: Desc = Desc::new(Ty::Long);
const INT64: Desc = Desc::new(Ty::Int64);
const DOUBLE: Desc = Desc::new(Ty::Double);

fn t_long(_: &[Desc]) -> Desc {
    LONG
}
fn t_short(_: &[Desc]) -> Desc {
    SHORT
}
fn t_int64(_: &[Desc]) -> Desc {
    INT64
}
fn t_double(_: &[Desc]) -> Desc {
    DOUBLE
}
fn t_math(a: &[Desc]) -> Desc {
    // INT128 e DECFLOAT são calculados em decimal.
    if a.iter().any(|d| d.is_dec() || d.ty == Ty::Int128) { Desc::new(Ty::Dec34) } else { DOUBLE }
}
fn t_first(a: &[Desc]) -> Desc {
    a[0]
}
fn as_varying(d: &Desc) -> Desc {
    match d.ty {
        Ty::Blob(_) => *d,
        _ => Desc { cs: d.cs, coll: d.coll, ..Desc::text(d.text_len(), d.cs) },
    }
}
fn t_varying(a: &[Desc]) -> Desc {
    as_varying(&a[0])
}
fn t_case(a: &[Desc]) -> Desc {
    if a[0].is_text() { a[0] } else { as_varying(&a[0]) }
}
fn t_abs(a: &[Desc]) -> Desc {
    let ty = match a[0].ty {
        Ty::Short => Ty::Long,
        Ty::Long => Ty::Int64,
        Ty::Text(_) | Ty::Varying(_) | Ty::Null => Ty::Double,
        t => t,
    };
    Desc::scaled(ty, a[0].scale)
}
fn t_ceil(a: &[Desc]) -> Desc {
    Desc::new(match a[0].ty {
        Ty::Short => Ty::Long,
        Ty::Long | Ty::Int64 => Ty::Int64,
        Ty::Int128 => Ty::Int128,
        Ty::Dec16 | Ty::Dec34 => Ty::Dec34,
        _ => Ty::Double,
    })
}
fn t_round(a: &[Desc]) -> Desc {
    let mut d = a[0];
    if !d.is_num() {
        return DOUBLE;
    }
    if a.len() == 1 && d.is_exact() {
        d.scale = 0;
    }
    d
}
fn t_int_arg(a: &[Desc]) -> Desc {
    if a.iter().any(|d| d.ty == Ty::Int128) {
        Desc::new(Ty::Int128)
    } else if a.iter().any(|d| d.ty == Ty::Int64) {
        INT64
    } else {
        LONG
    }
}
fn t_mod(a: &[Desc]) -> Desc {
    match a[0].ty {
        t @ (Ty::Short | Ty::Long | Ty::Int64 | Ty::Int128) => Desc { sub: a[0].sub, ..Desc::new(t) },
        _ => INT64,
    }
}
fn t_shift(a: &[Desc]) -> Desc {
    if a[0].ty == Ty::Int128 { a[0] } else { INT64 }
}
fn t_octets(n: u32) -> Desc {
    Desc::text(n, charset::OCTETS)
}
fn t_ascii_out(d: &Desc, n: u32) -> Desc {
    if d.is_blob() { Desc { cs: charset::ASCII, ..Desc::new(Ty::Blob(1)) } } else { Desc::text(n.min(32765), charset::ASCII) }
}
fn t_bin_out(d: &Desc, n: u32) -> Desc {
    if d.is_blob() { Desc::new(Ty::Blob(0)) } else { t_octets(n.clamp(1, 32765)) }
}

fn sql_err(name: &str, f: &str) -> Error {
    gds("expression_eval_err").gds(name).s(f)
}
fn txt(c: &Cx, v: &Value) -> String {
    v.to_text(&c.sess)
}
/// Devolve o texto no tipo declarado (blob ou varying).
fn out(c: &Cx, s: String) -> Res<Value> {
    cast(&str_val(s), c.desc, &c.sess)
}
fn i(v: &Value) -> Res<i64> {
    v.to_i64()
}
fn i128_of(v: &Value) -> Res<i128> {
    match cast(v, &Desc::new(Ty::Int128), &Sess::default())? {
        Value::Int(x, _) => Ok(x),
        _ => Ok(0),
    }
}

macro_rules! float1 {
    ($n:literal, $f:expr) => {
        FuncDef { name: $n, min: 1, max: 1, det: true, strict: true, hint: Ty::Double, ty: t_double, eval: |_, a| {
            let f: fn(f64) -> Option<f64> = $f;
            match f(a[0].to_f64()?) {
                Some(x) if x.is_finite() => Ok(Value::Double(x)),
                _ => Err(sql_err("sysf_argmustbe_range_inc1_1", $n)),
            }
        } }
    };
}
macro_rules! def {
    ($n:literal, $min:literal, $max:literal, $h:expr, $t:expr, $e:expr) => {
        FuncDef { name: $n, min: $min, max: $max, det: true, strict: true, hint: $h, ty: $t, eval: $e }
    };
}

fn log_check(f: &str, x: f64) -> Res<f64> {
    if x <= 0.0 { Err(sql_err("sysf_argmustbe_positive", f)) } else { Ok(x) }
}

/// Logaritmo natural em alta precisão não é necessário: DECFLOAT usa a precisão dupla.
fn from_f(c: &Cx, x: f64) -> Value {
    if c.desc.is_dec() { Value::Dec(Dec::from_f64(x)) } else { Value::Double(x) }
}

fn round_trunc(c: &Cx, a: &[Value], trunc: bool) -> Res<Value> {
    let places = if a.len() > 1 { i(&a[1])? } else { 0 };
    if !(-128..=127).contains(&places) {
        return Err(sql_err("sysf_invalid_scale", if trunc { "TRUNC" } else { "ROUND" }));
    }
    let places = places as i32;
    match &a[0] {
        Value::Int(v, s) => {
            let s = *s as i32;
            let drop = -s - places;
            let r = if drop <= 0 {
                *v
            } else if drop > 38 {
                0
            } else {
                let p = 10i128.pow(drop as u32);
                let (q, r) = (v / p, v % p);
                (q + if !trunc && r.abs() >= p - r.abs() { v.signum() } else { 0 }) * p
            };
            // O valor sai só com as casas pedidas; quem o usa como número volta à escala do tipo.
            let sc = (-places).clamp(s.min(0), 0) as i8;
            match rescale(r, s as i8, sc) {
                Some(r) => check_int(Some(r), &Desc { scale: sc, ..*c.desc }),
                None => Err(overflow()),
            }
        }
        Value::Dec(d) => Ok(Value::Dec(d.round_places(places, trunc))),
        v => {
            let x = v.to_f64()?;
            let p = 10f64.powi(places);
            let y = x * p;
            let r = if trunc { y.trunc() } else { y.round() } / p;
            let sc = places.clamp(0, 18);
            let n = r * 10f64.powi(sc);
            if n.abs() < 9e15 {
                return Ok(Value::Int(n.round() as i128, -sc as i8));
            }
            Ok(Value::Double(if r.is_finite() { r } else { x }))
        }
    }
}

fn crypt(alg: &str, b: &[u8], f: &str) -> Res<Vec<u8>> {
    Ok(match alg {
        "MD5" => md5::Md5::digest(b).to_vec(),
        "SHA1" => sha1::Sha1::digest(b).to_vec(),
        "SHA256" => sha2::Sha256::digest(b).to_vec(),
        "SHA512" => sha2::Sha512::digest(b).to_vec(),
        "SHA3_224" => sha3::Sha3_224::digest(b).to_vec(),
        "SHA3_256" => sha3::Sha3_256::digest(b).to_vec(),
        "SHA3_384" => sha3::Sha3_384::digest(b).to_vec(),
        "SHA3_512" => sha3::Sha3_512::digest(b).to_vec(),
        _ => return Err(sql_err("sysf_invalid_hash_algorithm", alg).s(f)),
    })
}

/// Conteúdo de um argumento de criptografia: texto e blob como estão, e os demais tipos na
/// representação binária do servidor, como faz o Firebird.
fn native(c: &Cx, k: usize, v: &Value) -> Vec<u8> {
    match v {
        Value::Str(_) | Value::Bytes(_) | Value::Blob(_) => raw(c, k, v),
        v => crate::extfile::native(&c.args[k], v),
    }
}
/// Tipo com a mesma possibilidade de nulo de `a`.
fn nullable_as(t: Desc, a: &Desc) -> Desc {
    Desc { nullable: a.nullable, ..t }
}
fn t_crypt(a: &[Desc]) -> Desc {
    let n = match a[0].ty {
        _ if a[0].is_text() => a[0].byte_len(),
        Ty::Int128 => 47 + (a[0].scale != 0) as u32,
        Ty::Timestamp => 25,
        Ty::TimestampTz => 58,
        _ => a[0].text_len(),
    };
    nullable_as(if a[0].is_blob() { Desc::new(Ty::Blob(0)) } else { t_octets(n.min(32765)) }, &a[0])
}
fn t_rsa(a: &[Desc]) -> Desc {
    nullable_as(t_octets(256), &a[0])
}
/// Erro da biblioteca de criptografia, com a etapa em que ocorreu.
fn tom(e: &str, stage: &str) -> Error {
    gds("tom_error").s(e).gds(stage)
}
fn null_arg(what: &str) -> Error {
    gds("sysf_invalid_null_empty").s(what)
}
fn out_of_range() -> Error {
    gds("arith_except").gds("numeric_out_of_range")
}

/// ENCRYPT e DECRYPT. A ordem dos testes é a do Firebird, que decide qual erro aparece.
fn cipher(c: &Cx, a: &[Value], enc: bool) -> Res<Value> {
    let (alg, mode, order) = (txt(c, &a[1]), txt(c, &a[2]), txt(c, &a[5]));
    let block = crypto::block_size(&alg);
    if block.is_none() && !matches!(&*alg, "RC4" | "CHACHA20" | "SOBER128") {
        return Err(gds("tom_algorithm").s(alg));
    }
    let m = match (block, &*mode) {
        (Some(_), "") => return Err(gds("tom_mode_miss")),
        (Some(_), x) => Some(crypto::Mode::parse(x).ok_or_else(|| gds("tom_mode_bad"))?),
        (None, "") => None,
        (None, _) => return Err(gds("tom_no_mode")),
    };
    let bytes = |k: usize| if a[k].is_null() { vec![] } else { native(c, k, &a[k]) };
    let (key, iv) = (bytes(3), bytes(4));
    if key.is_empty() {
        return Err(null_arg("crypt key"));
    }
    let uses_iv = alg != "RC4" && m != Some(crypto::Mode::Ecb);
    if uses_iv && iv.is_empty() {
        return Err(gds("tom_iv_miss"));
    }
    if !uses_iv && !iv.is_empty() {
        return Err(gds("tom_no_iv"));
    }
    if !order.is_empty() && m != Some(crypto::Mode::Ctr) {
        return Err(gds("tom_no_ctrtype").s(if m.is_some() { mode } else { alg }));
    }
    let mut ctr = 0;
    if !a[6].is_null() {
        ctr = i(&a[6])?;
        if m == Some(crypto::Mode::Ctr) {
            // O limite é o tamanho da chave, não o do bloco, como no Firebird.
            if ctr < 0 || ctr as u64 > key.len() as u64 {
                return Err(gds("tom_ctr_big").s(ctr.to_string()).s(key.len().to_string()));
            }
        } else if m.is_some() {
            return Err(gds("tom_no_ctr").s("mode").s(mode));
        } else if alg != "CHACHA20" {
            return Err(gds("tom_no_ctr").s("cipher").s(alg));
        }
    }
    if a[0].is_null() {
        return Ok(Value::Null);
    }
    let data = native(c, 0, &a[0]);
    let done = |b: Vec<u8>| cast(&Value::Bytes(b.into()), c.desc, &c.sess);
    let bad_len = |min: &str| gds("tom_key_length").s(key.len().to_string()).s(min);
    let iv_len = iv.len().to_string();
    match (&*alg, block, m) {
        (_, Some(n), Some(m)) => {
            if uses_iv && iv.len() != n {
                return Err(gds("tom_iv_length").s(iv_len).s(n.to_string()));
            }
            let ctr = crypto::Counter { little: order == "CTR_LITTLE_ENDIAN", len: ctr as usize };
            let x = crypto::Cipher::new(&alg, m, &key, &iv, ctr).map_err(|e| tom(e, "tom_init_mode").s(&*mode))?;
            done(if enc { x.encrypt(data).map_err(|e| tom(e, "tom_crypt_mode").s(&*mode)) } else { x.decrypt(data).map_err(|e| tom(e, "tom_decrypt_mode").s(&*mode)) }?)
        }
        ("RC4", ..) => {
            if key.len() < 5 {
                return Err(bad_len("4"));
            }
            done(crypto::rc4(&key, data))
        }
        ("CHACHA20", ..) => {
            if !matches!(key.len(), 16 | 32) {
                return Err(gds("tom_chacha_key").s(key.len().to_string()));
            }
            if !matches!(iv.len(), 8 | 12) {
                return Err(gds("tom_setup_chacha").s(iv_len));
            }
            let stage = if enc { "tom_crypt_cip" } else { "tom_decrypt_cip" };
            done(crypto::chacha20(&key, &iv, ctr as u64, data).map_err(|e| tom(e, stage).s("CHACHA#20"))?)
        }
        _ => {
            if key.len() < 4 {
                return Err(bad_len("3"));
            }
            let stage = |e| if e == crypto::SoberErr::Key { "tom_init_cip" } else { "tom_setup_cip" };
            done(crypto::sober128(&key, &iv, data).map_err(|e| tom(crypto::err::KEY, stage(e)).s("SOBER-128"))?)
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Rsa {
    Encrypt,
    Decrypt,
    Sign,
    Verify,
}
fn rsa_key(c: &Cx, k: usize, v: &Value, what: &str) -> Res<rsa::Key> {
    let b = if v.is_null() { vec![] } else { native(c, k, v) };
    if b.is_empty() {
        return Err(null_arg(what));
    }
    rsa::Key::import(&b).map_err(|e| tom(e, "tom_rsa_import"))
}
fn rsa_op(c: &Cx, a: &[Value], op: Rsa) -> Res<Value> {
    let h = txt(c, &a[3]);
    let h = rsa::Hash::parse(&h).ok_or_else(|| gds("tom_hash_bad").s(h))?;
    let pad = if txt(c, &a[4]).is_empty() { rsa::Padding::V2 } else { rsa::Padding::V15 };
    let bytes = |k: usize| if a[k].is_null() { vec![] } else { native(c, k, &a[k]) };
    let data = bytes(0);
    if data.is_empty() {
        return Ok(Value::Null);
    }
    let sig = if op == Rsa::Verify { bytes(5) } else { vec![] };
    if op == Rsa::Verify && sig.is_empty() {
        return Ok(Value::Bool(false));
    }
    let key = rsa_key(c, 1, &a[1], match op {
        Rsa::Sign => "private key",
        Rsa::Verify => "public key",
        _ => "crypt key",
    })?;
    let label = if matches!(op, Rsa::Encrypt | Rsa::Decrypt) { bytes(2) } else { vec![] };
    let bytes = |b: Vec<u8>| Ok(Value::Bytes(b.into()));
    if matches!(op, Rsa::Encrypt | Rsa::Decrypt) {
        return bytes(if op == Rsa::Encrypt {
            key.encrypt(&data, &label, h, pad).map_err(|e| tom(e, "tom_crypt_cip").s("RSA"))?
        } else {
            key.decrypt(&data, &label, h, pad).map_err(|e| tom(e, "tom_decrypt_cip").s("RSA"))?
        });
    }
    let mut salt = 8;
    if !a[2].is_null() {
        salt = i(&a[2])?;
        if salt < 0 || salt > key.size() as i64 - h.size() as i64 - 2 {
            return Err(out_of_range());
        }
    }
    if op == Rsa::Sign {
        return bytes(key.sign(&data, h, salt as usize, pad).map_err(|e| tom(e, "tom_rsa_sign"))?);
    }
    Ok(Value::Bool(key.verify(&data, &sig, h, salt as usize, pad)))
}

fn raw(c: &Cx, k: usize, v: &Value) -> Vec<u8> {
    match v {
        Value::Str(s) => charset::encode(c.args[k].cs, s).unwrap_or_else(|| s.as_bytes().to_vec()),
        v => v.bytes(&c.sess),
    }
}

/// Partes de data para EXTRACT.
pub fn extract(part: &str, v: &Value, s: &Sess) -> Res<Value> {
    let bad = || gds("extract_input_mismatch");
    let (d, t, z): (Option<i32>, Option<u32>, Option<i32>) = match v {
        Value::Date(d) => (Some(*d), None, None),
        Value::Time(t) => (None, Some(*t), None),
        Value::Ts(d, t) => (Some(*d), Some(*t), None),
        Value::TimeTz(t, z) => (None, Some(dt::time_to_local(*t, *z)), Some(dt::offset_utc(dt::TIME_BASE, *t, *z))),
        Value::TsTz(d, t, z) => {
            let (a, b) = dt::utc_to_local(*d, *t, *z);
            (Some(a), Some(b), Some(dt::offset_utc(*d, *t, *z)))
        }
        _ => return Err(conv_err(&v.to_text(s))),
    };
    let dd = || d.ok_or_else(bad);
    let tt = || t.ok_or_else(bad);
    Ok(match part {
        "YEAR" => int(dt::ymd(dd()?).0),
        "MONTH" => int(dt::ymd(dd()?).1),
        "DAY" => int(dt::ymd(dd()?).2),
        "QUARTER" => int((dt::ymd(dd()?).1 - 1) / 3 + 1),
        // 1858-11-17 foi quarta-feira; domingo = 0.
        "WEEKDAY" => int((dd()? + 3).rem_euclid(7)),
        "YEARDAY" => {
            let d = dd()?;
            int(d - dt::date_from_ymd(dt::ymd(d).0, 1, 1).unwrap_or(d))
        }
        "WEEK" => {
            use chrono::Datelike;
            int(dt::to_naive(dd()?).iso_week().week())
        }
        "HOUR" => int(tt()? / 36_000_000),
        "MINUTE" => int(tt()? / 600_000 % 60),
        "SECOND" => Value::Int((tt()? % 600_000) as i128, -4),
        "MILLISECOND" => Value::Int((tt()? % 10_000) as i128, -1),
        "TIMEZONE_HOUR" => int(z.ok_or_else(bad)? / 60),
        "TIMEZONE_MINUTE" => int(z.ok_or_else(bad)? % 60),
        "TIMEZONE_NAME" => match v {
            Value::TimeTz(_, z) | Value::TsTz(_, _, z) => str_val(dt::zone_name(*z)),
            _ => return Err(bad()),
        },
        _ => return Err(bad()),
    })
}
pub fn extract_desc(part: &str) -> Desc {
    match part {
        "SECOND" => Desc::scaled(Ty::Long, -4),
        "MILLISECOND" => Desc::scaled(Ty::Long, -1),
        "TIMEZONE_NAME" => Desc::text(63, charset::ASCII),
        _ => SHORT,
    }
}

fn dateadd(c: &Cx, a: &[Value]) -> Res<Value> {
    let part = txt(c, &a[0]);
    let bad = || gds("expression_eval_err").gds("sysf_invalid_addpart_dtime").s(&part).s("DATEADD");
    let range = || gds("date_range_exceeded");
    let months = match part.as_str() {
        "YEAR" => 12,
        "MONTH" => 1,
        "QUARTER" => return Err(bad()),
        _ => 0,
    };
    // Segundos e milissegundos aceitam fração.
    let unit: i64 = match part.as_str() {
        "WEEK" => dt::DAY * 7,
        "DAY" => dt::DAY,
        "HOUR" => 36_000_000,
        "MINUTE" => 600_000,
        "SECOND" => 10_000,
        "MILLISECOND" => 10,
        _ => 0,
    };
    let delta = || -> Res<i64> {
        let v = match &a[1] {
            Value::Int(v, s) if unit <= 10_000 => rescale(v * unit as i128, *s, 0),
            v if unit <= 10_000 => Some((v.to_f64()? * unit as f64).round() as i128),
            v => Some(i(v)? as i128 * unit as i128),
        };
        v.and_then(|v| i64::try_from(v).ok()).ok_or_else(range)
    };
    let shift_date = |d: i32| -> Res<i32> {
        if months > 0 {
            return dt::add_months(d, i(&a[1])?.checked_mul(months).ok_or_else(range)?).ok_or_else(range);
        }
        let r = d as i64 + delta()? / dt::DAY;
        if dt::valid_date(r) { Ok(r as i32) } else { Err(range()) }
    };
    let shift = |d: i32, t: u32| -> Res<(i32, u32)> {
        if months > 0 {
            return Ok((shift_date(d)?, t));
        }
        let (d, t) = dt::split(dt::join(d, t).checked_add(delta()?).ok_or_else(range)?);
        if dt::valid_date(d as i64) { Ok((d, t)) } else { Err(range()) }
    };
    let time_only = || -> Res<i64> {
        if months > 0 || unit >= dt::DAY {
            return Err(gds("expression_eval_err").gds("sysf_invalid_addpart_time").s("DATEADD"));
        }
        delta()
    };
    Ok(match &a[2] {
        Value::Date(d) => Value::Date(shift_date(*d)?),
        Value::Time(t) => Value::Time((*t as i64 + time_only()?).rem_euclid(dt::DAY) as u32),
        Value::TimeTz(t, z) => Value::TimeTz((*t as i64 + time_only()?).rem_euclid(dt::DAY) as u32, *z),
        Value::Ts(d, t) => {
            let (d, t) = shift(*d, *t)?;
            Value::Ts(d, t)
        }
        Value::TsTz(d, t, z) => {
            let (d, t) = if months > 0 {
                let (d, t) = dt::utc_to_local(*d, *t, *z);
                dt::local_to_utc(shift_date(d)?, t, *z)
            } else {
                shift(*d, *t)?
            };
            Value::TsTz(d, t, *z)
        }
        v => {
            let v = cast(v, &Desc::new(Ty::Timestamp), &c.sess)?;
            return dateadd(c, &[a[0].clone(), a[1].clone(), v]);
        }
    })
}

fn datediff(c: &Cx, a: &[Value]) -> Res<Value> {
    let part = txt(c, &a[0]);
    let base = dt::TIME_BASE;
    let get = |v: &Value| -> Res<(i32, u32)> {
        Ok(match v {
            Value::Date(d) => (*d, 0),
            Value::Time(t) | Value::TimeTz(t, _) => (base, *t),
            Value::Ts(d, t) | Value::TsTz(d, t, _) => (*d, *t),
            v => match cast(v, &Desc::new(Ty::Timestamp), &c.sess)? {
                Value::Ts(d, t) => (d, t),
                _ => (base, 0),
            },
        })
    };
    let ((d1, t1), (d2, t2)) = (get(&a[1])?, get(&a[2])?);
    let ((y1, m1, _), (y2, m2, _)) = (dt::ymd(d1), dt::ymd(d2));
    let months = (y2 as i64 * 12 + m2 as i64) - (y1 as i64 * 12 + m1 as i64);
    let unit = |u: i64| dt::join(d2, t2).div_euclid(u) - dt::join(d1, t1).div_euclid(u);
    Ok(match part.as_str() {
        "YEAR" => int(y2 - y1),
        "QUARTER" => int((y2 * 4 + (m2 as i32 - 1) / 3) - (y1 * 4 + (m1 as i32 - 1) / 3)),
        "MONTH" => int(months),
        "WEEK" => int((d2 - d1) / 7),
        "DAY" => int(d2 - d1),
        "HOUR" => int(unit(36_000_000)),
        "MINUTE" => int(unit(600_000)),
        "SECOND" => int(unit(10_000)),
        "MILLISECOND" => Value::Int((dt::join(d2, t2) - dt::join(d1, t1)) as i128, -1),
        _ => return Err(gds("expression_eval_err").gds("sysf_invalid_diffpart").s(&part).s("DATEDIFF")),
    })
}

fn first_last_day(c: &Cx, a: &[Value], last: bool) -> Res<Value> {
    let part = txt(c, &a[0]);
    let f = if last { "LAST_DAY" } else { "FIRST_DAY" };
    let go = |d: i32| -> Res<i32> {
        let (y, m, _) = dt::ymd(d);
        let mk = |y, m, dd| dt::date_from_ymd(y, m, dd).ok_or_else(|| gds("date_range_exceeded"));
        Ok(match (part.as_str(), last) {
            ("YEAR", false) => mk(y, 1, 1)?,
            ("YEAR", true) => mk(y, 12, 31)?,
            ("QUARTER", false) => mk(y, (m - 1) / 3 * 3 + 1, 1)?,
            ("QUARTER", true) => {
                let q = (m - 1) / 3 * 3 + 3;
                mk(y, q, dt::days_in_month(y, q))?
            }
            ("MONTH", false) => mk(y, m, 1)?,
            ("MONTH", true) => mk(y, m, dt::days_in_month(y, m))?,
            ("WEEK", l) => d - (d + 3).rem_euclid(7) + if l { 6 } else { 0 },
            _ => return Err(gds("expression_eval_err").gds("sysf_invalid_first_last_part").s(&part).s(f)),
        })
    };
    Ok(match &a[1] {
        Value::Date(d) => Value::Date(go(*d)?),
        Value::Ts(d, t) => Value::Ts(go(*d)?, *t),
        Value::TsTz(d, t, z) => {
            let (d, t) = dt::utc_to_local(*d, *t, *z);
            let (d, t) = dt::local_to_utc(go(d)?, t, *z);
            Value::TsTz(d, t, *z)
        }
        v => return Err(conv_err(&txt(c, v))),
    })
}

fn substring(c: &Cx, a: &[Value]) -> Res<Value> {
    let from = i(&a[1])?;
    let len = if a.len() > 2 { i(&a[2])? } else { i64::MAX / 4 };
    if len < 0 {
        return Err(gds("expression_eval_err").gds("bad_substring_length").n(len as i32));
    }
    // A posição inicial antes do texto consome parte do comprimento.
    let end = (from.saturating_add(len) - 1).max(0);
    let start = (from - 1).max(0);
    let n = (end - start).max(0) as usize;
    if let Value::Blob(b) = &a[0] {
        if b.sub != 1 {
            let s = (start as usize).min(b.len());
            return Ok(Value::Blob(Blob::make(b.sub, b.cs, b.data()?[s..s.saturating_add(n).min(b.len())].to_vec())));
        }
    }
    let s = txt(c, &a[0]);
    if s.is_ascii() {
        let st = (start as usize).min(s.len());
        return out(c, s[st..st.saturating_add(n).min(s.len())].to_string());
    }
    out(c, s.chars().skip(start as usize).take(n).collect())
}

fn trim(c: &Cx, a: &[Value]) -> Res<Value> {
    let side = txt(c, &a[0]);
    let s = txt(c, &a[1]);
    let w = if a.len() > 2 { txt(c, &a[2]) } else if c.args[1].cs == charset::OCTETS { "\0".into() } else { " ".into() };
    let mut r = s.as_str();
    if !w.is_empty() {
        while side != "TRAILING" && r.starts_with(&w) {
            r = &r[w.len()..];
        }
        while side != "LEADING" && r.ends_with(&w) {
            r = &r[..r.len() - w.len()];
        }
    }
    out(c, r.to_string())
}

/// Sem charset definido, só as letras ASCII têm maiúsculas e minúsculas.
fn case(c: &Cx, v: &Value, up: bool) -> String {
    let s = txt(c, v);
    match (c.args[0].cs <= 1, up) {
        (true, true) => s.to_ascii_uppercase(),
        (true, false) => s.to_ascii_lowercase(),
        (_, true) => s.to_uppercase(),
        _ => s.to_lowercase(),
    }
}
/// DECFLOAT(34) se algum argumento pedir mais que 16 dígitos.
fn dec_of(a: &[Desc]) -> Desc {
    let wide = a.iter().any(|d| d.ty == Ty::Dec34 || d.ty == Ty::Int128);
    Desc::new(if wide { Ty::Dec34 } else { Ty::Dec16 })
}

fn pad(c: &Cx, a: &[Value], left: bool) -> Res<Value> {
    let s = txt(c, &a[0]);
    let n = i(&a[1])?;
    if n < 0 {
        return Err(sql_err("sysf_argnmustbe_nonneg", if left { "LPAD" } else { "RPAD" }));
    }
    let n = n as usize;
    let p = if a.len() > 2 { txt(c, &a[2]) } else { " ".into() };
    let len = s.chars().count();
    if len >= n {
        return out(c, s.chars().take(n).collect());
    }
    if p.is_empty() {
        return out(c, s);
    }
    let f: String = p.chars().cycle().take(n - len).collect();
    out(c, if left { f + &s } else { s + &f })
}

fn position(c: &Cx, a: &[Value]) -> Res<Value> {
    let col = c.args[1].coll;
    let n = charset::fold(&txt(c, &a[0]), col);
    let h: Vec<char> = charset::fold(&txt(c, &a[1]), col).chars().collect();
    let st = if a.len() > 2 { i(&a[2])? } else { 1 };
    if st < 1 {
        return Err(sql_err("sysf_argnmustbe_positive", "POSITION").n(3));
    }
    let n: Vec<char> = n.chars().collect();
    let st = st as usize - 1;
    if n.is_empty() {
        return Ok(int(if st <= h.len() { st as i64 + 1 } else { 0 }));
    }
    if st >= h.len() {
        return Ok(int(0));
    }
    Ok(int(h[st..].windows(n.len()).position(|w| w == &n[..]).map_or(0, |p| (p + st + 1) as i64)))
}

fn overlay(c: &Cx, a: &[Value]) -> Res<Value> {
    let s: Vec<char> = txt(c, &a[0]).chars().collect();
    let p: Vec<char> = txt(c, &a[1]).chars().collect();
    let from = i(&a[2])?;
    let n = if a.len() > 3 { i(&a[3])? } else { p.len() as i64 };
    if from < 1 || n < 0 {
        return Err(sql_err("sysf_argnmustbe_positive", "OVERLAY"));
    }
    let f = (from as usize - 1).min(s.len());
    let e = f.saturating_add(n as usize).min(s.len());
    out(c, s[..f].iter().chain(&p).chain(&s[e..]).collect())
}

fn to_uuid(c: &Cx, a: &[Value]) -> Res<Value> {
    let s = txt(c, &a[0]);
    let s = s.trim_end();
    let ok = s.len() == 36 && [8, 13, 18, 23].iter().all(|&p| s.as_bytes()[p] == b'-');
    if !ok {
        return Err(gds("expression_eval_err").gds("sysf_argviolates_uuidlen").n(36).s("CHAR_TO_UUID"));
    }
    unhex(&s.replace('-', "")).map(|b| Value::Bytes(b.into())).ok_or_else(|| conv_err(s))
}

fn int_bin(a: &[Value], f: fn(i128, i128) -> i128) -> Res<Value> {
    let mut r = i128_of(&a[0])?;
    for v in &a[1..] {
        r = f(r, i128_of(v)?);
    }
    Ok(int(r))
}

fn dec(v: &Value) -> Res<Dec> {
    v.to_dec()
}

/// HASH(): algoritmo PJW de 64 bits.
pub fn pjw(b: &[u8]) -> i64 {
    let mut h: i64 = 0;
    for &x in b {
        h = (h << 4).wrapping_add(x as i64);
        let n = h & (0xF000_0000_0000_0000u64 as i64);
        if n != 0 {
            // Como no Firebird, o deslocamento leva o sinal.
            h ^= n >> 56;
        }
        h &= !n;
    }
    h
}

#[allow(clippy::too_many_lines)]
fn table() -> &'static [FuncDef] {
    static T: OnceLock<Vec<FuncDef>> = OnceLock::new();
    T.get_or_init(|| {
        const D: Ty = Ty::Double;
        const V: Ty = Ty::Varying(255);
        const B: Ty = Ty::Varying(64);
        const L: Ty = Ty::Long;
        vec![
            // ---- matemáticas ----
            def!("ABS", 1, 1, D, t_abs, |c, a| match &a[0] {
                Value::Int(v, _) => check_int(Some(v.abs()), c.desc),
                Value::Dec(d) => Ok(Value::Dec(if d.is_neg() { d.neg() } else { *d })),
                v => Ok(Value::Double(v.to_f64()?.abs())),
            }),
            def!("SIGN", 1, 1, D, t_short, |_, a| Ok(int(match &a[0] {
                Value::Int(v, _) => v.signum() as i32,
                Value::Dec(d) => if d.is_zero() { 0 } else if d.is_neg() { -1 } else { 1 },
                v => {
                    let f = v.to_f64()?;
                    if f > 0.0 { 1 } else if f < 0.0 { -1 } else { 0 }
                }
            }))),
            def!("CEIL", 1, 1, D, t_ceil, |_, a| Ok(match &a[0] {
                Value::Int(v, s) => { let p = 10i128.pow(-*s as u32); int(v.div_euclid(p) + (v.rem_euclid(p) != 0) as i128) }
                Value::Dec(d) => Value::Dec(d.floor(true)),
                v => Value::Double(v.to_f64()?.ceil()),
            })),
            def!("FLOOR", 1, 1, D, t_ceil, |_, a| Ok(match &a[0] {
                Value::Int(v, s) => int(v.div_euclid(10i128.pow(-*s as u32))),
                Value::Dec(d) => Value::Dec(d.floor(false)),
                v => Value::Double(v.to_f64()?.floor()),
            })),
            def!("ROUND", 1, 2, D, t_round, |c, a| round_trunc(c, a, false)),
            def!("TRUNC", 1, 2, D, |a| { let d = t_round(a); if d.ty == Ty::Float { DOUBLE } else { d } }, |c, a| round_trunc(c, a, true)),
            def!("MOD", 2, 2, L, t_mod, |c, a| {
                let (x, y) = (i128_of(&a[0])?, i128_of(&a[1])?);
                if y == 0 { return Err(div_zero(false)); }
                check_int(Some(x % y), c.desc)
            }),
            def!("SQRT", 1, 1, D, t_math, |c, a| {
                let neg = || sql_err("sysf_argmustbe_nonneg", "SQRT");
                if c.desc.is_dec() { return Ok(Value::Dec(dec(&a[0])?.sqrt().ok_or_else(neg)?)); }
                let x = a[0].to_f64()?;
                if x < 0.0 { Err(neg()) } else { Ok(Value::Double(x.sqrt())) }
            }),
            def!("EXP", 1, 1, D, t_math, |c, a| {
                let x = a[0].to_f64()?.exp();
                if x.is_infinite() { return Err(gds("arith_except").gds("exception_float_overflow")); }
                Ok(from_f(c, x))
            }),
            def!("LN", 1, 1, D, t_math, |c, a| Ok(from_f(c, log_check("LN", a[0].to_f64()?)?.ln()))),
            def!("LOG10", 1, 1, D, t_math, |c, a| Ok(from_f(c, log_check("LOG10", a[0].to_f64()?)?.log10()))),
            def!("LOG", 2, 2, D, t_math, |c, a| {
                let (b, x) = (log_check("LOG", a[0].to_f64()?)?, log_check("LOG", a[1].to_f64()?)?);
                Ok(from_f(c, x.ln() / b.ln()))
            }),
            def!("POWER", 2, 2, D, t_math, |c, a| {
                if let (true, Value::Int(n, 0)) = (c.desc.is_dec(), &a[1]) {
                    // Expoente inteiro: multiplicações sucessivas em decimal.
                    if n.abs() <= 10_000 {
                        let (mut r, mut b, mut n2) = (Dec::Num(1, 0), dec(&a[0])?, n.unsigned_abs());
                        while n2 > 0 {
                            if n2 & 1 == 1 { r = r.mul(b, 34); }
                            b = b.mul(b, 34);
                            n2 >>= 1;
                        }
                        if *n < 0 { r = Dec::Num(1, 0).div(r, 34).ok_or_else(|| sql_err("sysf_invalid_zeropowneg", "POWER"))?; }
                        return Ok(Value::Dec(r));
                    }
                }
                let (x, y) = (a[0].to_f64()?, a[1].to_f64()?);
                if x == 0.0 && y < 0.0 { return Err(sql_err("sysf_invalid_zeropowneg", "POWER")); }
                if x < 0.0 && y.fract() != 0.0 { return Err(sql_err("sysf_invalid_negpowfp", "POWER")); }
                let r = x.powf(y);
                if r.is_infinite() { return Err(gds("arith_except").gds("exception_float_overflow")); }
                Ok(from_f(c, r))
            }),
            float1!("SIN", |x| Some(x.sin())),
            float1!("COS", |x| Some(x.cos())),
            float1!("TAN", |x| Some(x.tan())),
            float1!("COT", |x| Some(1.0 / x.tan())),
            float1!("ASIN", |x| Some(x.asin())),
            float1!("ACOS", |x| Some(x.acos())),
            float1!("ATAN", |x| Some(x.atan())),
            float1!("SINH", |x| Some(x.sinh())),
            float1!("COSH", |x| Some(x.cosh())),
            float1!("TANH", |x| Some(x.tanh())),
            float1!("ASINH", |x| Some(x.asinh())),
            float1!("ACOSH", |x| Some(x.acosh())),
            float1!("ATANH", |x| Some(x.atanh())),
            def!("ATAN2", 2, 2, D, t_double, |_, a| Ok(Value::Double(a[0].to_f64()?.atan2(a[1].to_f64()?)))),
            def!("PI", 0, 0, D, |_| DOUBLE.not_null(), |_, _| Ok(Value::Double(std::f64::consts::PI))),
            FuncDef { det: false, ..def!("RAND", 0, 0, D, |_| DOUBLE.not_null(), |_, _| {
                let mut b = [0u8; 8];
                let _ = getrandom::fill(&mut b);
                Ok(Value::Double((u64::from_le_bytes(b) >> 11) as f64 / (1u64 << 53) as f64))
            }) },
            def!("BIN_AND", 2, 255, L, t_int_arg, |_, a| int_bin(a, |x, y| x & y)),
            def!("BIN_OR", 2, 255, L, t_int_arg, |_, a| int_bin(a, |x, y| x | y)),
            def!("BIN_XOR", 2, 255, L, t_int_arg, |_, a| int_bin(a, |x, y| x ^ y)),
            def!("BIN_NOT", 1, 1, L, t_int_arg, |_, a| Ok(int(!i128_of(&a[0])?))),
            def!("BIN_SHL", 2, 2, L, t_shift, |c, a| {
                let n = i(&a[1])?;
                if n < 0 { return Err(sql_err("sysf_argmustbe_nonneg", "BIN_SHL")); }
                let x = i128_of(&a[0])?;
                Ok(int(if c.desc.ty == Ty::Int64 { (x as i64).checked_shl(n as u32).unwrap_or(0) as i128 } else { x.checked_shl(n as u32).unwrap_or(0) }))
            }),
            def!("BIN_SHR", 2, 2, L, t_shift, |_, a| {
                let n = i(&a[1])?;
                if n < 0 { return Err(sql_err("sysf_argmustbe_nonneg", "BIN_SHR")); }
                Ok(int(i128_of(&a[0])? >> n.min(127)))
            }),
            def!("NORMALIZE_DECFLOAT", 1, 1, Ty::Dec34, |a| dec_of(&a[..1]), |_, a| Ok(Value::Dec(dec(&a[0])?.normalize()))),
            def!("COMPARE_DECFLOAT", 2, 2, Ty::Dec34, t_short, |_, a| {
                let (x, y) = (dec(&a[0])?, dec(&a[1])?);
                Ok(int(if x == Dec::NaN || y == Dec::NaN { 3 } else { match x.cmp(y) { std::cmp::Ordering::Equal => 0, std::cmp::Ordering::Less => 1, _ => 2 } }))
            }),
            def!("TOTALORDER", 2, 2, Ty::Dec34, t_short, |_, a| {
                let (x, y) = (dec(&a[0])?, dec(&a[1])?);
                Ok(int(match x.cmp(y) {
                    std::cmp::Ordering::Less => -1,
                    std::cmp::Ordering::Greater => 1,
                    // Mesmo valor: o menor expoente vem antes entre positivos.
                    _ => match (x, y) { (Dec::Num(c, e), Dec::Num(_, f)) => (e - f).signum() * if c < 0 { -1 } else { 1 }, _ => 0 },
                }))
            }),
            def!("QUANTIZE", 2, 2, Ty::Dec34, dec_of, |_, a| {
                Ok(Value::Dec(match (dec(&a[0])?, dec(&a[1])?) {
                    (Dec::Num(c, e), Dec::Num(_, f)) if e >= f => {
                        let r = BigInt::from(c) * crate::decimal::pow10((e - f) as u32);
                        if r.to_string().trim_start_matches('-').len() > 34 { return Err(gds("arith_except").gds("decfloat_invalid_operation")); }
                        Dec::from_big(r, f, 34)
                    }
                    (d @ Dec::Num(..), Dec::Num(_, f)) => d.round_places(-f, false),
                    (d, _) => d,
                }))
            }),
            // ---- texto ----
            def!("UPPER", 1, 1, V, t_case, |c, a| out(c, case(c, &a[0], true))),
            def!("LOWER", 1, 1, V, t_case, |c, a| out(c, case(c, &a[0], false))),
            def!("CHAR_LENGTH", 1, 1, V, |a| if a[0].is_blob() { INT64 } else { LONG }, |c, a| Ok(int(match &a[0] { Value::Bytes(b) => b.len(), v => txt(c, v).chars().count() } as i64))),
            def!("OCTET_LENGTH", 1, 1, V, |a| if a[0].is_blob() { INT64 } else { LONG }, |c, a| Ok(int(raw(c, 0, &a[0]).len() as i64))),
            def!("BIT_LENGTH", 1, 1, V, t_long, |c, a| Ok(int(raw(c, 0, &a[0]).len() as i64 * 8))),
            def!("SUBSTRING", 2, 3, L, |a| {
                let mut d = as_varying(&a[0]);
                if let Ty::Varying(_) = d.ty { d.nullable = true; }
                d
            }, substring),
            def!("SUBSTRING_SIMILAR", 3, 3, V, t_varying, |c, a| {
                let e = txt(c, &a[2]);
                match crate::pattern::substring(&txt(c, &a[0]), &txt(c, &a[1]), e.chars().next().unwrap_or('\\'))? {
                    Some(s) => out(c, s),
                    None => Ok(Value::Null),
                }
            }),
            def!("TRIM", 2, 3, V, |a| as_varying(&a[1]), trim),
            def!("LEFT", 2, 2, L, t_varying, |c, a| {
                let n = i(&a[1])?;
                if n < 0 { return Err(sql_err("sysf_argnmustbe_nonneg", "LEFT").n(2)); }
                out(c, txt(c, &a[0]).chars().take(n as usize).collect())
            }),
            def!("RIGHT", 2, 2, L, t_varying, |c, a| {
                let n = i(&a[1])?;
                if n < 0 { return Err(sql_err("sysf_argnmustbe_nonneg", "RIGHT").n(2)); }
                let s: Vec<char> = txt(c, &a[0]).chars().collect();
                out(c, s[s.len().saturating_sub(n as usize)..].iter().collect())
            }),
            def!("LPAD", 2, 3, L, t_varying, |c, a| pad(c, a, true)),
            def!("RPAD", 2, 3, L, t_varying, |c, a| pad(c, a, false)),
            def!("REPLACE", 3, 3, V, |a| {
                let d = as_varying(&a[0]);
                match d.ty {
                    Ty::Varying(n) => {
                        let (f, t) = (a[1].text_len().max(1), a[2].text_len());
                        let m = if t > f { n / f * t + n % f } else { n };
                        Desc { ty: Ty::Varying(m.min(32765 / charset::bpc(d.cs)).max(n)), ..d }
                    }
                    _ => d,
                }
            }, |c, a| {
                let (s, f, t) = (txt(c, &a[0]), txt(c, &a[1]), txt(c, &a[2]));
                if f.is_empty() { return out(c, s); }
                let col = c.args[0].coll;
                if !col.ci && !col.ai { return out(c, s.replace(&f, &t)); }
                // Busca insensível, caractere a caractere.
                let fs: Vec<char> = f.chars().collect();
                let sc: Vec<char> = s.chars().collect();
                let ff = charset::fold(&f, col);
                let (mut o, mut k) = (String::new(), 0);
                while k < sc.len() {
                    let w: String = sc[k..].iter().take(fs.len()).collect();
                    if charset::fold(&w, col) == ff { o.push_str(&t); k += fs.len(); } else { o.push(sc[k]); k += 1; }
                }
                out(c, o)
            }),
            def!("REVERSE", 1, 1, V, t_varying, |c, a| out(c, txt(c, &a[0]).chars().rev().collect())),
            def!("OVERLAY", 3, 4, V, |a| {
                let d = as_varying(&a[0]);
                match d.ty { Ty::Varying(n) => Desc { ty: Ty::Varying((n + a[1].text_len()).min(32765)), ..d }, _ => d }
            }, overlay),
            def!("POSITION", 2, 3, V, t_long, position),
            def!("ASCII_CHAR", 1, 1, L, |_| Desc::chars(1, 0), |_, a| {
                let n = i(&a[0])?;
                u8::try_from(n).map(|b| str_val((b as char).to_string())).map_err(|_| overflow())
            }),
            def!("ASCII_VAL", 1, 1, V, t_short, |c, a| {
                let b = raw(c, 0, &a[0]);
                Ok(int(b.first().copied().unwrap_or(0) as i64))
            }),
            def!("UNICODE_CHAR", 1, 1, L, |_| Desc::chars(1, charset::UTF8), |_, a| {
                char::from_u32(i(&a[0])?.max(-1) as u32).map(|c| str_val(c.to_string())).ok_or_else(|| gds("arith_except").gds("transliteration_failed"))
            }),
            def!("UNICODE_VAL", 1, 1, V, t_long, |c, a| {
                let s = txt(c, &a[0]);
                // Em NONE os bytes são lidos como UTF-8, quando válidos.
                let s = if c.args[0].cs <= 1 { String::from_utf8(raw(c, 0, &a[0])).unwrap_or(s) } else { s };
                Ok(int(s.chars().next().map_or(0, |c| c as u32)))
            }),
            def!("HASH", 1, 2, V, |a| if a.len() > 1 { LONG } else { INT64 }, |c, a| {
                let b = raw(c, 0, &a[0]);
                if a.len() < 2 { return Ok(int(pjw(&b))); }
                match txt(c, &a[1]).as_str() {
                    "CRC32" => Ok(int(crc32fast::hash(&b).swap_bytes() as i32)),
                    x => Err(sql_err("sysf_invalid_hash_algorithm", x).s("HASH")),
                }
            }),
            def!("CRYPT_HASH", 2, 2, V, |_| t_octets(64), |c, a| Ok(Value::Bytes(crypt(&txt(c, &a[1]), &raw(c, 0, &a[0]), "CRYPT_HASH")?.into()))),
            FuncDef { strict: false, ..def!("ENCRYPT", 7, 7, B, t_crypt, |c, a| cipher(c, a, true)) },
            FuncDef { strict: false, ..def!("DECRYPT", 7, 7, B, t_crypt, |c, a| cipher(c, a, false)) },
            FuncDef { det: false, strict: false, ..def!("RSA_PRIVATE", 1, 1, Ty::Long, |a| nullable_as(t_octets(16384), &a[0]), |_, a| {
                if a[0].is_null() { return Ok(Value::Null); }
                let n = i(&a[0])?;
                if !(1..=1024).contains(&n) { return Err(out_of_range()); }
                let k = rsa::Key::generate(n as usize).map_err(|e| tom(e, "tom_rsa_make"))?;
                Ok(k.export_private().map_or(Value::Null, |b| Value::Bytes(b.into())))
            }) },
            FuncDef { strict: false, ..def!("RSA_PUBLIC", 1, 1, B, |a| nullable_as(t_octets(8192), &a[0]), |c, a| {
                if a[0].is_null() { return Ok(Value::Null); }
                Ok(Value::Bytes(rsa_key(c, 0, &a[0], "private key")?.export_public().into()))
            }) },
            FuncDef { det: false, strict: false, ..def!("RSA_ENCRYPT", 5, 5, B, t_rsa, |c, a| rsa_op(c, a, Rsa::Encrypt)) },
            FuncDef { strict: false, ..def!("RSA_DECRYPT", 5, 5, B, t_rsa, |c, a| rsa_op(c, a, Rsa::Decrypt)) },
            FuncDef { det: false, strict: false, ..def!("RSA_SIGN_HASH", 5, 5, B, t_rsa, |c, a| rsa_op(c, a, Rsa::Sign)) },
            FuncDef { strict: false, ..def!("RSA_VERIFY_HASH", 6, 6, B, |_| Desc::new(Ty::Bool).not_null(), |c, a| rsa_op(c, a, Rsa::Verify)) },
            def!("BASE64_ENCODE", 1, 1, V, |a| t_ascii_out(&a[0], a[0].byte_len().div_ceil(3) * 4), |c, a| {
                use base64::Engine;
                out(c, base64::engine::general_purpose::STANDARD.encode(raw(c, 0, &a[0])))
            }),
            def!("BASE64_DECODE", 1, 1, V, |a| t_bin_out(&a[0], a[0].text_len() / 4 * 3), |c, a| {
                use base64::Engine;
                let s = txt(c, &a[0]);
                let b = base64::engine::general_purpose::STANDARD.decode(s.trim_end()).map_err(|_| conv_err(&s))?;
                cast(&Value::Bytes(b.into()), c.desc, &c.sess)
            }),
            def!("HEX_ENCODE", 1, 1, V, |a| t_ascii_out(&a[0], a[0].byte_len() * 2), |c, a| out(c, hex(&raw(c, 0, &a[0])))),
            def!("HEX_DECODE", 1, 1, V, |a| t_bin_out(&a[0], a[0].text_len() / 2), |c, a| {
                let s = txt(c, &a[0]);
                let b = unhex(s.trim_end()).ok_or_else(|| conv_err(&s))?;
                cast(&Value::Bytes(b.into()), c.desc, &c.sess)
            }),
            FuncDef { det: false, ..def!("GEN_UUID", 0, 0, V, |_| Desc::chars(16, charset::OCTETS).not_null(), |_, _| {
                let mut b = [0u8; 16];
                let _ = getrandom::fill(&mut b);
                b[6] = b[6] & 0x0F | 0x40;
                b[8] = b[8] & 0x3F | 0x80;
                Ok(Value::Bytes(b.to_vec().into()))
            }) },
            def!("CHAR_TO_UUID", 1, 1, V, |_| Desc::chars(16, charset::OCTETS), to_uuid),
            def!("UUID_TO_CHAR", 1, 1, V, |_| Desc::chars(36, charset::ASCII), |c, a| {
                let b = raw(c, 0, &a[0]);
                if b.len() != 16 { return Err(gds("expression_eval_err").gds("sysf_binuuid_wrongsize").n(16).s("UUID_TO_CHAR")); }
                let h = hex(&b);
                Ok(str_val(format!("{}-{}-{}-{}-{}", &h[..8], &h[8..12], &h[12..16], &h[16..20], &h[20..])))
            }),
            FuncDef { strict: false, ..def!("BLOB_APPEND", 2, 255, V, |a| match a.iter().find(|d| d.is_blob()) {
                Some(d) => *d,
                None => Desc { cs: a[0].cs, ..Desc::new(Ty::Blob(1)) },
            }, |c, a| {
                if a.iter().all(Value::is_null) { return Ok(Value::Null); }
                let mut o: Vec<u8> = vec![];
                for v in a.iter().filter(|v| !v.is_null()) {
                    if let Value::Blob(b) = cast(v, c.desc, &c.sess)? { o.extend_from_slice(&b.data()?); }
                }
                let Ty::Blob(sub) = c.desc.ty else { return Ok(Value::Null) };
                Ok(Value::Blob(Blob::make(sub, c.desc.cs, o)))
            }) },
            // ---- data e hora ----
            def!("DATEADD", 3, 3, L, |a| if a[2].is_dt() { a[2] } else { Desc::new(Ty::Timestamp) }, dateadd),
            def!("DATEDIFF", 3, 3, Ty::Timestamp, t_int64, datediff),
            def!("FIRST_DAY", 2, 2, Ty::Timestamp, |a| a[1], |c, a| first_last_day(c, a, false)),
            def!("LAST_DAY", 2, 2, Ty::Timestamp, |a| a[1], |c, a| first_last_day(c, a, true)),
            def!("EXTRACT", 2, 2, Ty::Timestamp, t_short, |c, a| extract(&txt(c, &a[0]), &a[1], &c.sess)),
            // ---- comparação ----
            def!("MAXVALUE", 1, 255, D, t_first, |_, a| Ok(a.iter().skip(1).fold(a[0].clone(), |m, v| if compare(v, &m, Default::default()).is_gt() { v.clone() } else { m }))),
            def!("MINVALUE", 1, 255, D, t_first, |_, a| Ok(a.iter().skip(1).fold(a[0].clone(), |m, v| if compare(v, &m, Default::default()).is_lt() { v.clone() } else { m }))),
            // ---- contexto ----
            FuncDef { det: false, ..def!("RDB$GET_CONTEXT", 2, 2, V, |_| Desc::text(255, 0), |c, a| c.att.get_context(txt(c, &a[0]).trim_end(), txt(c, &a[1]).trim_end())) },
            FuncDef { det: false, strict: false, ..def!("RDB$SET_CONTEXT", 3, 3, V, |_| LONG, |c, a| {
                let v = if a[2].is_null() { None } else { Some(txt(c, &a[2])) };
                c.att.set_context(txt(c, &a[0]).trim_end(), txt(c, &a[1]).trim_end(), v)
            }) },
            FuncDef { det: false, ..def!("RDB$GET_TRANSACTION_CN", 1, 1, Ty::Int64, t_int64, |_, _| Ok(Value::Null)) },
            FuncDef { det: false, ..def!("RDB$ROLE_IN_USE", 1, 1, V, |_| Desc::new(Ty::Bool), |c, a| Ok(Value::Bool(c.att.role_in_use(txt(c, &a[0]).trim_end())))) },
            FuncDef { det: false, ..def!("RDB$SYSTEM_PRIVILEGE", 1, 1, V, |_| Desc::new(Ty::Bool), |c, _| Ok(Value::Bool(c.att.is_admin()))) },
            def!("MAKE_DBKEY", 2, 4, L, |_| Desc::chars(8, charset::OCTETS), |c, a| {
                let rel = match &a[0] {
                    Value::Str(n) => c.att.catalog().relations.get(n.trim_end()).map(|r| r.id).ok_or_else(|| gds("relnotdef").s(&**n))?,
                    v => i(v)? as u32,
                };
                Ok(dbkey(rel, i(&a[1])? as u64))
            }),
        ]
    })
}

/// RDB$DB_KEY: relação (3 bytes) e número do registro (5 bytes).
pub fn dbkey(rel: u32, recno: u64) -> Value {
    let mut b = rel.to_be_bytes()[1..].to_vec();
    b.extend_from_slice(&recno.to_be_bytes()[3..]);
    Value::Bytes(b.into())
}
pub fn split_dbkey(b: &[u8]) -> Option<(u32, u64)> {
    if b.len() != 8 {
        return None;
    }
    let mut n = [0u8; 8];
    n[3..].copy_from_slice(&b[3..]);
    Some((u32::from_be_bytes([0, b[0], b[1], b[2]]), u64::from_be_bytes(n)))
}

/// `expr AT TIME ZONE zona`; zona nula = AT LOCAL.
pub fn at_zone() -> &'static FuncDef {
    static F: FuncDef = FuncDef {
        name: "AT TIME ZONE", min: 2, max: 2, det: true, strict: false, hint: Ty::Varying(63), ty: |a| a[0],
        eval: |c, a| {
            let z = match &a[1] {
                Value::Null => c.sess.tz,
                z => {
                    let n = z.to_text(&c.sess);
                    dt::parse_zone(&n).ok_or_else(|| gds("invalid_timezone_region").s(n.trim_end()))?
                }
            };
            Ok(match &a[0] {
                Value::TimeTz(t, _) => Value::TimeTz(*t, z),
                Value::TsTz(d, t, _) => Value::TsTz(*d, *t, z),
                v => v.clone(),
            })
        },
    };
    &F
}

/// Sinônimos aceitos pelo Firebird.
pub fn canonical(n: &str) -> &str {
    match n {
        "CEILING" => "CEIL",
        "CHARACTER_LENGTH" => "CHAR_LENGTH",
        n => n,
    }
}
