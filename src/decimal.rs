//! DECFLOAT(16/34): aritmética decimal com arredondamento half-up e o formato IEEE 754 (DPD) do protocolo.

use num_bigint::BigInt;
use num_traits::{Signed, ToPrimitive, Zero};
use std::cmp::Ordering;

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Dec {
    /// coeficiente (até 34 dígitos), expoente
    Num(i128, i32),
    /// Zero negativo é normalizado para zero.
    Inf(bool),
    NaN,
}

pub const MAX34: i128 = 10i128.pow(34);

pub fn pow10(n: u32) -> BigInt {
    BigInt::from(10u8).pow(n)
}

fn digits(c: i128) -> u32 {
    c.unsigned_abs().checked_ilog10().map_or(1, |x| x + 1)
}

impl Dec {
    pub fn from_int(v: i128, scale: i8) -> Dec {
        Dec::from_big(BigInt::from(v), scale as i32, 34)
    }
    /// Arredonda (half-up) para `prec` dígitos.
    pub fn from_big(mut c: BigInt, mut e: i32, prec: u32) -> Dec {
        let lim = pow10(prec);
        if c.abs() >= lim {
            let n = c.abs().to_string().len() as u32 - prec;
            let p = pow10(n);
            let half = &p / 2;
            c = if c.is_negative() { (c - half) / p } else { (c + half) / p };
            e += n as i32;
            if c.abs() >= lim {
                c /= 10;
                e += 1;
            }
        }
        let (emax, emin) = if prec == 16 { (369, -398) } else { (6111, -6176) };
        let mut v = c.to_i128().unwrap_or(0);
        while e > emax {
            if v == 0 {
                e = emax;
            } else if digits(v) < prec {
                v *= 10;
                e -= 1;
            } else {
                return Dec::Inf(v < 0);
            }
        }
        while e < emin {
            v = (v + if v < 0 { -5 } else { 5 }) / 10;
            e += 1;
            if v == 0 {
                e = emin;
            }
        }
        Dec::Num(v, e)
    }
    pub fn round_to(self, prec: u32) -> Dec {
        match self {
            Dec::Num(c, e) => Dec::from_big(BigInt::from(c), e, prec),
            d => d,
        }
    }
    pub fn parse(s: &str) -> Option<Dec> {
        let t = s.trim();
        let (neg, b) = match t.as_bytes().first()? {
            b'-' => (true, &t[1..]),
            b'+' => (false, &t[1..]),
            _ => (false, t),
        };
        match b.to_ascii_lowercase().as_str() {
            "inf" | "infinity" => return Some(Dec::Inf(neg)),
            "nan" | "snan" => return Some(Dec::NaN),
            _ => {}
        }
        let (m, e) = match b.find(['e', 'E']) {
            Some(p) => (&b[..p], b[p + 1..].parse::<i32>().ok()?),
            None => (b, 0),
        };
        let (i, f) = m.split_once('.').unwrap_or((m, ""));
        if i.is_empty() && f.is_empty() || !i.bytes().chain(f.bytes()).all(|c| c.is_ascii_digit()) {
            return None;
        }
        let mut c: BigInt = format!("0{i}{f}").parse().ok()?;
        if neg {
            c = -c;
        }
        Some(Dec::from_big(c, e.checked_sub(f.len() as i32)?, 34))
    }
    pub fn from_f64(f: f64) -> Dec {
        if f.is_nan() {
            Dec::NaN
        } else if f.is_infinite() {
            Dec::Inf(f < 0.0)
        } else {
            Dec::parse(&format!("{f:e}")).unwrap_or(Dec::NaN)
        }
    }
    pub fn to_f64(self) -> f64 {
        match self {
            Dec::Num(c, e) => format!("{c}e{e}").parse().unwrap_or(f64::NAN),
            Dec::Inf(n) => if n { f64::NEG_INFINITY } else { f64::INFINITY },
            Dec::NaN => f64::NAN,
        }
    }
    /// Converte para inteiro escalado (escala <= 0), arredondando half-up.
    pub fn to_scaled(self, scale: i8) -> Option<i128> {
        let Dec::Num(c, e) = self else { return None };
        let d = e - scale as i32;
        if d >= 0 {
            if c == 0 {
                return Some(0);
            }
            return if d > 38 { None } else { c.checked_mul(10i128.checked_pow(d as u32)?) };
        }
        let n = (-d) as u32;
        if n > 38 {
            return Some(0);
        }
        let p = 10i128.pow(n);
        let (q, r) = (c / p, c % p);
        Some(q + if r.abs() >= p - r.abs() { c.signum() } else { 0 })
    }
    pub fn neg(self) -> Dec {
        match self {
            Dec::Num(c, e) => Dec::Num(-c, e),
            Dec::Inf(n) => Dec::Inf(!n),
            d => d,
        }
    }
    pub fn add(self, o: Dec, prec: u32) -> Dec {
        match (self, o) {
            (Dec::NaN, _) | (_, Dec::NaN) => Dec::NaN,
            (Dec::Inf(a), Dec::Inf(b)) => if a == b { Dec::Inf(a) } else { Dec::NaN },
            (Dec::Inf(a), _) | (_, Dec::Inf(a)) => Dec::Inf(a),
            (Dec::Num(a, ea), Dec::Num(b, eb)) => {
                let (hi, ehi, lo, elo) = if ea >= eb { (a, ea, b, eb) } else { (b, eb, a, ea) };
                if ehi - elo > 80 {
                    // O menor operando não alcança a precisão.
                    return if hi == 0 { Dec::from_big(lo.into(), elo, prec) } else { Dec::from_big(BigInt::from(hi) * pow10(prec), ehi - prec as i32, prec) };
                }
                Dec::from_big(BigInt::from(hi) * pow10((ehi - elo) as u32) + lo, elo, prec)
            }
        }
    }
    pub fn mul(self, o: Dec, prec: u32) -> Dec {
        match (self, o) {
            (Dec::Num(a, ea), Dec::Num(b, eb)) => Dec::from_big(BigInt::from(a) * b, ea + eb, prec),
            (Dec::NaN, _) | (_, Dec::NaN) => Dec::NaN,
            (a, b) => {
                if a.is_zero() || b.is_zero() { Dec::NaN } else { Dec::Inf(a.is_neg() != b.is_neg()) }
            }
        }
    }
    /// `None` em divisão por zero.
    pub fn div(self, o: Dec, prec: u32) -> Option<Dec> {
        Some(match (self, o) {
            (Dec::NaN, _) | (_, Dec::NaN) | (Dec::Inf(_), Dec::Inf(_)) => Dec::NaN,
            (Dec::Inf(n), b) => Dec::Inf(n != b.is_neg()),
            (_, Dec::Inf(_)) => Dec::Num(0, 0),
            (_, Dec::Num(0, _)) => return None,
            (Dec::Num(a, ea), Dec::Num(b, eb)) => {
                let extra = prec + 2 + digits(b);
                let n = BigInt::from(a) * pow10(extra);
                let b = BigInt::from(b);
                let (mut q, r) = (&n / &b, &n % &b);
                let mut e = ea - eb - extra as i32;
                if r.is_zero() {
                    // Resultado exato: aproxima do expoente ideal.
                    let ideal = ea - eb;
                    while e < ideal && (&q % 10u8).is_zero() && !q.is_zero() {
                        q /= 10;
                        e += 1;
                    }
                    if q.is_zero() {
                        e = ideal;
                    }
                }
                Dec::from_big(q, e, prec)
            }
        })
    }
    pub fn is_zero(self) -> bool {
        matches!(self, Dec::Num(0, _))
    }
    pub fn is_neg(self) -> bool {
        matches!(self, Dec::Num(c, _) if c < 0) || self == Dec::Inf(true)
    }
    /// Ordem total numérica: -Inf < números < Inf < NaN.
    pub fn cmp(self, o: Dec) -> Ordering {
        let rank = |d: Dec| match d {
            Dec::Inf(true) => 0,
            Dec::Num(..) => 1,
            Dec::Inf(false) => 2,
            Dec::NaN => 3,
        };
        match (self, o) {
            (Dec::Num(a, ea), Dec::Num(b, eb)) => {
                if a.signum() != b.signum() || a == 0 || b == 0 {
                    return a.signum().cmp(&b.signum());
                }
                let (ma, mb) = (digits(a) as i32 + ea, digits(b) as i32 + eb);
                if ma != mb {
                    return if a > 0 { ma.cmp(&mb) } else { mb.cmp(&ma) };
                }
                if ea >= eb {
                    (BigInt::from(a) * pow10((ea - eb) as u32)).cmp(&BigInt::from(b))
                } else {
                    BigInt::from(a).cmp(&(BigInt::from(b) * pow10((eb - ea) as u32)))
                }
            }
            _ => rank(self).cmp(&rank(o)),
        }
    }
    /// Remove zeros à direita.
    pub fn normalize(self) -> Dec {
        match self {
            Dec::Num(0, _) => Dec::Num(0, 0),
            Dec::Num(mut c, mut e) => {
                while c % 10 == 0 {
                    c /= 10;
                    e += 1;
                }
                Dec::Num(c, e)
            }
            d => d,
        }
    }
    pub fn sqrt(self) -> Option<Dec> {
        match self {
            Dec::Num(c, e) => {
                if c < 0 {
                    return None;
                }
                let mut n = BigInt::from(c) * pow10(70);
                let mut e = e - 70;
                if e % 2 != 0 {
                    n *= 10;
                    e -= 1;
                }
                let r = n.sqrt();
                let exact = &r * &r == n;
                let d = Dec::from_big(r, e / 2, 34);
                Some(if exact { d.normalize() } else { d })
            }
            Dec::Inf(true) => None,
            d => Some(d),
        }
    }
    /// Arredondamento a `places` casas; `trunc` descarta em vez de arredondar.
    pub fn round_places(self, places: i32, trunc: bool) -> Dec {
        let Dec::Num(c, e) = self else { return self };
        if e >= -places {
            return self;
        }
        let n = (-places - e) as u32;
        if n > 38 {
            return Dec::Num(0, -places);
        }
        let p = 10i128.pow(n);
        let r = c % p;
        Dec::Num(c / p + if !trunc && r.abs() >= p - r.abs() { c.signum() } else { 0 }, -places)
    }
    pub fn floor(self, ceil: bool) -> Dec {
        let Dec::Num(c, e) = self else { return self };
        if e >= 0 {
            return self;
        }
        if -e > 38 {
            return Dec::Num(if ceil { (c > 0) as i128 } else { -((c < 0) as i128) }, 0);
        }
        let p = 10i128.pow(-e as u32);
        let q = c.div_euclid(p);
        Dec::Num(q + (ceil && c.rem_euclid(p) != 0) as i128, 0)
    }

    /// Codifica em decimal64 (`w` = 8) ou decimal128 (`w` = 16), big-endian, DPD.
    pub fn encode(self, w: usize) -> Vec<u8> {
        let (nd, ebits, bias) = if w == 8 { (15usize, 8, 398) } else { (33usize, 12, 6176) };
        let mut out: u128 = 0;
        let total = w * 8;
        let put = |out: &mut u128, v: u128, at: usize, n: usize| *out |= v << (total - at - n);
        match self {
            Dec::Inf(n) => {
                put(&mut out, n as u128, 0, 1);
                put(&mut out, 0b11110, 1, 5);
            }
            Dec::NaN => put(&mut out, 0b11111, 1, 5),
            Dec::Num(c, e) => {
                put(&mut out, (c < 0) as u128, 0, 1);
                let s = format!("{:0>1$}", c.unsigned_abs(), nd + 1);
                let d: Vec<u128> = s.bytes().map(|b| (b - b'0') as u128).collect();
                let be = (e + bias) as u128;
                let top = be >> ebits;
                let comb = if d[0] < 8 { (top << 3) | d[0] } else { 0b11000 | (top << 1) | (d[0] & 1) };
                put(&mut out, comb, 1, 5);
                put(&mut out, be & ((1 << ebits) - 1), 6, ebits);
                for (i, g) in d[1..].chunks(3).enumerate() {
                    put(&mut out, dpd(g[0], g[1], g[2]), 6 + ebits + i * 10, 10);
                }
            }
        }
        out.to_be_bytes()[16 - w..].to_vec()
    }
    pub fn decode(b: &[u8]) -> Dec {
        let w = b.len();
        let mut a = [0u8; 16];
        a[16 - w..].copy_from_slice(b);
        let v = u128::from_be_bytes(a);
        let (groups, ebits, bias) = if w == 8 { (5, 8, 398) } else { (11, 12, 6176) };
        let total = w * 8;
        let get = |at: usize, n: usize| (v >> (total - at - n)) & ((1 << n) - 1);
        let neg = get(0, 1) == 1;
        let comb = get(1, 5);
        if comb == 0b11110 {
            return Dec::Inf(neg);
        }
        if comb == 0b11111 {
            return Dec::NaN;
        }
        let (top, first) = if comb >> 3 == 0b11 { ((comb >> 1) & 3, 8 + (comb & 1)) } else { (comb >> 3, comb & 7) };
        let e = ((top << ebits) | get(6, ebits)) as i32 - bias;
        let mut c = first as i128;
        for i in 0..groups {
            c = c * 1000 + undpd(get(6 + ebits + i * 10, 10)) as i128;
        }
        Dec::Num(if neg { -c } else { c }, e)
    }
}

/// Três dígitos decimais em 10 bits (densely packed decimal).
fn dpd(a: u128, b: u128, c: u128) -> u128 {
    let l = |x: u128| x & 1;
    let bc3 = b & 7;
    let cc3 = c & 7;
    match (a > 7, b > 7, c > 7) {
        (false, false, false) => a << 7 | bc3 << 4 | cc3,
        (false, false, true) => a << 7 | bc3 << 4 | 0b1000 | l(c),
        (false, true, false) => a << 7 | (cc3 >> 1) << 5 | l(b) << 4 | 0b1010 | l(c),
        (true, false, false) => (cc3 >> 1) << 8 | l(a) << 7 | bc3 << 4 | 0b1100 | l(c),
        (true, true, false) => (cc3 >> 1) << 8 | l(a) << 7 | l(b) << 4 | 0b0001110 | l(c),
        (true, false, true) => (bc3 >> 1) << 8 | l(a) << 7 | 0b01 << 5 | l(b) << 4 | 0b1110 | l(c),
        (false, true, true) => a << 7 | 0b10 << 5 | l(b) << 4 | 0b1110 | l(c),
        (true, true, true) => l(a) << 7 | 0b11 << 5 | l(b) << 4 | 0b1110 | l(c),
    }
}
fn undpd(v: u128) -> u32 {
    use std::sync::OnceLock;
    static T: OnceLock<Vec<u16>> = OnceLock::new();
    let t = T.get_or_init(|| {
        let mut t = vec![0u16; 1024];
        for n in 0..1000u32 {
            t[dpd((n / 100) as u128, (n / 10 % 10) as u128, (n % 10) as u128) as usize] = n as u16;
        }
        t
    });
    t[v as usize] as u32
}

impl std::fmt::Display for Dec {
    /// Notação científica da especificação decimal (a mesma do Firebird).
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Dec::NaN => f.write_str("NaN"),
            Dec::Inf(n) => f.write_str(if *n { "-Infinity" } else { "Infinity" }),
            Dec::Num(c, e) => {
                let s = c.unsigned_abs().to_string();
                if *c < 0 {
                    f.write_str("-")?;
                }
                let adj = *e + s.len() as i32 - 1;
                if *e <= 0 && adj >= -6 {
                    if *e == 0 {
                        return f.write_str(&s);
                    }
                    let p = -*e as usize;
                    let s = format!("{s:0>w$}", w = p + 1);
                    return write!(f, "{}.{}", &s[..s.len() - p], &s[s.len() - p..]);
                }
                f.write_str(&s[..1])?;
                if s.len() > 1 {
                    write!(f, ".{}", &s[1..])?;
                }
                write!(f, "E{adj:+}")
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn dpd_roundtrip() {
        for s in ["0", "-1.5", "123456789012345", "9999999999999999", "8.000000001E-300", "7E369"] {
            let d = Dec::parse(s).unwrap();
            assert_eq!(Dec::decode(&d.encode(8)), d, "{s}");
            assert_eq!(Dec::decode(&d.encode(16)), d, "{s}");
        }
        for n in 0..1000 {
            assert_eq!(Dec::decode(&Dec::Num(n, 0).encode(16)), Dec::Num(n, 0));
        }
    }
    #[test]
    fn arithmetic() {
        let d = |s| Dec::parse(s).unwrap();
        assert_eq!(d("1").div(d("3"), 16).unwrap().to_string(), "0.3333333333333333");
        assert_eq!(d("1").div(d("4"), 34).unwrap().to_string(), "0.25");
        assert_eq!(d("0.1").add(d("0.2"), 34).to_string(), "0.3");
        assert_eq!(d("2").sqrt().unwrap().to_string(), "1.414213562373095048801688724209698");
    }
}
