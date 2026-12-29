//! Datas (dias desde 1858-11-17), horas (décimos de milissegundo) e fusos horários.

use chrono::{Datelike, NaiveDate, NaiveDateTime, Offset, TimeZone};
use std::collections::HashMap;
use std::sync::OnceLock;

pub const DAY: i64 = 864_000_000;
pub const GMT: u16 = 65535;
const ONE_DAY_MIN: i32 = 1439;

fn epoch() -> NaiveDate {
    NaiveDate::from_ymd_opt(1858, 11, 17).unwrap_or_default()
}
pub fn date_from_ymd(y: i32, m: u32, d: u32) -> Option<i32> {
    if !(1..=9999).contains(&y) {
        return None;
    }
    Some((NaiveDate::from_ymd_opt(y, m, d)? - epoch()).num_days() as i32)
}
pub fn to_naive(d: i32) -> NaiveDate {
    epoch() + chrono::Duration::days(d as i64)
}
pub fn ymd(d: i32) -> (i32, u32, u32) {
    let n = to_naive(d);
    (n.year(), n.month(), n.day())
}
pub fn valid_date(d: i64) -> bool {
    (-678575..=2973483).contains(&d)
}

fn zones() -> &'static (Vec<&'static str>, HashMap<String, u16>) {
    static T: OnceLock<(Vec<&'static str>, HashMap<String, u16>)> = OnceLock::new();
    T.get_or_init(|| {
        let v: Vec<&str> = include_str!("../data/timezones.txt").lines().collect();
        let m = v.iter().enumerate().map(|(i, n)| (n.to_ascii_uppercase(), GMT - i as u16)).collect();
        (v, m)
    })
}
pub fn zone_names() -> &'static [&'static str] {
    &zones().0
}

/// Nome da região ou deslocamento `+hh:mm`.
pub fn zone_name(id: u16) -> String {
    if (id as i32) <= ONE_DAY_MIN * 2 {
        let o = id as i32 - ONE_DAY_MIN;
        let a = o.abs();
        return format!("{}{:02}:{:02}", if o < 0 { '-' } else { '+' }, a / 60, a % 60);
    }
    zones().0.get((GMT - id) as usize).map_or("GMT", |s| s).to_string()
}
pub fn parse_zone(s: &str) -> Option<u16> {
    let s = s.trim();
    if let Some(sign) = s.strip_prefix(['+', '-']) {
        let (h, m) = sign.split_once(':').unwrap_or((sign, "0"));
        let (h, m): (i32, i32) = (h.trim().parse().ok()?, m.trim().parse().ok()?);
        if h > 23 || m > 59 {
            return None;
        }
        let o = (h * 60 + m) * if s.starts_with('-') { -1 } else { 1 };
        return Some((o + ONE_DAY_MIN) as u16);
    }
    zones().1.get(&s.to_ascii_uppercase()).copied()
}
fn tz(id: u16) -> Option<chrono_tz::Tz> {
    let n = *zones().0.get((GMT - id) as usize)?;
    let n = match n {
        "ACT" => "Australia/Darwin",
        "AET" => "Australia/Sydney",
        "AGT" => "America/Argentina/Buenos_Aires",
        "ART" => "Africa/Cairo",
        "AST" => "America/Anchorage",
        "BET" => "America/Sao_Paulo",
        "BST" => "Asia/Dhaka",
        "CAT" => "Africa/Maputo",
        "CNT" => "America/St_Johns",
        "CST" => "America/Chicago",
        "CTT" => "Asia/Shanghai",
        "EAT" => "Africa/Addis_Ababa",
        "ECT" => "Europe/Paris",
        "IET" => "America/Indiana/Indianapolis",
        "IST" => "Asia/Kolkata",
        "JST" => "Asia/Tokyo",
        "MIT" => "Pacific/Apia",
        "NET" => "Asia/Yerevan",
        "NST" => "Pacific/Auckland",
        "PLT" => "Asia/Karachi",
        "PNT" => "America/Phoenix",
        "PRT" => "America/Puerto_Rico",
        "PST" => "America/Los_Angeles",
        "SST" => "Pacific/Guadalcanal",
        "VST" => "Asia/Ho_Chi_Minh",
        n => n,
    };
    n.parse().ok()
}
fn naive(d: i32, t: u32) -> NaiveDateTime {
    to_naive(d).and_hms_opt(0, 0, 0).unwrap_or_default() + chrono::Duration::microseconds(t as i64 * 100)
}
/// Deslocamento, em minutos, vigente em um instante UTC.
pub fn offset_utc(d: i32, t: u32, id: u16) -> i32 {
    if (id as i32) <= ONE_DAY_MIN * 2 {
        return id as i32 - ONE_DAY_MIN;
    }
    tz(id).map_or(0, |z| z.offset_from_utc_datetime(&naive(d, t)).fix().local_minus_utc() / 60)
}
fn offset_local(d: i32, t: u32, id: u16) -> i32 {
    if (id as i32) <= ONE_DAY_MIN * 2 {
        return id as i32 - ONE_DAY_MIN;
    }
    let Some(z) = tz(id) else { return 0 };
    let n = naive(d, t);
    match z.offset_from_local_datetime(&n) {
        chrono::LocalResult::Single(o) | chrono::LocalResult::Ambiguous(o, _) => o.fix().local_minus_utc() / 60,
        // Hora inexistente (início do horário de verão): usa o deslocamento anterior.
        chrono::LocalResult::None => {
            z.offset_from_utc_datetime(&(n - chrono::Duration::hours(24))).fix().local_minus_utc() / 60
        }
    }
}
pub fn join(d: i32, t: u32) -> i64 {
    d as i64 * DAY + t as i64
}
pub fn split(v: i64) -> (i32, u32) {
    (v.div_euclid(DAY) as i32, v.rem_euclid(DAY) as u32)
}
pub fn local_to_utc(d: i32, t: u32, z: u16) -> (i32, u32) {
    split(join(d, t) - offset_local(d, t, z) as i64 * 600_000)
}
pub fn utc_to_local(d: i32, t: u32, z: u16) -> (i32, u32) {
    split(join(d, t) + offset_utc(d, t, z) as i64 * 600_000)
}
/// Data-base dos TIME WITH TIME ZONE (2020-01-01).
pub const TIME_BASE: i32 = 58849;
pub fn time_to_utc(t: u32, z: u16) -> u32 {
    local_to_utc(TIME_BASE, t, z).1
}
pub fn time_to_local(t: u32, z: u16) -> u32 {
    utc_to_local(TIME_BASE, t, z).1
}

/// Instante atual em UTC.
pub fn now_utc() -> (i32, u32) {
    let us = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_micros() as i64);
    split(40587 * DAY + us / 100)
}
/// Fuso do sistema operacional.
pub fn system_zone() -> u16 {
    static Z: OnceLock<u16> = OnceLock::new();
    *Z.get_or_init(|| {
        let name = std::env::var("TZ")
            .ok()
            .or_else(|| {
                std::fs::read_link("/etc/localtime")
                    .ok()
                    .and_then(|p| p.to_string_lossy().split("zoneinfo/").nth(1).map(str::to_string))
            })
            .or_else(|| std::fs::read_to_string("/etc/timezone").ok().map(|s| s.trim().to_string()));
        name.and_then(|n| parse_zone(n.trim_start_matches(':'))).unwrap_or_else(|| {
            let off = chrono::Local::now().offset().local_minus_utc() / 60;
            if off == 0 { GMT } else { (off + ONE_DAY_MIN) as u16 }
        })
    })
}

pub fn fmt_date(d: i32) -> String {
    let (y, m, d) = ymd(d);
    format!("{y:04}-{m:02}-{d:02}")
}
pub fn fmt_time(t: u32) -> String {
    let s = t / 10000;
    format!("{:02}:{:02}:{:02}.{:04}", s / 3600, s / 60 % 60, s % 60, t % 10000)
}

const MONTHS: [&str; 12] = [
    "JANUARY", "FEBRUARY", "MARCH", "APRIL", "MAY", "JUNE", "JULY", "AUGUST", "SEPTEMBER", "OCTOBER", "NOVEMBER",
    "DECEMBER",
];

#[derive(Debug, Default, PartialEq)]
pub struct Parsed {
    pub date: Option<i32>,
    pub time: Option<u32>,
    pub zone: Option<u16>,
}

/// Interpreta literais de data/hora nos formatos aceitos pelo Firebird.
/// `now` = (data, hora) locais, para NOW/TODAY/TOMORROW/YESTERDAY.
pub fn parse(s: &str, now: (i32, u32)) -> Option<Parsed> {
    let s = s.trim();
    let mut p = Parsed::default();
    match s.to_ascii_uppercase().as_str() {
        "NOW" => return Some(Parsed { date: Some(now.0), time: Some(now.1), zone: None }),
        "TODAY" => return Some(Parsed { date: Some(now.0), time: None, zone: None }),
        "TOMORROW" => return Some(Parsed { date: Some(now.0 + 1), time: None, zone: None }),
        "YESTERDAY" => return Some(Parsed { date: Some(now.0 - 1), time: None, zone: None }),
        "" => return None,
        _ => {}
    }
    let mut rest = s;
    if let Some((d, r)) = parse_date(s, now.0) {
        p.date = Some(d);
        rest = r.trim_start();
        if let Some(r) = rest.strip_prefix(['T', 't']) {
            if r.starts_with(|c: char| c.is_ascii_digit()) {
                rest = r;
            }
        }
    }
    if rest.starts_with(|c: char| c.is_ascii_digit()) {
        let (t, r) = parse_time(rest)?;
        p.time = Some(t);
        rest = r.trim_start();
    }
    if !rest.is_empty() {
        p.time?;
        p.zone = Some(parse_zone(rest)?);
    }
    Some(p)
}

fn num(s: &str) -> Option<(u32, usize, &str)> {
    let n = s.bytes().take_while(u8::is_ascii_digit).count();
    if n == 0 || n > 9 {
        return None;
    }
    Some((s[..n].parse().ok()?, n, &s[n..]))
}

fn parse_date(s: &str, today: i32) -> Option<(i32, &str)> {
    let month = |s: &str| -> Option<(u32, usize)> {
        let n = s.bytes().take_while(u8::is_ascii_alphabetic).count();
        if n < 3 {
            return None;
        }
        let w = s[..n].to_ascii_uppercase();
        MONTHS.iter().position(|m| m.starts_with(&w)).map(|i| (i as u32 + 1, n))
    };
    let sep = |s: &str| -> Option<char> { s.chars().next().filter(|c| "-/., ".contains(*c)) };
    let year = |v: u32, n: usize| -> i32 {
        if n > 2 {
            return v as i32;
        }
        // Janela deslizante de 50 anos.
        let cur = ymd(today).0;
        let mut y = cur / 100 * 100 + v as i32;
        if y > cur + 49 {
            y -= 100;
        } else if y < cur - 50 {
            y += 100;
        }
        y
    };
    // Mês por extenso: 'JAN 5, 2020' ou '5-JAN-2020'.
    if let Some((m, n)) = month(s) {
        let r = s[n..].trim_start_matches([' ', '-', '.', '/', ',']);
        let (d, _, r) = num(r)?;
        let r2 = r.trim_start_matches([' ', '-', '.', '/', ',']);
        return match num(r2) {
            Some((y, n, r)) if !r.starts_with(':') => Some((date_from_ymd(year(y, n), m, d)?, r)),
            _ => Some((date_from_ymd(ymd(today).0, m, d)?, r)),
        };
    }
    let (a, na, r) = num(s)?;
    let c = sep(r)?;
    let r = r[1..].trim_start();
    if let Some((m, n)) = month(r) {
        let r = &r[n..];
        let r2 = r.trim_start_matches([' ', '-', '.', '/', ',']);
        return match num(r2) {
            Some((y, ny, r3)) if !r3.starts_with(':') => {
                if na > 2 {
                    Some((date_from_ymd(a as i32, m, y)?, r3))
                } else {
                    Some((date_from_ymd(year(y, ny), m, a)?, r3))
                }
            }
            _ => Some((date_from_ymd(ymd(today).0, m, a)?, r)),
        };
    }
    if c == ' ' || c == ',' {
        return None;
    }
    let (b, _, r) = num(r)?;
    let c2 = sep(r).filter(|x| *x == c);
    let third = c2.and_then(|_| num(r[1..].trim_start()));
    let (m, d) = if c == '.' { (b, a) } else { (a, b) };
    match third {
        Some((y, n, r)) if !r.starts_with(':') || r.is_empty() => {
            if na > 2 {
                return Some((date_from_ymd(a as i32, b, y)?, r));
            }
            Some((date_from_ymd(year(y, n), m, d)?, r))
        }
        _ => {
            if na > 2 {
                return None;
            }
            Some((date_from_ymd(ymd(today).0, m, d)?, r))
        }
    }
}

fn parse_time(s: &str) -> Option<(u32, &str)> {
    let (h, _, r) = num(s)?;
    let r = r.strip_prefix(':')?;
    let (m, _, mut r) = num(r)?;
    let (mut sec, mut frac) = (0, 0);
    if let Some(x) = r.strip_prefix(':') {
        let (v, _, y) = num(x)?;
        sec = v;
        r = y;
        if let Some(x) = r.strip_prefix(['.', ',']) {
            if let Some((v, n, y)) = num(x) {
                if n > 4 {
                    return None;
                }
                frac = v * 10u32.pow(4 - n as u32);
                r = y;
            } else {
                r = x;
            }
        }
    }
    let up = r.trim_start().to_ascii_uppercase();
    let mut h = h;
    let meridian = up.starts_with("AM") || up.starts_with("PM");
    if meridian && !up[2..].starts_with(|c: char| c.is_ascii_alphabetic()) {
        if !(1..=12).contains(&h) {
            return None;
        }
        h = h % 12 + if up.starts_with("PM") { 12 } else { 0 };
        r = &r.trim_start()[2..];
    }
    if h > 23 || m > 59 || sec > 59 {
        return None;
    }
    Some((((h * 60 + m) * 60 + sec) * 10000 + frac, r))
}

/// Soma meses, limitando ao último dia do mês.
pub fn add_months(d: i32, n: i64) -> Option<i32> {
    let (y, m, day) = ymd(d);
    let t = y as i64 * 12 + m as i64 - 1 + n;
    let (y, m) = (i32::try_from(t.div_euclid(12)).ok()?, t.rem_euclid(12) as u32 + 1);
    date_from_ymd(y, m, day.min(days_in_month(y, m)))
}
pub fn days_in_month(y: i32, m: u32) -> u32 {
    match m {
        2 => if y % 4 == 0 && (y % 100 != 0 || y % 400 == 0) { 29 } else { 28 },
        4 | 6 | 9 | 11 => 30,
        _ => 31,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn parsing() {
        let now = (date_from_ymd(2026, 12, 29).unwrap(), 0);
        let d = |y, m, d| date_from_ymd(y, m, d);
        for (s, e) in [
            ("2020-02-29", d(2020, 2, 29)), ("29.02.2020", d(2020, 2, 29)), ("2/29/2020", d(2020, 2, 29)),
            ("5-JAN-2021", d(2021, 1, 5)), ("jan 5 2021", d(2021, 1, 5)), ("1.2.99", d(1999, 2, 1)),
        ] {
            assert_eq!(parse(s, now).and_then(|p| p.date), e, "{s}");
        }
        let p = parse("2020-01-01 10:20:30.5 America/Sao_Paulo", now).unwrap();
        assert_eq!(p.time, Some(((10 * 60 + 20) * 60 + 30) * 10000 + 5000));
        assert_eq!(zone_name(p.zone.unwrap()), "America/Sao_Paulo");
        assert_eq!(parse("2020-02-30", now).and_then(|p| p.date), None);
        assert_eq!(TIME_BASE, d(2020, 1, 1).unwrap());
        assert_eq!(zone_name(parse_zone("-03:00").unwrap()), "-03:00");
    }
}
