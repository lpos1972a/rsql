//! Funções agregadas e de janela.

use crate::ast::Exclude;
use crate::decimal::Dec;
use crate::error::*;
use crate::exec::*;
use crate::plan::*;
use crate::value::*;
use std::collections::BTreeMap;

/// Acumulador de uma função agregada.
#[derive(Clone, Default)]
pub struct Acc {
    n: i64,
    v: Value,
    /// Somas para funções estatísticas: x, y, x², y², xy.
    s: [f64; 5],
    text: Vec<u8>,
    distinct: Option<BTreeMap<Vec<u8>, Vec<Value>>>,
}

fn wide(d: &Desc) -> Desc {
    match d.ty {
        Ty::Short | Ty::Long | Ty::Int64 | Ty::Int128 => Desc { ty: Ty::Int128, ..*d },
        Ty::Dec16 | Ty::Dec34 => Desc::new(Ty::Dec34),
        _ => Desc::new(Ty::Double),
    }
}

impl Acc {
    pub fn new(a: &AggC) -> Acc {
        Acc { distinct: a.distinct.then(BTreeMap::new), ..Default::default() }
    }
    pub fn step(&mut self, a: &Att, f: &mut Frame, d: &AggC) -> Res<()> {
        if let Some(c) = &d.filter {
            if !a.test(c, f)? {
                return Ok(());
            }
        }
        let mut v = Vec::with_capacity(d.args.len());
        for e in &d.args {
            v.push(a.eval(e, f)?);
        }
        // Com um só argumento nulo a linha é ignorada (LIST só olha o primeiro).
        let skip = if d.name == "LIST" { v[0].is_null() } else { v.iter().any(Value::is_null) };
        if skip {
            return Ok(());
        }
        if let Some(m) = &mut self.distinct {
            let mut k = vec![];
            push_key(&mut k, v.first().unwrap_or(&Value::Null), KeyClass::of(&d.arg_desc[0]));
            m.entry(k).or_insert(v);
            return Ok(());
        }
        self.add(&v, d)
    }
    fn add(&mut self, v: &[Value], d: &AggC) -> Res<()> {
        self.n += 1;
        let first = self.n == 1;
        match d.name.as_str() {
            "COUNT" | "REGR_COUNT" => {}
            "SUM" | "AVG" => {
                let w = wide(&d.desc);
                let x = if d.arg_desc[0].is_text() { Value::Double(v[0].to_f64()?) } else { v[0].clone() };
                self.v = if first { x } else { arith(Op::Add, &self.v, &x, &w)? };
            }
            "MIN" | "MAX" => {
                let o = if first { std::cmp::Ordering::Equal } else { compare(&v[0], &self.v, d.arg_desc[0].coll) };
                if first || (d.name == "MIN" && o.is_lt()) || (d.name == "MAX" && o.is_gt()) {
                    self.v = v[0].clone();
                }
            }
            "ANY_VALUE" => {
                if first {
                    self.v = v[0].clone();
                }
            }
            "LIST" => {
                let s = Sess { cs: d.desc.cs, ..Sess::default() };
                if !first {
                    match v.get(1) {
                        Some(Value::Null) => {}
                        Some(x) => self.text.extend(enc(x, &s)),
                        None => self.text.push(b','),
                    }
                }
                self.text.extend(enc(&v[0], &s));
            }
            _ => {
                // Nas funções de dois argumentos o primeiro é y e o segundo é x.
                let y = v[0].to_f64()?;
                let x = v.get(1).map_or(Ok(y), Value::to_f64)?;
                for (s, a) in self.s.iter_mut().zip([x, y, x * x, y * y, x * y]) {
                    *s += a;
                }
            }
        }
        Ok(())
    }
    pub fn finish(&self, d: &AggC) -> Res<Value> {
        if let Some(m) = &self.distinct {
            let mut a = Acc::default();
            for v in m.values() {
                a.add(v, d)?;
            }
            return a.finish(d);
        }
        let n = self.n as f64;
        Ok(match d.name.as_str() {
            "COUNT" | "REGR_COUNT" => int(self.n),
            _ if self.n == 0 => Value::Null,
            "SUM" => match (&self.v, d.desc.is_exact()) {
                (Value::Int(v, s), true) => check_int(rescale(*v, *s, d.desc.scale), &d.desc)?,
                (v, _) => v.clone(),
            },
            "AVG" => match &self.v {
                Value::Int(v, s) if d.desc.is_exact() => check_int(rescale(*v / self.n as i128, *s, d.desc.scale), &d.desc)?,
                Value::Dec(x) => Value::Dec(x.div(Dec::from_int(self.n as i128, 0), if d.desc.ty == Ty::Dec16 { 16 } else { 34 }).unwrap_or(Dec::NaN)),
                v if d.desc.is_dec() => Value::Dec(v.to_dec()?.div(Dec::from_int(self.n as i128, 0), 34).unwrap_or(Dec::NaN)),
                v => Value::Double(v.to_f64()? / n),
            },
            "MIN" | "MAX" | "ANY_VALUE" => self.v.clone(),
            "LIST" => Value::Blob(Blob::make(if d.desc.ty == Ty::Blob(1) { 1 } else { 0 }, d.desc.cs, self.text.clone())),
            name => {
                let [sx, sy, sxx, syy, sxy] = self.s;
                let vx = (sxx - sx * sx / n).max(0.0);
                let vy = (syy - sy * sy / n).max(0.0);
                let cxy = sxy - sx * sy / n;
                let r = match name {
                    "VAR_POP" => vy / n,
                    "STDDEV_POP" => (vy / n).sqrt(),
                    "VAR_SAMP" | "STDDEV_SAMP" => {
                        if self.n < 2 {
                            return Ok(Value::Null);
                        }
                        let v = vy / (n - 1.0);
                        if name == "VAR_SAMP" { v } else { v.sqrt() }
                    }
                    "COVAR_POP" => cxy / n,
                    "COVAR_SAMP" => {
                        if self.n < 2 {
                            return Ok(Value::Null);
                        }
                        cxy / (n - 1.0)
                    }
                    "CORR" => {
                        if vx == 0.0 || vy == 0.0 {
                            return Ok(Value::Null);
                        }
                        (cxy / n) / ((vx / n).sqrt() * (vy / n).sqrt())
                    }
                    "REGR_AVGX" => sx / n,
                    "REGR_AVGY" => sy / n,
                    "REGR_SXX" => vx,
                    "REGR_SYY" => vy,
                    "REGR_SXY" => cxy,
                    "REGR_SLOPE" | "REGR_INTERCEPT" | "REGR_R2" => {
                        if vx == 0.0 {
                            return Ok(Value::Null);
                        }
                        let b = cxy / vx;
                        match name {
                            "REGR_SLOPE" => b,
                            "REGR_INTERCEPT" => sy / n - b * sx / n,
                            _ if vy == 0.0 => 1.0,
                            _ => cxy * cxy / (vx * vy),
                        }
                    }
                    _ => return Err(gds("wish_list")),
                };
                if d.desc.is_dec() { Value::Dec(Dec::from_f64(r)) } else { Value::Double(r) }
            }
        })
    }
}
fn enc(v: &Value, s: &Sess) -> Vec<u8> {
    match v {
        Value::Str(t) => crate::charset::encode(s.cs, t).unwrap_or_else(|| t.as_bytes().to_vec()),
        v => v.bytes(s),
    }
}

/// Avalia as janelas e devolve os registros com uma coluna extra: a saída das funções.
pub fn windows(a: &Att, f: &mut Frame, rows: Vec<Saved>, wins: &[WinC], slots: &[Slot]) -> Res<Vec<Saved>> {
    let n = rows.len();
    let mut out: Vec<Vec<Value>> = vec![vec![Value::Null; wins.len()]; n];
    let load = |f: &mut Frame, r: &Saved| {
        for (i, x) in slots.iter().zip(r) {
            f.slots[*i] = x.clone();
        }
    };
    let mut order: Vec<usize> = (0..n).collect();
    for (w, c) in wins.iter().enumerate() {
        let mut parts = vec![];
        let mut keys = vec![];
        for r in &rows {
            load(f, r);
            let mut p = vec![];
            for (e, class) in &c.partition {
                let v = a.eval(e, f)?;
                push_key(&mut p, &v, *class);
            }
            parts.push(p);
            keys.push(sort_bytes(a, f, &c.order)?);
        }
        order.sort_by(|x, y| parts[*x].cmp(&parts[*y]).then_with(|| keys[*x].cmp(&keys[*y])));
        let mut i = 0;
        while i < n {
            a.check_cancel()?;
            let mut j = i + 1;
            while j < n && parts[order[j]] == parts[order[i]] {
                j += 1;
            }
            let p = &order[i..j];
            partition(a, f, c, p, &rows, &keys, &load, &mut |k, v| out[k][w] = v)?;
            i = j;
        }
    }
    let mut rows: Vec<Option<Saved>> = rows.into_iter().map(Some).collect();
    Ok(order
        .into_iter()
        .filter_map(|i| {
            let mut r = rows[i].take()?;
            r.push(Some(Rec::of(std::mem::take(&mut out[i]))));
            Some(r)
        })
        .collect())
}

#[allow(clippy::too_many_arguments)]
fn partition(
    a: &Att, f: &mut Frame, c: &WinC, p: &[usize], rows: &[Saved], keys: &[Vec<u8>], load: &dyn Fn(&mut Frame, &Saved),
    put: &mut dyn FnMut(usize, Value),
) -> Res<()> {
    let n = p.len();
    // Limites do grupo de pares de cada posição.
    let mut peers = vec![(0, 0); n];
    let mut i = 0;
    while i < n {
        let mut j = i + 1;
        while j < n && keys[p[j]] == keys[p[i]] {
            j += 1;
        }
        peers[i..j].fill((i, j));
        i = j;
    }
    let arg = |f: &mut Frame, k: usize, x: usize| -> Res<Value> {
        load(f, &rows[p[k]]);
        a.eval(&c.agg.args[x], f)
    };
    let name = c.agg.name.as_str();
    match name {
        "ROW_NUMBER" => (0..n).for_each(|i| put(p[i], int(i as i64 + 1))),
        "RANK" => (0..n).for_each(|i| put(p[i], int(peers[i].0 as i64 + 1))),
        "DENSE_RANK" => {
            let mut r = 0;
            for i in 0..n {
                r += (peers[i].0 == i) as i64;
                put(p[i], int(r));
            }
        }
        "PERCENT_RANK" => (0..n).for_each(|i| put(p[i], Value::Double(if n < 2 { 0.0 } else { peers[i].0 as f64 / (n - 1) as f64 }))),
        "CUME_DIST" => (0..n).for_each(|i| put(p[i], Value::Double(peers[i].1 as f64 / n as f64))),
        "NTILE" => {
            let b = arg(f, 0, 0)?.to_i64()?;
            if b <= 0 {
                return Err(gds("sysf_argnmustbe_positive").n(1).s("NTILE"));
            }
            let (b, q, r) = (b as usize, n / b as usize, n % b as usize);
            for i in 0..n {
                let big = r * (q + 1);
                let t = if i < big { i / (q + 1) } else { r + (i - big) / q.max(1) };
                put(p[i], int(t.min(b - 1) as i64 + 1));
            }
        }
        "LAG" | "LEAD" => {
            for i in 0..n {
                let off = if c.agg.args.len() > 1 { arg(f, i, 1)?.to_i64()? } else { 1 };
                if off < 0 {
                    return Err(gds("sysf_argnmustbe_nonneg").n(2).s(name));
                }
                let k = if name == "LAG" { i as i64 - off } else { i as i64 + off };
                let v = if (0..n as i64).contains(&k) {
                    arg(f, k as usize, 0)?
                } else if c.agg.args.len() > 2 {
                    arg(f, i, 2)?
                } else {
                    Value::Null
                };
                put(p[i], v);
            }
        }
        _ => {
            let whole = matches!(c.start, BoundC::UnboundedPreceding) && c.exclude == Exclude::None && !matches!(name, "FIRST_VALUE" | "LAST_VALUE" | "NTH_VALUE");
            let mut acc = Acc::new(&c.agg);
            let mut done = 0;
            let mut last: Option<(usize, Value)> = None;
            // Valores da chave de ordenação, para RANGE com deslocamento.
            let offs = |b: &BoundC| matches!(b, BoundC::Preceding(_) | BoundC::Following(_));
            let mut kv = vec![];
            if !c.rows && (offs(&c.start) || offs(&c.end)) {
                for k in p {
                    load(f, &rows[*k]);
                    kv.push(a.eval(&c.order[0].expr, f)?);
                }
            }
            for i in 0..n {
                load(f, &rows[p[i]]);
                let mut pos = |b: &BoundC, end: bool| -> Res<usize> {
                    let (e, sign) = match b {
                        BoundC::UnboundedPreceding => return Ok(0),
                        BoundC::UnboundedFollowing => return Ok(n),
                        BoundC::Current if c.rows => return Ok(i + end as usize),
                        BoundC::Current => return Ok(if end { peers[i].1 } else { peers[i].0 }),
                        BoundC::Preceding(e) => (e, -1i64),
                        BoundC::Following(e) => (e, 1),
                    };
                    let v = a.eval(e, f)?;
                    if v.is_null() || v.to_f64()? < 0.0 {
                        return Err(gds("window_frame_value_invalid"));
                    }
                    if c.rows {
                        let k = i as i64 + sign * v.to_i64()? + end as i64;
                        return Ok(k.clamp(0, n as i64) as usize);
                    }
                    if kv[i].is_null() {
                        return Ok(if end { peers[i].1 } else { peers[i].0 });
                    }
                    let desc = c.order[0].desc;
                    let op = if (sign < 0) != desc { Op::Sub } else { Op::Add };
                    let lim = match &kv[i] {
                        x @ (Value::Int(..) | Value::Double(_) | Value::Dec(_)) => arith(op, x, &v, &Desc::new(if matches!((x, &v), (Value::Int(..), Value::Int(..))) { Ty::Dec34 } else { Ty::Double }))?,
                        x => arith_dt(op, x, &v)?,
                    };
                    let inside = |x: &Value| {
                        if x.is_null() {
                            return c.order[0].nulls_first;
                        }
                        let o = compare(x, &lim, Default::default());
                        let o = if desc { o.reverse() } else { o };
                        if end { o.is_le() } else { o.is_lt() }
                    };
                    Ok(kv.partition_point(inside))
                };
                let (lo, hi) = (pos(&c.start, false)?, pos(&c.end, true)?);
                let hi = hi.max(lo);
                if whole {
                    if last.as_ref().is_none_or(|l| l.0 != hi) || hi == 0 {
                        while done < hi {
                            load(f, &rows[p[done]]);
                            acc.step(a, f, &c.agg)?;
                            done += 1;
                        }
                        last = Some((hi, acc.finish(&c.agg)?));
                    }
                    put(p[i], last.as_ref().map_or(Value::Null, |l| l.1.clone()));
                    continue;
                }
                let keep = |k: &usize| match c.exclude {
                    Exclude::None => true,
                    Exclude::Current => *k != i,
                    Exclude::Group => !(peers[i].0..peers[i].1).contains(k),
                    Exclude::Ties => *k == i || !(peers[i].0..peers[i].1).contains(k),
                };
                let mut frame = (lo..hi).filter(keep);
                let hit = match name {
                    "FIRST_VALUE" => frame.next(),
                    "LAST_VALUE" => frame.next_back(),
                    "NTH_VALUE" => {
                        let k = a.eval(&c.agg.args[1], f)?;
                        let k = if k.is_null() { 0 } else { k.to_i64()? };
                        if k <= 0 {
                            return Err(gds("sysf_argnmustbe_positive").n(2).s(name));
                        }
                        if c.from_last { frame.nth_back(k as usize - 1) } else { frame.nth(k as usize - 1) }
                    }
                    _ => {
                        let mut acc = Acc::new(&c.agg);
                        for k in frame {
                            load(f, &rows[p[k]]);
                            acc.step(a, f, &c.agg)?;
                        }
                        put(p[i], acc.finish(&c.agg)?);
                        continue;
                    }
                };
                let v = match hit {
                    Some(k) => arg(f, k, 0)?,
                    None => Value::Null,
                };
                put(p[i], v);
            }
        }
    }
    Ok(())
}
