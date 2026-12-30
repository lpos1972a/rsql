//! Colunas ARRAY: tipo, valor guardado e a linguagem de descrição de fatias (SDL) do protocolo.
//!
//! O valor é um `Blob` de subtipo reservado, com as dimensões seguidas dos elementos. Assim ele
//! passa por gravação, versões e leitura sob demanda sem tratamento próprio.
use crate::error::{Error, Res, gds};
use crate::store::{Rd, put_row};
use crate::value::{Blob, Desc, Ty, Value};
use crate::wire::Fmt;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::sync::{Arc, Mutex, PoisonError};

/// Subtipo de blob que marca o valor de um array. Não pode ser declarado em SQL.
pub const SUB: i16 = i16::MIN;
/// Elementos aceitos em um único valor.
pub const MAX_ELEMENTS: u64 = 1 << 24;

pub type Dims = Vec<(i32, i32)>;

#[derive(Debug, PartialEq, Serialize, Deserialize)]
pub struct ArrayInfo {
    pub elem: Desc,
    pub dims: Dims,
}
/// Tipo de array. Os tipos distintos ficam em uma tabela do processo, para que `Desc` siga `Copy`.
#[derive(Clone, Copy)]
pub struct ArrayTy(&'static ArrayInfo);

impl ArrayTy {
    pub fn new(elem: Desc, dims: Dims) -> ArrayTy {
        static KNOWN: Mutex<Option<HashMap<String, &'static ArrayInfo>>> = Mutex::new(None);
        let key = format!("{elem:?}{dims:?}");
        let mut k = KNOWN.lock().unwrap_or_else(PoisonError::into_inner);
        ArrayTy(k.get_or_insert_default().entry(key).or_insert_with(|| Box::leak(Box::new(ArrayInfo { elem, dims }))))
    }
}
impl std::ops::Deref for ArrayTy {
    type Target = ArrayInfo;
    fn deref(&self) -> &ArrayInfo {
        self.0
    }
}
impl PartialEq for ArrayTy {
    fn eq(&self, o: &ArrayTy) -> bool {
        std::ptr::eq(self.0, o.0)
    }
}
impl Eq for ArrayTy {}
impl std::fmt::Debug for ArrayTy {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}
impl Serialize for ArrayTy {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        self.0.serialize(s)
    }
}
impl<'de> Deserialize<'de> for ArrayTy {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<ArrayTy, D::Error> {
        ArrayInfo::deserialize(d).map(|i| ArrayTy::new(i.elem, i.dims))
    }
}

/// Confere as dimensões declaradas.
pub fn check_dims(d: &[(i32, i32)]) -> Res<()> {
    if d.len() > 16 {
        return Err(gds("sqlerr").n(-604).gds("dsql_max_arr_dim_exceeded"));
    }
    if d.iter().any(|(l, u)| l >= u) {
        return Err(gds("sqlerr").n(-604).gds("dsql_arr_range_error"));
    }
    Ok(())
}
pub(crate) fn count(d: &[(i32, i32)]) -> u64 {
    d.iter().fold(1u64, |n, (l, u)| n.saturating_mul((*u as i64 - *l as i64 + 1).max(0) as u64))
}
/// Posição de um elemento; a última dimensão varia mais rápido.
fn offset(dims: &[(i32, i32)], at: &[i64]) -> Res<usize> {
    if dims.len() != at.len() {
        return Err(gds("invalid_dimension").n(dims.len() as i32).n(at.len() as i32));
    }
    let mut o = 0;
    for ((l, u), i) in dims.iter().zip(at) {
        if *i < *l as i64 || *i > *u as i64 {
            return Err(gds("ss_out_of_bounds").s(i.to_string()).s(l.to_string()).s(u.to_string()));
        }
        o = o * (*u as i64 - *l as i64 + 1) as usize + (*i - *l as i64) as usize;
    }
    Ok(o)
}

pub(crate) fn encode(dims: &[(i32, i32)], v: &[Value]) -> Res<Arc<Blob>> {
    let mut b = vec![dims.len() as u8];
    for (l, u) in dims {
        b.extend(l.to_le_bytes());
        b.extend(u.to_le_bytes());
    }
    put_row(&mut b, v)?;
    Ok(Blob::make(SUB, 0, b))
}
fn decode(b: &Blob) -> Res<(Dims, Arc<[Value]>)> {
    let data = b.data()?;
    let mut r = Rd(&data);
    let mut get = || {
        let n = r.u8()?;
        let dims = (0..n).map(|_| Some((r.u32()? as i32, r.u32()? as i32))).collect::<Option<Dims>>()?;
        Some((dims, r.row_with(&mut |_, _, _, _| None)?))
    };
    get().ok_or_else(|| gds("bad_segstr_id"))
}
/// Os elementos nas posições de `dims`, e se o array tinha mesmo esses limites. Um valor copiado de
/// outra coluna pode ter outros: o que falta fica zerado, e o que sobra sai.
pub(crate) fn fitted(b: &Blob, dims: &[(i32, i32)], elem: &Desc) -> Res<(Vec<Value>, bool)> {
    let (own, v) = decode(b)?;
    if own == dims {
        return Ok((v.to_vec(), true));
    }
    let mut out = Vec::with_capacity(count(dims) as usize);
    let mut at: Vec<i64> = dims.iter().map(|d| d.0 as i64).collect();
    for _ in 0..count(dims) {
        out.push(offset(&own, &at).ok().and_then(|i| v.get(i).cloned()).unwrap_or_else(|| zero(elem)));
        for (i, (l, u)) in at.iter_mut().zip(dims).rev() {
            if *i < *u as i64 {
                *i += 1;
                break;
            }
            *i = *l as i64;
        }
    }
    Ok((out, false))
}
/// Um elemento; NULL no array ou em algum índice dá NULL.
pub fn element(v: &Value, at: &[Value]) -> Res<Value> {
    let Value::Blob(b) = v else { return Ok(Value::Null) };
    let mut ix = Vec::with_capacity(at.len());
    for i in at {
        match i {
            Value::Int(n, _) => ix.push(*n as i64),
            _ => return Ok(Value::Null),
        }
    }
    let (dims, v) = decode(b)?;
    v.get(offset(&dims, &ix)?).cloned().ok_or_else(|| gds("bad_segstr_id"))
}

/// Conteúdo de um elemento ainda não gravado.
fn zero(d: &Desc) -> Value {
    match d.ty {
        Ty::Bool => Value::Bool(false),
        Ty::Float | Ty::Double => Value::Double(0.0),
        Ty::Dec16 | Ty::Dec34 => Value::Dec(crate::decimal::Dec::Num(0, 0)),
        Ty::Text(n) if d.cs == crate::charset::OCTETS => Value::Bytes(vec![0; n as usize].into()),
        Ty::Text(n) => Value::Str("\0".repeat(n as usize).into()),
        Ty::Varying(_) if d.cs == crate::charset::OCTETS => Value::Bytes(Vec::new().into()),
        Ty::Varying(_) => Value::Str("".into()),
        Ty::Date => Value::Date(0),
        Ty::Time => Value::Time(0),
        Ty::Timestamp => Value::Ts(0, 0),
        Ty::TimeTz => Value::TimeTz(0, crate::datetime::GMT),
        Ty::TimestampTz => Value::TsTz(0, 0, crate::datetime::GMT),
        _ => Value::Int(0, d.scale),
    }
}

/// Os clientes completam a fatia com zeros, que em um CHAR podem passar do tamanho em caracteres.
pub fn unpad(v: Value, d: &Desc) -> Value {
    match (&v, d.ty) {
        (Value::Str(s), Ty::Text(_)) if s.ends_with('\0') => {
            let t = s.trim_end_matches('\0');
            if t.is_empty() { zero(d) } else { Value::Str(t.into()) }
        }
        _ => v,
    }
}

// ---------------------------------------------------------------- SDL

/// Conta sobre as variáveis dos laços.
#[derive(Debug, Clone)]
enum Num {
    Lit(i64),
    Var(u8),
    Op(u8, Box<Num>, Box<Num>),
    Neg(Box<Num>),
}
/// Descrição de uma fatia: que coluna, que elementos e em que formato.
#[derive(Debug)]
pub struct Sdl {
    pub fmt: Fmt,
    pub relation: String,
    pub field: String,
    loops: Vec<(u8, Num, Num, Num)>,
    subs: Vec<Num>,
}
struct P<'a>(&'a [u8], usize);
impl P<'_> {
    fn u8(&mut self) -> Option<u8> {
        self.1 += 1;
        self.0.get(self.1 - 1).copied()
    }
    fn u16(&mut self) -> Option<u16> {
        Some(self.u8()? as u16 | (self.u8()? as u16) << 8)
    }
    fn text(&mut self) -> Option<String> {
        let n = self.u8()? as usize;
        let s = self.0.get(self.1..self.1 + n)?;
        self.1 += n;
        Some(String::from_utf8_lossy(s).trim_end().to_string())
    }
    fn num(&mut self, depth: u8) -> Option<Num> {
        if depth > 16 {
            return None;
        }
        Some(match self.u8()? {
            7 => Num::Var(self.u8()?),
            9 => Num::Lit(self.u8()? as i8 as i64),
            10 => Num::Lit(self.u16()? as i16 as i64),
            11 => Num::Lit((self.u16()? as u32 | (self.u16()? as u32) << 16) as i32 as i64),
            o @ 13..=16 => {
                let a = self.num(depth + 1)?;
                Num::Op(o, Box::new(a), Box::new(self.num(depth + 1)?))
            }
            17 => Num::Neg(Box::new(self.num(depth + 1)?)),
            _ => return None,
        })
    }
    fn sdl(&mut self) -> Option<Sdl> {
        if self.u8()? != 1 {
            return None;
        }
        let mut s = Sdl { fmt: Fmt { blr: 0, len: 0, scale: 0, cs: 0 }, relation: String::new(), field: String::new(), loops: vec![], subs: vec![] };
        loop {
            match self.u8()? {
                255 => break,
                2 => s.relation = self.text()?,
                4 => s.field = self.text()?,
                6 => {
                    if self.u8()? != 1 {
                        return None;
                    }
                    s.fmt.blr = self.u8()?;
                    match s.fmt.blr {
                        14 | 37 | 40 => s.fmt.len = self.u16()? as usize,
                        15 | 38 | 41 => {
                            s.fmt.cs = self.u16()? as u8;
                            s.fmt.len = self.u16()? as usize;
                        }
                        7 | 8 | 16 | 26 => s.fmt.scale = self.u8()? as i8,
                        10..=13 | 23..=25 | 27..=31 | 35 => {}
                        _ => return None,
                    }
                }
                o @ 33..=35 => {
                    let v = self.u8()?;
                    let lo = if o == 35 { Num::Lit(1) } else { self.num(0)? };
                    let hi = self.num(0)?;
                    let step = if o == 33 { self.num(0)? } else { Num::Lit(1) };
                    s.loops.push((v, lo, hi, step));
                }
                36 => {
                    // Um elemento por volta: `element 1, scalar campo, índices`.
                    if self.u8()? != 1 || self.u8()? != 8 {
                        return None;
                    }
                    self.u8()?;
                    let n = self.u8()?;
                    s.subs = (0..n).map(|_| self.num(0)).collect::<Option<_>>()?;
                }
                // begin e end só agrupam.
                31 | 32 => {}
                _ => return None,
            }
        }
        (s.fmt.blr != 0 && !s.subs.is_empty() && s.loops.len() <= 16).then_some(s)
    }
}
fn eval(n: &Num, v: &[i64; 256]) -> Option<i64> {
    Some(match n {
        Num::Lit(x) => *x,
        Num::Var(i) => v[*i as usize],
        Num::Neg(a) => eval(a, v)?.checked_neg()?,
        Num::Op(o, a, b) => {
            let (a, b) = (eval(a, v)?, eval(b, v)?);
            match o {
                13 => a.checked_add(b)?,
                14 => a.checked_sub(b)?,
                15 => a.checked_mul(b)?,
                _ => a.checked_div(b)?,
            }
        }
    })
}
impl Sdl {
    pub fn parse(b: &[u8]) -> Res<Sdl> {
        let mut p = P(b, 0);
        p.sdl().ok_or_else(|| gds("invalid_sdl").n(p.1.saturating_sub(1) as i32))
    }
    /// Bytes de um elemento no buffer do cliente.
    pub fn stride(&self) -> usize {
        let f = &self.fmt;
        match f.blr {
            14 | 15 => f.len,
            37 | 38 => f.len + 2,
            40 | 41 => f.len,
            23 => 1,
            7 => 2,
            8 | 10 | 12 | 13 => 4,
            25 | 26 => 16,
            29 | 30 => 12,
            31 => 16,
            _ => 8,
        }
        .max(1)
    }
    /// Posições dos elementos da fatia, na ordem em que trafegam; `max` é quantos cabem no buffer.
    fn positions(&self, dims: &[(i32, i32)], max: usize) -> Res<Vec<usize>> {
        let bad = || gds("invalid_sdl").n(0);
        let mut v = [0i64; 256];
        let mut out = vec![];
        self.walk(&self.loops, &mut v, &mut |v| {
            if out.len() >= max {
                return Err(gds("out_of_bounds"));
            }
            let at = self.subs.iter().map(|s| eval(s, v)).collect::<Option<Vec<_>>>().ok_or_else(bad)?;
            out.push(offset(dims, &at)?);
            Ok(())
        })?;
        Ok(out)
    }
    fn walk(&self, l: &[(u8, Num, Num, Num)], v: &mut [i64; 256], f: &mut dyn FnMut(&[i64; 256]) -> Res<()>) -> Res<()> {
        let Some(((var, lo, hi, step), rest)) = l.split_first() else { return f(v) };
        let get = |n, v: &_| -> Res<i64> { eval(n, v).ok_or_else(|| gds("invalid_sdl").n(0)) };
        let (lo, hi, step) = (get(lo, v)?, get(hi, v)?, get(step, v)?);
        if step <= 0 {
            return Err(gds("invalid_sdl").n(0));
        }
        let mut i = lo;
        while i <= hi {
            v[*var as usize] = i;
            self.walk(rest, v, f)?;
            i += step;
        }
        Ok(())
    }
    /// Elementos pedidos de um array guardado.
    pub fn get(&self, b: &Blob, bytes: usize) -> Res<Vec<Value>> {
        if b.sub != SUB {
            return Err(gds("bad_segstr_id"));
        }
        let (dims, v) = decode(b)?;
        self.positions(&dims, bytes / self.stride())?.into_iter().map(|i| v.get(i).cloned().ok_or_else(|| gds("bad_segstr_id"))).collect()
    }
    /// Array com a fatia aplicada sobre `old`, ou sobre um array em branco.
    pub fn put(&self, ty: ArrayTy, old: Option<&Blob>, new: Vec<Value>) -> Res<Arc<Blob>> {
        let (dims, mut all) = match old {
            Some(b) if b.sub != SUB => return Err(gds("bad_segstr_id")),
            Some(b) => {
                let (d, v) = decode(b)?;
                (d, v.to_vec())
            }
            None => {
                let n = count(&ty.dims);
                if n > MAX_ELEMENTS {
                    return Err(too_big());
                }
                (ty.dims.clone(), vec![zero(&ty.elem); n as usize])
            }
        };
        for (i, v) in self.positions(&dims, new.len())?.into_iter().zip(new) {
            all[i] = v;
        }
        encode(&dims, &all)
    }
}
fn too_big() -> Error {
    gds("imp_exc").gds("blktoobig")
}

#[cfg(test)]
mod tests {
    use super::*;
    fn sdl(dims: &[(i8, i8)]) -> Vec<u8> {
        let mut b = vec![1, 6, 1, 8, 0, 2, 1, b'T', 4, 1, b'A'];
        for (i, (l, u)) in dims.iter().enumerate() {
            b.extend([34, i as u8, 9, *l as u8, 9, *u as u8]);
        }
        b.extend([36, 1, 8, 0, dims.len() as u8]);
        (0..dims.len()).for_each(|i| b.extend([7, i as u8]));
        b.push(255);
        b
    }
    #[test]
    fn slices() {
        let ty = ArrayTy::new(Desc::new(Ty::Long), vec![(-1, 1), (1, 2)]);
        assert_eq!(ty, ArrayTy::new(Desc::new(Ty::Long), vec![(-1, 1), (1, 2)]));
        let n = |v: &[i128]| v.iter().map(|x| Value::Int(*x, 0)).collect::<Vec<_>>();
        let part = Sdl::parse(&sdl(&[(0, 1), (2, 2)])).unwrap();
        assert_eq!((part.relation.as_str(), part.field.as_str(), part.stride()), ("T", "A", 4));
        let b = part.put(ty, None, n(&[7, 8])).unwrap();
        let all = Sdl::parse(&sdl(&[(-1, 1), (1, 2)])).unwrap();
        assert_eq!(all.get(&b, 1000).unwrap(), n(&[0, 0, 0, 7, 0, 8]));
        assert!(all.get(&b, 12).is_err());
        let b = part.put(ty, Some(&b), n(&[1, 8])).unwrap();
        let v = Value::Blob(b.clone());
        assert_eq!(element(&v, &n(&[0, 2])).unwrap(), Value::Int(1, 0));
        assert_eq!(element(&v, &[Value::Null, Value::Int(9, 0)]).unwrap(), Value::Null);
        assert!(element(&v, &n(&[2, 1])).is_err() && element(&v, &n(&[1])).is_err());
        assert!(Sdl::parse(&sdl(&[(0, 5), (1, 2)])).unwrap().get(&b, 1000).is_err());
    }
    #[test]
    fn broken_sdl() {
        let ok = sdl(&[(0, 1), (2, 2)]);
        for i in 0..ok.len() {
            assert!(Sdl::parse(&ok[..i]).is_err());
            for x in [0, 7, 36, 255] {
                let mut b = ok.clone();
                b[i] = x;
                let _ = Sdl::parse(&b).map(|s| s.positions(&[(0, 1), (0, 3)], 100));
            }
        }
    }
}
