//! RSA: chaves em DER (PKCS#1), OAEP, PSS e PKCS#1 v1.5.

use super::{err, xor, Res};
use num_bigint::BigUint;
use num_traits::{One, Zero};
use sha2::Digest;

const E: u32 = 65537;

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Hash {
    Md5,
    Sha1,
    Sha256,
    Sha512,
}
impl Hash {
    pub fn parse(s: &str) -> Option<Hash> {
        Some(match s {
            "MD5" => Hash::Md5,
            "SHA1" => Hash::Sha1,
            "SHA256" => Hash::Sha256,
            "SHA512" => Hash::Sha512,
            _ => return None,
        })
    }
    pub fn size(self) -> usize {
        match self {
            Hash::Md5 => 16,
            Hash::Sha1 => 20,
            Hash::Sha256 => 32,
            Hash::Sha512 => 64,
        }
    }
    fn digest(self, parts: &[&[u8]]) -> Vec<u8> {
        fn go<D: Digest>(p: &[&[u8]]) -> Vec<u8> {
            p.iter().fold(D::new(), |d, x| d.chain_update(x)).finalize().to_vec()
        }
        match self {
            Hash::Md5 => go::<md5::Md5>(parts),
            Hash::Sha1 => go::<sha1::Sha1>(parts),
            Hash::Sha256 => go::<sha2::Sha256>(parts),
            Hash::Sha512 => go::<sha2::Sha512>(parts),
        }
    }
    /// Identificador do algoritmo em DER, com etiqueta e tamanho.
    fn oid(self) -> &'static [u8] {
        match self {
            Hash::Md5 => &[6, 8, 0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 2, 5],
            Hash::Sha1 => &[6, 5, 0x2b, 0x0e, 3, 2, 0x1a],
            Hash::Sha256 => &[6, 9, 0x60, 0x86, 0x48, 1, 0x65, 3, 4, 2, 1],
            Hash::Sha512 => &[6, 9, 0x60, 0x86, 0x48, 1, 0x65, 3, 4, 2, 3],
        }
    }
    /// Máscara MGF1.
    fn mgf1(self, seed: &[u8], n: usize) -> Vec<u8> {
        let mut v = vec![];
        for i in 0u32.. {
            if v.len() >= n {
                break;
            }
            v.extend(self.digest(&[seed, &i.to_be_bytes()]));
        }
        v.truncate(n);
        v
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Padding {
    /// PKCS#1 v1.5.
    V15,
    /// OAEP para cifrar, PSS para assinar.
    V2,
}

struct Private {
    d: BigUint,
    p: BigUint,
    q: BigUint,
    dp: BigUint,
    dq: BigUint,
    qp: BigUint,
}
pub struct Key {
    n: BigUint,
    e: BigUint,
    private: Option<Private>,
}

fn random(n: usize) -> Vec<u8> {
    let mut v = vec![0; n];
    getrandom::fill(&mut v).expect("gerador de números aleatórios do sistema");
    v
}

fn tlv(tag: u8, body: &[u8]) -> Vec<u8> {
    let mut v = vec![tag];
    if body.len() < 128 {
        v.push(body.len() as u8);
    } else {
        let l = body.len().to_be_bytes();
        let l = &l[l.iter().position(|b| *b != 0).unwrap_or(0)..];
        v.push(0x80 | l.len() as u8);
        v.extend(l);
    }
    v.extend(body);
    v
}
fn integer(x: &BigUint) -> Vec<u8> {
    let mut b = x.to_bytes_be();
    if b[0] & 0x80 != 0 {
        b.insert(0, 0);
    }
    tlv(2, &b)
}
/// Lê um elemento com a etiqueta pedida e avança.
fn read<'a>(b: &mut &'a [u8], tag: u8) -> Option<&'a [u8]> {
    let (h, mut r) = b.split_at_checked(2)?;
    if h[0] != tag {
        return None;
    }
    let mut n = h[1] as usize;
    if n >= 0x80 {
        let l = n & 0x7f;
        if l == 0 || l > 4 {
            return None;
        }
        let (x, y) = r.split_at_checked(l)?;
        n = x.iter().fold(0, |a, b| a << 8 | *b as usize);
        r = y;
    }
    let (body, rest) = r.split_at_checked(n)?;
    *b = rest;
    Some(body)
}
fn read_int(b: &mut &[u8]) -> Option<BigUint> {
    let x = read(b, 2)?;
    // Negativo ou vazio não serve em nenhuma posição de uma chave.
    (!x.is_empty() && x[0] < 0x80).then(|| BigUint::from_bytes_be(x))
}

const SMALL: [u32; 53] = [
    3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
    211, 223, 227, 229, 233, 239, 241, 251,
];

/// Miller-Rabin com bases aleatórias; `n` é ímpar e maior que 2^15.
fn is_prime(n: &BigUint) -> bool {
    if SMALL.iter().any(|p| (n % p).is_zero()) {
        return false;
    }
    let one = BigUint::one();
    let m = n - 1u32;
    let s = m.trailing_zeros().unwrap_or(0);
    let d = &m >> s;
    let len = n.to_bytes_be().len();
    (0..32).all(|_| {
        let a = BigUint::from_bytes_be(&random(len)) % (n - 3u32) + 2u32;
        let mut x = a.modpow(&d, n);
        if x == one || x == m {
            return true;
        }
        (1..s).any(|_| {
            x = &x * &x % n;
            x == m
        })
    })
}

/// Primo com `len` bytes, os dois bits mais altos ligados e p-1 primo com o expoente.
fn prime(len: usize) -> BigUint {
    loop {
        let mut b = random(len);
        b[0] |= 0xc0;
        b[len - 1] |= 1;
        let p = BigUint::from_bytes_be(&b);
        if !((&p - 1u32) % E).is_zero() && is_prime(&p) {
            return p;
        }
    }
}

impl Key {
    /// Gera uma chave com módulo de `size` bytes.
    pub fn generate(size: usize) -> Res<Key> {
        if size / 2 < 2 {
            return Err(err::PRIME);
        }
        let one = BigUint::one();
        loop {
            let (p, q) = (prime(size / 2), prime(size / 2));
            if p == q {
                continue;
            }
            let (p1, q1) = (&p - &one, &q - &one);
            // d = e^-1 mod mmc(p-1, q-1)
            let (mut a, mut b) = (p1.clone(), q1.clone());
            while !b.is_zero() {
                (a, b) = (b.clone(), a % b);
            }
            let e = BigUint::from(E);
            let (Some(d), Some(qp)) = (e.modinv(&(&p1 / a * &q1)), q.modinv(&p)) else { continue };
            return Ok(Key { n: &p * &q, e, private: Some(Private { dp: &d % &p1, dq: &d % &q1, d, p, q, qp }) });
        }
    }

    /// Aceita chave privada e pública do PKCS#1 e pública no formato do OpenSSL
    /// (SubjectPublicKeyInfo).
    pub fn import(b: &[u8]) -> Res<Key> {
        Self::parse(b).ok_or(err::PACKET)
    }
    fn parse(mut b: &[u8]) -> Option<Key> {
        let mut s = read(&mut b, 0x30)?;
        if s.first() == Some(&0x30) {
            let mut alg = read(&mut s, 0x30)?;
            if read(&mut alg, 6)? != [0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 1, 1, 1] {
                return None;
            }
            let mut bits = read(&mut s, 3)?.strip_prefix(&[0])?;
            s = read(&mut bits, 0x30)?;
        }
        let first = read_int(&mut s)?;
        if !first.is_zero() {
            return (!first.is_one()).then_some(Key { n: first, e: read_int(&mut s)?, private: None });
        }
        let mut i = || read_int(&mut s);
        let (n, e) = (i()?, i()?);
        let private = Private { d: i()?, p: i()?, q: i()?, dp: i()?, dq: i()?, qp: i()? };
        (!n.is_zero()).then_some(Key { n, e, private: Some(private) })
    }

    pub fn export_private(&self) -> Option<Vec<u8>> {
        let k = self.private.as_ref()?;
        let v = [&BigUint::zero(), &self.n, &self.e, &k.d, &k.p, &k.q, &k.dp, &k.dq, &k.qp].map(integer);
        Some(tlv(0x30, &v.concat()))
    }
    pub fn export_public(&self) -> Vec<u8> {
        tlv(0x30, &[integer(&self.n), integer(&self.e)].concat())
    }

    /// Bytes do módulo.
    pub fn size(&self) -> usize {
        (self.n.bits() as usize).div_ceil(8)
    }
    fn fixed(&self, x: BigUint) -> Vec<u8> {
        let b = x.to_bytes_be();
        let mut v = vec![0; self.size().saturating_sub(b.len())];
        v.extend(b);
        v
    }
    fn public_op(&self, m: &[u8]) -> Res<Vec<u8>> {
        let m = BigUint::from_bytes_be(m);
        if m >= self.n {
            return Err(err::SIZE);
        }
        Ok(self.fixed(m.modpow(&self.e, &self.n)))
    }
    fn private_op(&self, c: &[u8]) -> Res<Vec<u8>> {
        let k = self.private.as_ref().ok_or(err::NOT_PRIVATE)?;
        let n = &self.n;
        let c = BigUint::from_bytes_be(c);
        if c >= *n {
            return Err(err::SIZE);
        }
        // Cega a entrada, para o tempo da potência não depender de dados do cliente.
        let (blind, un) = loop {
            let r = BigUint::from_bytes_be(&random(self.size())) % n;
            match r.modinv(n) {
                Some(i) => break (&c * r.modpow(&self.e, n) % n, i),
                None if n.bits() < 16 => break (c.clone(), BigUint::one()),
                None => {}
            }
        };
        let crt = || {
            let (p, q) = (&k.p, &k.q);
            if p.is_zero() || q.is_zero() {
                return None;
            }
            let a = (&blind % p).modpow(&k.dp, p);
            let b = (&blind % q).modpow(&k.dq, q);
            let h = (a + p - &b % p) * &k.qp % p;
            let m = b + h * q;
            // Um erro de cálculo no atalho revelaria os primos.
            (m.modpow(&self.e, n) == blind).then_some(m)
        };
        let m = crt().unwrap_or_else(|| blind.modpow(&k.d, n));
        Ok(self.fixed(m * un % n))
    }

    pub fn encrypt(&self, d: &[u8], label: &[u8], h: Hash, pad: Padding) -> Res<Vec<u8>> {
        let k = self.size();
        if pad == Padding::V15 {
            if d.len() + 11 > k {
                return Err(err::SIZE);
            }
            let mut ps = random(k - 3 - d.len());
            for b in &mut ps {
                while *b == 0 {
                    *b = random(1)[0];
                }
            }
            return self.public_op(&[&[0, 2], &ps[..], &[0], d].concat());
        }
        let hl = h.size();
        if d.len() + 2 * hl + 2 > k {
            return Err(err::SIZE);
        }
        let mut db = [&h.digest(&[label])[..], &vec![0; k - d.len() - 2 * hl - 2], &[1], d].concat();
        let mut seed = random(hl);
        xor(&mut db, &h.mgf1(&seed, k - hl - 1));
        xor(&mut seed, &h.mgf1(&db, hl));
        self.public_op(&[&[0], &seed[..], &db].concat())
    }

    pub fn decrypt(&self, d: &[u8], label: &[u8], h: Hash, pad: Padding) -> Res<Vec<u8>> {
        let k = self.size();
        if d.len() != k {
            return Err(err::PACKET);
        }
        let mut m = self.private_op(d)?;
        if pad == Padding::V15 {
            let z = m.iter().skip(2).position(|b| *b == 0).ok_or(err::PACKET)?;
            if m[..2] != [0, 2] || z < 8 {
                return Err(err::PACKET);
            }
            return Ok(m.split_off(z + 3));
        }
        let hl = h.size();
        if k < 2 * hl + 2 {
            return Err(err::SIZE);
        }
        let (seed, db) = m[1..].split_at_mut(hl);
        xor(seed, &h.mgf1(db, hl));
        xor(db, &h.mgf1(seed, k - hl - 1));
        // Todos os testes são feitos antes de responder, para não revelar qual falhou.
        let rest = &db[hl..];
        let one = rest.iter().position(|b| *b != 0);
        let ok = (db[..hl] == h.digest(&[label])[..]) & one.is_some_and(|i| rest[i] == 1);
        let out = rest[one.unwrap_or(0) + 1..].to_vec();
        if !ok || m[0] != 0 {
            return Err(err::PACKET);
        }
        Ok(out)
    }

    /// DigestInfo: algoritmo e resumo em DER.
    fn digest_info(h: Hash, hash: &[u8], null: &[u8]) -> Vec<u8> {
        tlv(0x30, &[tlv(0x30, &[h.oid(), null].concat()), tlv(4, hash)].concat())
    }
    fn v15_signed(&self, info: &[u8]) -> Res<Vec<u8>> {
        let k = self.size();
        if info.len() > k {
            return Err(err::BUFFER);
        }
        if info.len() + 11 > k {
            return Err(err::SIZE);
        }
        Ok([&[0, 1], &vec![0xff; k - 3 - info.len()][..], &[0], info].concat())
    }

    pub fn sign(&self, hash: &[u8], h: Hash, salt: usize, pad: Padding) -> Res<Vec<u8>> {
        if pad == Padding::V15 {
            return self.private_op(&self.v15_signed(&Self::digest_info(h, hash, &[5, 0]))?);
        }
        let bits = self.n.bits() as usize - 1;
        let (k, hl) = (bits.div_ceil(8), h.size());
        if k < hl + salt + 2 {
            return Err(err::SIZE);
        }
        let salt = random(salt);
        let hm = h.digest(&[&[0; 8], hash, &salt]);
        let mut db = [&vec![0; k - salt.len() - hl - 2][..], &[1], &salt].concat();
        xor(&mut db, &h.mgf1(&hm, k - hl - 1));
        db[0] &= 0xff >> (8 * k - bits);
        self.private_op(&[&db[..], &hm, &[0xbc]].concat())
    }

    pub fn verify(&self, hash: &[u8], sig: &[u8], h: Hash, salt: usize, pad: Padding) -> bool {
        if sig.len() != self.size() {
            return false;
        }
        let Ok(m) = self.public_op(sig) else { return false };
        if pad == Padding::V15 {
            // Compara com a codificação esperada inteira, com e sem o parâmetro nulo.
            return [&[5, 0][..], &[]].iter().any(|null| self.v15_signed(&Self::digest_info(h, hash, null)).is_ok_and(|x| x == m));
        }
        let bits = self.n.bits() as usize - 1;
        let (k, hl) = (bits.div_ceil(8), h.size());
        let m = &m[self.size() - k..];
        if k < hl + salt + 2 || m[k - 1] != 0xbc {
            return false;
        }
        let (db, hm) = m[..k - 1].split_at(k - hl - 1);
        let top = 0xffu8 >> (8 * k - bits);
        if db[0] & !top != 0 {
            return false;
        }
        let mut db = db.to_vec();
        xor(&mut db, &h.mgf1(hm, k - hl - 1));
        db[0] &= top;
        let (ps, s) = db.split_at(k - salt - hl - 2);
        ps.iter().all(|b| *b == 0) && s[0] == 1 && h.digest(&[&[0; 8], hash, &s[1..]]) == hm
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ida_e_volta() {
        // Módulo com 8n e 8n+1 bits muda o tamanho do bloco do PSS; 129 dá primos de 64 bytes.
        for size in [128, 129] {
            let k = Key::generate(size).unwrap();
            assert_eq!(k.size(), 128);
            let k = Key::import(&k.export_private().unwrap()).unwrap();
            let p = Key::import(&k.export_public()).unwrap();
            for pad in [Padding::V2, Padding::V15] {
                for h in [Hash::Md5, Hash::Sha1, Hash::Sha256] {
                    let c = p.encrypt(b"abc", b"l", h, pad).unwrap();
                    assert_eq!(k.decrypt(&c, b"l", h, pad).unwrap(), b"abc");
                    if pad == Padding::V2 {
                        assert_eq!(k.decrypt(&c, b"m", h, pad), Err(err::PACKET));
                    }
                    assert_eq!(p.decrypt(&c, b"l", h, pad), Err(err::NOT_PRIVATE));
                    let s = k.sign(b"resumo", h, 8, pad).unwrap();
                    assert!(p.verify(b"resumo", &s, h, 8, pad));
                    assert!(!p.verify(b"resumO", &s, h, 8, pad));
                    if pad == Padding::V2 {
                        assert!(!p.verify(b"resumo", &s, h, 9, pad));
                    }
                }
            }
            assert_eq!(p.encrypt(&[0; 63], b"", Hash::Sha256, Padding::V2), Err(err::SIZE));
            assert_eq!(k.decrypt(&[0xff; 128], b"", Hash::Sha256, Padding::V2), Err(err::SIZE));
        }
    }

    #[test]
    fn chaves_invalidas() {
        for b in [&b""[..], b"abc", &[0x30, 0x84, 0xff, 0xff, 0xff, 0xff], &[0x30, 3, 2, 1, 1], &[0x30, 3, 2, 1, 0]] {
            assert!(Key::import(b).is_err());
        }
        assert!(matches!(Key::generate(3), Err(err::PRIME)));
        // Primos nulos na chave: usa o expoente d, sem dividir por zero.
        let mut k = Key::generate(64).unwrap();
        let s = k.private.as_mut().unwrap();
        (s.p, s.q) = (BigUint::zero(), BigUint::zero());
        let c = k.encrypt(b"oi", b"", Hash::Sha1, Padding::V15).unwrap();
        assert_eq!(k.decrypt(&c, b"", Hash::Sha1, Padding::V15).unwrap(), b"oi");
    }
}
