//! Cifras de bloco. AES, Blowfish e Twofish vêm da RustCrypto; as demais não têm
//! implementação mantida em Rust e estão aqui.

use super::tables::*;
use super::{err, Res};
use aes::cipher::{generic_array::GenericArray, BlockCipher, BlockDecrypt, BlockEncrypt, KeyInit};

pub trait Block {
    fn enc(&self, b: &mut [u8]);
    fn dec(&self, b: &mut [u8]);
}

struct Rc<T>(T);
impl<T: BlockCipher + BlockEncrypt + BlockDecrypt> Block for Rc<T> {
    fn enc(&self, b: &mut [u8]) {
        self.0.encrypt_block(GenericArray::from_mut_slice(b));
    }
    fn dec(&self, b: &mut [u8]) {
        self.0.decrypt_block(GenericArray::from_mut_slice(b));
    }
}

pub fn new(alg: &str, k: &[u8]) -> Res<Box<dyn Block>> {
    let n = k.len();
    fn rc<T: KeyInit + BlockCipher + BlockEncrypt + BlockDecrypt + 'static>(k: &[u8]) -> Res<Box<dyn Block>> {
        Ok(Box::new(Rc(T::new_from_slice(k).map_err(|_| err::KEY)?)))
    }
    let valid = match alg {
        "AES" | "TWOFISH" | "SAFER+" => matches!(n, 16 | 24 | 32),
        "ANUBIS" => (16..=40).contains(&n) && n % 4 == 0,
        "BLOWFISH" => (8..=56).contains(&n),
        "KHAZAD" | "XTEA" => n == 16,
        _ => (8..=128).contains(&n),
    };
    if !valid {
        return Err(err::KEY);
    }
    match alg {
        "AES" => match n {
            16 => rc::<aes::Aes128>(k),
            24 => rc::<aes::Aes192>(k),
            _ => rc::<aes::Aes256>(k),
        },
        "BLOWFISH" => rc::<blowfish::Blowfish>(k),
        "TWOFISH" => rc::<twofish::Twofish>(k),
        "ANUBIS" => Ok(Box::new(Anubis::new(k))),
        "KHAZAD" => Ok(Box::new(Khazad::new(k))),
        "SAFER+" => Ok(Box::new(SaferPlus::new(k))),
        "XTEA" => Ok(Box::new(Xtea::new(k))),
        "RC5" => Ok(Box::new(Rc5(rc_schedule(k, 26)))),
        "RC6" => Ok(Box::new(Rc6(rc_schedule(k, 44)))),
        _ => Err(err::ARG),
    }
}

fn be32(b: &[u8]) -> u32 {
    u32::from_be_bytes(b[..4].try_into().unwrap())
}
fn le32(b: &[u8]) -> u32 {
    u32::from_le_bytes(b[..4].try_into().unwrap())
}
fn words<const N: usize>(b: &[u8], f: fn(&[u8]) -> u32) -> [u32; N] {
    std::array::from_fn(|i| f(&b[i * 4..]))
}
fn put_be(b: &mut [u8], w: &[u32]) {
    b.chunks_mut(4).zip(w).for_each(|(b, w)| b.copy_from_slice(&w.to_be_bytes()));
}
fn put_le(b: &mut [u8], w: &[u32]) {
    b.chunks_mut(4).zip(w).for_each(|(b, w)| b.copy_from_slice(&w.to_le_bytes()));
}

/// Produto em GF(2^8) com o polinômio de Anubis e Khazad (0x11D).
const fn mul(a: u8, mut c: u8) -> u8 {
    let (mut a, mut r) = (a as u16, 0u16);
    while c != 0 {
        if c & 1 != 0 {
            r ^= a;
        }
        a <<= 1;
        if a & 0x100 != 0 {
            a ^= 0x11d;
        }
        c >>= 1;
    }
    r as u8
}

/// S-box seguida da difusão, para o byte mais significativo; as outras posições são
/// permutações, porque a matriz é de Hadamard: H[i][j] = c[i ^ j].
const fn anubis_t() -> [[u32; 256]; 4] {
    let c = [1, 2, 4, 6];
    let mut t = [[0; 256]; 4];
    let mut i = 0;
    while i < 4 * 256 {
        let (k, x) = (i / 256, i % 256);
        let mut j = 0;
        while j < 4 {
            t[k][x] = t[k][x] << 8 | mul(ANUBIS_S[x], c[k ^ j]) as u32;
            j += 1;
        }
        i += 1;
    }
    t
}
static ANUBIS_T: [[u32; 256]; 4] = anubis_t();

struct Anubis {
    ek: Vec<[u32; 4]>,
    dk: Vec<[u32; 4]>,
}
impl Anubis {
    fn new(key: &[u8]) -> Self {
        let mut kappa: Vec<u32> = key.chunks(4).map(be32).collect();
        let n = kappa.len();
        let rounds = 8 + n;
        let mut ek = Vec::with_capacity(rounds + 1);
        for r in 0..=rounds {
            // Coluna j da chave: avaliação do polinômio dos bytes já substituídos.
            ek.push(std::array::from_fn(|j| {
                let s = |w: u32| ANUBIS_S[(w >> (24 - 8 * j)) as usize & 255];
                let mut k = [s(kappa[n - 1]); 4];
                for i in (0..n - 1).rev() {
                    let x = s(kappa[i]);
                    for (b, c) in k.iter_mut().zip([1, 2, 6, 8]) {
                        *b = x ^ mul(*b, c);
                    }
                }
                u32::from_be_bytes(k)
            }));
            if r < rounds {
                let next: Vec<u32> = (0..n).map(|i| (0..4).fold(0, |a, t| a ^ ANUBIS_T[t][(kappa[(i + n - t) % n] >> (24 - 8 * t)) as usize & 255])).collect();
                kappa = next;
                kappa[0] ^= ANUBIS_RC[r];
            }
        }
        let mut dk: Vec<[u32; 4]> = ek.iter().rev().copied().collect();
        for k in &mut dk[1..rounds] {
            for w in k {
                // Só a difusão: a S-box é uma involução e se cancela.
                *w = w.to_be_bytes().iter().enumerate().fold(0, |a, (t, b)| a ^ ANUBIS_T[t][ANUBIS_S[*b as usize] as usize]);
            }
        }
        Anubis { ek, dk }
    }
    fn crypt(k: &[[u32; 4]], b: &mut [u8]) {
        let mut s: [u32; 4] = words(b, be32);
        s.iter_mut().zip(k[0]).for_each(|(s, k)| *s ^= k);
        for k in &k[1..k.len() - 1] {
            s = std::array::from_fn(|i| (0..4).fold(k[i], |a, t| a ^ ANUBIS_T[t][(s[t] >> (24 - 8 * i)) as usize & 255]));
        }
        let last = k[k.len() - 1];
        let o: [u32; 4] = std::array::from_fn(|i| last[i] ^ u32::from_be_bytes(std::array::from_fn(|t| ANUBIS_S[(s[t] >> (24 - 8 * i)) as usize & 255])));
        put_be(b, &o);
    }
}
impl Block for Anubis {
    fn enc(&self, b: &mut [u8]) {
        Self::crypt(&self.ek, b)
    }
    fn dec(&self, b: &mut [u8]) {
        Self::crypt(&self.dk, b)
    }
}

const fn khazad_t() -> [[u64; 256]; 8] {
    let c = [1, 3, 4, 5, 6, 8, 11, 7];
    let mut t = [[0; 256]; 8];
    let mut i = 0;
    while i < 8 * 256 {
        let (k, x) = (i / 256, i % 256);
        let mut j = 0;
        while j < 8 {
            t[k][x] = t[k][x] << 8 | mul(KHAZAD_S[x], c[k ^ j]) as u64;
            j += 1;
        }
        i += 1;
    }
    t
}
static KHAZAD_T: [[u64; 256]; 8] = khazad_t();

struct Khazad {
    ek: [u64; 9],
    dk: [u64; 9],
}
impl Khazad {
    fn round(x: u64) -> u64 {
        x.to_be_bytes().iter().enumerate().fold(0, |a, (i, b)| a ^ KHAZAD_T[i][*b as usize])
    }
    fn subst(x: u64) -> u64 {
        u64::from_be_bytes(x.to_be_bytes().map(|b| KHAZAD_S[b as usize]))
    }
    fn new(k: &[u8]) -> Self {
        let w = |i: usize| u64::from_be_bytes(k[i..i + 8].try_into().unwrap());
        let (mut k2, mut k1) = (w(0), w(8));
        let ek: [u64; 9] = std::array::from_fn(|r| {
            let x = Self::round(k1) ^ KHAZAD_C[r] ^ k2;
            (k2, k1) = (k1, x);
            x
        });
        let dk = std::array::from_fn(|r| if r == 0 || r == 8 { ek[8 - r] } else { Self::round(Self::subst(ek[8 - r])) });
        Khazad { ek, dk }
    }
    fn crypt(k: &[u64; 9], b: &mut [u8]) {
        let mut s = u64::from_be_bytes((&*b).try_into().unwrap()) ^ k[0];
        for k in &k[1..8] {
            s = Self::round(s) ^ k;
        }
        b.copy_from_slice(&(Self::subst(s) ^ k[8]).to_be_bytes());
    }
}
impl Block for Khazad {
    fn enc(&self, b: &mut [u8]) {
        Self::crypt(&self.ek, b)
    }
    fn dec(&self, b: &mut [u8]) {
        Self::crypt(&self.dk, b)
    }
}

/// Expansão de chave de RC5 e RC6.
fn rc_schedule(key: &[u8], t: usize) -> Vec<u32> {
    let mut l: Vec<u32> = key
        .chunks(4)
        .map(|c| c.iter().rev().fold(0, |a, b| a << 8 | *b as u32))
        .collect();
    let mut s: Vec<u32> = (0..t as u32).map(|i| 0xB7E1_5163u32.wrapping_add(i.wrapping_mul(0x9E37_79B9))).collect();
    let (mut a, mut b) = (0u32, 0u32);
    for v in 0..3 * t.max(l.len()) {
        let (i, j) = (v % t, v % l.len());
        a = s[i].wrapping_add(a).wrapping_add(b).rotate_left(3);
        s[i] = a;
        let ab = a.wrapping_add(b);
        b = l[j].wrapping_add(ab).rotate_left(ab & 31);
        l[j] = b;
    }
    s
}

struct Rc5(Vec<u32>);
impl Block for Rc5 {
    fn enc(&self, x: &mut [u8]) {
        let [mut a, mut b] = words(x, le32);
        a = a.wrapping_add(self.0[0]);
        b = b.wrapping_add(self.0[1]);
        for k in self.0[2..].chunks(2) {
            a = (a ^ b).rotate_left(b & 31).wrapping_add(k[0]);
            b = (b ^ a).rotate_left(a & 31).wrapping_add(k[1]);
        }
        put_le(x, &[a, b]);
    }
    fn dec(&self, x: &mut [u8]) {
        let [mut a, mut b] = words(x, le32);
        for k in self.0[2..].chunks(2).rev() {
            b = b.wrapping_sub(k[1]).rotate_right(a & 31) ^ a;
            a = a.wrapping_sub(k[0]).rotate_right(b & 31) ^ b;
        }
        put_le(x, &[a.wrapping_sub(self.0[0]), b.wrapping_sub(self.0[1])]);
    }
}

struct Rc6(Vec<u32>);
impl Rc6 {
    fn f(x: u32) -> u32 {
        x.wrapping_mul(x.wrapping_mul(2).wrapping_add(1)).rotate_left(5)
    }
}
impl Block for Rc6 {
    fn enc(&self, x: &mut [u8]) {
        let k = &self.0;
        let [mut a, mut b, mut c, mut d] = words(x, le32);
        b = b.wrapping_add(k[0]);
        d = d.wrapping_add(k[1]);
        for k in k[2..42].chunks(2) {
            let (t, u) = (Self::f(b), Self::f(d));
            a = (a ^ t).rotate_left(u & 31).wrapping_add(k[0]);
            c = (c ^ u).rotate_left(t & 31).wrapping_add(k[1]);
            (a, b, c, d) = (b, c, d, a);
        }
        put_le(x, &[a.wrapping_add(k[42]), b, c.wrapping_add(k[43]), d]);
    }
    fn dec(&self, x: &mut [u8]) {
        let k = &self.0;
        let [mut a, mut b, mut c, mut d] = words(x, le32);
        a = a.wrapping_sub(k[42]);
        c = c.wrapping_sub(k[43]);
        for k in k[2..42].chunks(2).rev() {
            (a, b, c, d) = (d, a, b, c);
            let (t, u) = (Self::f(b), Self::f(d));
            c = c.wrapping_sub(k[1]).rotate_right(t & 31) ^ u;
            a = a.wrapping_sub(k[0]).rotate_right(u & 31) ^ t;
        }
        put_le(x, &[a, b.wrapping_sub(k[0]), c, d.wrapping_sub(k[1])]);
    }
}

struct Xtea([[u32; 2]; 32]);
impl Xtea {
    fn new(k: &[u8]) -> Self {
        let k: [u32; 4] = words(k, be32);
        let mut sum = 0u32;
        Xtea(std::array::from_fn(|_| {
            let a = sum.wrapping_add(k[sum as usize & 3]);
            sum = sum.wrapping_add(0x9E37_79B9);
            [a, sum.wrapping_add(k[(sum >> 11) as usize & 3])]
        }))
    }
    fn f(z: u32) -> u32 {
        (z << 4 ^ z >> 5).wrapping_add(z)
    }
}
impl Block for Xtea {
    fn enc(&self, x: &mut [u8]) {
        let [mut y, mut z] = words(x, be32);
        for [a, b] in self.0 {
            y = y.wrapping_add(Self::f(z) ^ a);
            z = z.wrapping_add(Self::f(y) ^ b);
        }
        put_be(x, &[y, z]);
    }
    fn dec(&self, x: &mut [u8]) {
        let [mut y, mut z] = words(x, be32);
        for [a, b] in self.0.iter().rev() {
            z = z.wrapping_sub(Self::f(y) ^ b);
            y = y.wrapping_sub(Self::f(z) ^ a);
        }
        put_be(x, &[y, z]);
    }
}

/// 45^x mod 257 e seu inverso; 256 é representado por 0.
const fn safer_boxes() -> ([u8; 256], [u8; 256]) {
    let (mut e, mut l) = ([0; 256], [0; 256]);
    let (mut v, mut i) = (1usize, 0);
    while i < 256 {
        e[i] = v as u8;
        l[v & 255] = i as u8;
        v = v * 45 % 257;
        i += 1;
    }
    (e, l)
}
static SAFER: ([u8; 256], [u8; 256]) = safer_boxes();
const SHUFFLE: [usize; 16] = [8, 11, 12, 15, 2, 1, 6, 5, 10, 9, 14, 13, 0, 7, 4, 3];

struct SaferPlus(Vec<[u8; 16]>);
impl SaferPlus {
    /// Posições em que a chave entra por XOR (nas demais, por soma).
    fn xor(i: usize) -> bool {
        matches!(i % 4, 0 | 3)
    }
    fn new(key: &[u8]) -> Self {
        let n = key.len();
        let mut t = key.to_vec();
        t.push(key.iter().fold(0, |a, b| a ^ b));
        let mut k = vec![key[..16].try_into().unwrap()];
        for x in 1..=n {
            t.iter_mut().for_each(|b| *b = b.rotate_left(3));
            k.push(std::array::from_fn(|y| t[(x + y) % (n + 1)].wrapping_add(SAFER_BIAS[(x - 1) * 16 + y])));
        }
        SaferPlus(k)
    }
    fn pht(b: &mut [u8; 16]) {
        for p in b.chunks_mut(2) {
            p[1] = p[1].wrapping_add(p[0]);
            p[0] = p[0].wrapping_add(p[1]);
        }
    }
    fn unpht(b: &mut [u8; 16]) {
        for p in b.chunks_mut(2) {
            p[0] = p[0].wrapping_sub(p[1]);
            p[1] = p[1].wrapping_sub(p[0]);
        }
    }
}
impl Block for SaferPlus {
    fn enc(&self, x: &mut [u8]) {
        let mut b: [u8; 16] = (&*x).try_into().unwrap();
        let last = self.0.len() - 1;
        for k in self.0[..last].chunks(2) {
            for i in 0..16 {
                b[i] = if Self::xor(i) { SAFER.0[(b[i] ^ k[0][i]) as usize].wrapping_add(k[1][i]) } else { SAFER.1[b[i].wrapping_add(k[0][i]) as usize] ^ k[1][i] };
            }
            for r in 0..4 {
                if r > 0 {
                    b = SHUFFLE.map(|i| b[i]);
                }
                Self::pht(&mut b);
            }
        }
        for i in 0..16 {
            x[i] = if Self::xor(i) { b[i] ^ self.0[last][i] } else { b[i].wrapping_add(self.0[last][i]) };
        }
    }
    fn dec(&self, x: &mut [u8]) {
        let last = self.0.len() - 1;
        let mut b: [u8; 16] = std::array::from_fn(|i| if Self::xor(i) { x[i] ^ self.0[last][i] } else { x[i].wrapping_sub(self.0[last][i]) });
        for k in self.0[..last].chunks(2).rev() {
            for r in 0..4 {
                if r > 0 {
                    let o = b;
                    SHUFFLE.iter().zip(o).for_each(|(i, v)| b[*i] = v);
                }
                Self::unpht(&mut b);
            }
            for i in 0..16 {
                b[i] = if Self::xor(i) { SAFER.1[b[i].wrapping_sub(k[1][i]) as usize] ^ k[0][i] } else { SAFER.0[(b[i] ^ k[1][i]) as usize].wrapping_sub(k[0][i]) };
            }
        }
        x.copy_from_slice(&b);
    }
}
