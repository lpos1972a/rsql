//! Cifras de fluxo: RC4, ChaCha20 e SOBER-128. Cifrar e decifrar são a mesma operação.

use super::tables::*;
use super::{err, xor, Res};

pub fn rc4(key: &[u8], mut d: Vec<u8>) -> Vec<u8> {
    let mut s: [u8; 256] = std::array::from_fn(|i| i as u8);
    let mut y = 0u8;
    for i in 0..256 {
        y = y.wrapping_add(s[i]).wrapping_add(key[i % key.len()]);
        s.swap(i, y as usize);
    }
    let (mut x, mut y) = (0u8, 0u8);
    for b in &mut d {
        x = x.wrapping_add(1);
        y = y.wrapping_add(s[x as usize]);
        s.swap(x as usize, y as usize);
        *b ^= s[s[x as usize].wrapping_add(s[y as usize]) as usize];
    }
    d
}

/// Chave de 16 ou 32 bytes. Vetor de 8 bytes com contador de 64 bits, ou de 12 com
/// contador de 32 bits; o contador que dá a volta é erro, como na LibTomCrypt.
pub fn chacha20(key: &[u8], iv: &[u8], counter: u64, mut d: Vec<u8>) -> Res<Vec<u8>> {
    let le = |b: &[u8]| u32::from_le_bytes(b.try_into().unwrap());
    let mut st = [0u32; 16];
    let sigma: &[u8] = if key.len() == 32 { b"expand 32-byte k" } else { b"expand 16-byte k" };
    st[..4].iter_mut().zip(sigma.chunks(4)).for_each(|(s, c)| *s = le(c));
    st[4..12].iter_mut().zip(key.chunks(4).cycle()).for_each(|(s, c)| *s = le(c));
    st[12] = counter as u32;
    if iv.len() == 8 {
        st[13] = (counter >> 32) as u32;
    }
    st[16 - iv.len() / 4..].iter_mut().zip(iv.chunks(4)).for_each(|(s, c)| *s = le(c));
    for b in d.chunks_mut(64) {
        let mut x = st;
        let mut q = |a: usize, b: usize, c: usize, d: usize| {
            for (r1, r2) in [(16, 12), (8, 7)] {
                x[a] = x[a].wrapping_add(x[b]);
                x[d] = (x[d] ^ x[a]).rotate_left(r1);
                x[c] = x[c].wrapping_add(x[d]);
                x[b] = (x[b] ^ x[c]).rotate_left(r2);
            }
        };
        for _ in 0..10 {
            for i in 0..4 {
                q(i, i + 4, i + 8, i + 12);
            }
            for i in 0..4 {
                q(i, (i + 1) % 4 + 4, (i + 2) % 4 + 8, (i + 3) % 4 + 12);
            }
        }
        let mut pad = [0; 64];
        for (i, p) in pad.chunks_mut(4).enumerate() {
            p.copy_from_slice(&x[i].wrapping_add(st[i]).to_le_bytes());
        }
        st[12] = st[12].wrapping_add(1);
        if st[12] == 0 {
            if iv.len() == 8 {
                st[13] = st[13].wrapping_add(1);
            }
            if iv.len() != 8 || st[13] == 0 {
                return Err(err::OVERFLOW);
            }
        }
        xor(b, &pad);
    }
    Ok(d)
}

/// Em que passo a SOBER-128 recusou os dados.
#[derive(Debug, PartialEq)]
pub enum SoberErr {
    Key,
    Iv,
}

struct Sober {
    r: [u32; 17],
    konst: u32,
}
impl Sober {
    fn cycle(&mut self) {
        let r = &mut self.r;
        r[0] = r[15] ^ r[4] ^ r[0] << 8 ^ SOBER_MUL[(r[0] >> 24) as usize];
        r.rotate_left(1);
    }
    fn tap(&self) -> u32 {
        let (r, s) = (&self.r, |t: u32| t ^ SOBER_S[(t >> 24) as usize]);
        let t = s(r[0].wrapping_add(r[16])).rotate_right(8);
        s((t.wrapping_add(r[1]) ^ self.konst).wrapping_add(r[6])).wrapping_add(r[13])
    }
    /// Mistura material de chave (ou o vetor) no registrador.
    fn load(&mut self, k: &[u8]) {
        for w in k.chunks(4) {
            self.r[15] = self.r[15].wrapping_add(u32::from_le_bytes(w.try_into().unwrap()));
            self.cycle();
            self.r[4] ^= self.tap();
        }
        self.r[15] = self.r[15].wrapping_add(k.len() as u32);
        for _ in 0..17 {
            self.cycle();
            self.r[4] ^= self.tap();
        }
    }
}

pub fn sober128(key: &[u8], iv: &[u8], mut d: Vec<u8>) -> Result<Vec<u8>, SoberErr> {
    if key.len() % 4 != 0 {
        return Err(SoberErr::Key);
    }
    let mut s = Sober { r: [1; 17], konst: 0x6996_c53a };
    for i in 2..17 {
        s.r[i] = s.r[i - 1] + s.r[i - 2];
    }
    s.load(key);
    loop {
        s.cycle();
        let k = s.tap();
        if k >> 24 != 0 {
            s.konst = k;
            break;
        }
    }
    if iv.len() % 4 != 0 {
        return Err(SoberErr::Iv);
    }
    s.load(iv);
    for b in d.chunks_mut(4) {
        s.cycle();
        xor(b, &s.tap().to_le_bytes());
    }
    Ok(d)
}
