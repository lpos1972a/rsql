//! Criptografia das funções ENCRYPT, DECRYPT e RSA_*.
//!
//! O Firebird usa a LibTomCrypt; aqui os resultados (e os textos de erro) são os mesmos,
//! de modo que um servidor lê o que o outro cifrou.

mod block;
pub mod rsa;
mod stream;
mod tables;

use block::Block;

/// Erros da LibTomCrypt que chegam ao usuário.
pub mod err {
    pub const ARG: &str = "Invalid argument provided.";
    pub const KEY: &str = "Invalid key size.";
    pub const PACKET: &str = "Invalid input packet.";
    pub const SIZE: &str = "Invalid sized parameter.";
    pub const NOT_PRIVATE: &str = "A private PK key is required.";
    pub const PRIME: &str = "Invalid size for prime.";
    pub const BUFFER: &str = "Buffer overflow.";
    pub const OVERFLOW: &str = "An overflow of a value was detected/prevented.";
}

pub type Res<T> = Result<T, &'static str>;

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Mode {
    Ecb,
    Cbc,
    Cfb,
    Ofb,
    Ctr,
}
impl Mode {
    pub fn parse(s: &str) -> Option<Mode> {
        Some(match s {
            "ECB" => Mode::Ecb,
            "CBC" => Mode::Cbc,
            "CFB" => Mode::Cfb,
            "OFB" => Mode::Ofb,
            "CTR" => Mode::Ctr,
            _ => return None,
        })
    }
}

/// Contador do modo CTR: ordem dos bytes e quantos deles são incrementados (0 = todos).
#[derive(Clone, Copy, Default, Debug)]
pub struct Counter {
    pub little: bool,
    pub len: usize,
}

/// Tamanho do bloco da cifra, ou `None` se ela não for de bloco.
pub fn block_size(alg: &str) -> Option<usize> {
    Some(match alg {
        "BLOWFISH" | "KHAZAD" | "RC5" | "XTEA" => 8,
        "AES" | "ANUBIS" | "RC6" | "SAFER+" | "TWOFISH" => 16,
        _ => return None,
    })
}

/// Cifra de bloco já com a chave e o vetor de inicialização.
pub struct Cipher {
    c: Box<dyn Block>,
    mode: Mode,
    /// Tamanho do bloco.
    n: usize,
    iv: [u8; 16],
    ctr: Counter,
}

impl Cipher {
    /// `iv` precisa ter o tamanho do bloco, exceto em ECB, que não o usa.
    pub fn new(alg: &str, mode: Mode, key: &[u8], iv: &[u8], ctr: Counter) -> Res<Cipher> {
        let n = block_size(alg).ok_or(err::ARG)?;
        if ctr.len > n || mode != Mode::Ecb && iv.len() != n {
            return Err(err::ARG);
        }
        let mut v = [0; 16];
        if mode != Mode::Ecb {
            v[..n].copy_from_slice(iv);
        }
        Ok(Cipher { c: block::new(alg, key)?, mode, n, iv: v, ctr })
    }

    pub fn encrypt(mut self, mut d: Vec<u8>) -> Res<Vec<u8>> {
        let n = self.n;
        match self.mode {
            Mode::Ecb | Mode::Cbc if d.len() % n != 0 => return Err(err::ARG),
            Mode::Ecb => d.chunks_mut(n).for_each(|b| self.c.enc(b)),
            Mode::Cbc => {
                for b in d.chunks_mut(n) {
                    xor(b, &self.iv);
                    self.c.enc(b);
                    self.iv[..n].copy_from_slice(b);
                }
            }
            Mode::Cfb => {
                for b in d.chunks_mut(n) {
                    self.c.enc(&mut self.iv[..n]);
                    xor(b, &self.iv);
                    self.iv[..b.len()].copy_from_slice(b);
                }
            }
            Mode::Ofb | Mode::Ctr => self.keystream(&mut d),
        }
        Ok(d)
    }

    pub fn decrypt(mut self, mut d: Vec<u8>) -> Res<Vec<u8>> {
        let n = self.n;
        match self.mode {
            Mode::Ecb | Mode::Cbc if d.len() % n != 0 => return Err(err::ARG),
            Mode::Ecb => d.chunks_mut(n).for_each(|b| self.c.dec(b)),
            Mode::Cbc => {
                for b in d.chunks_mut(n) {
                    let mut next = [0; 16];
                    next[..n].copy_from_slice(b);
                    self.c.dec(b);
                    xor(b, &self.iv);
                    self.iv = next;
                }
            }
            Mode::Cfb => {
                for b in d.chunks_mut(n) {
                    let mut pad = self.iv;
                    self.c.enc(&mut pad[..n]);
                    self.iv[..b.len()].copy_from_slice(b);
                    xor(b, &pad);
                }
            }
            Mode::Ofb | Mode::Ctr => self.keystream(&mut d),
        }
        Ok(d)
    }

    /// OFB e CTR: a mesma operação cifra e decifra.
    fn keystream(&mut self, d: &mut [u8]) {
        let n = self.n;
        for b in d.chunks_mut(n) {
            if self.mode == Mode::Ofb {
                self.c.enc(&mut self.iv[..n]);
                xor(b, &self.iv);
                continue;
            }
            let mut pad = self.iv;
            self.c.enc(&mut pad[..n]);
            xor(b, &pad);
            let w = if self.ctr.len == 0 { n } else { self.ctr.len };
            let bump = |x: &mut u8| {
                *x = x.wrapping_add(1);
                *x != 0
            };
            // Para no primeiro byte que não deu a volta.
            if self.ctr.little {
                let _ = self.iv[..w].iter_mut().any(bump);
            } else {
                let _ = self.iv[n - w..n].iter_mut().rev().any(bump);
            }
        }
    }
}

fn xor(a: &mut [u8], b: &[u8]) {
    a.iter_mut().zip(b).for_each(|(x, y)| *x ^= y);
}

pub use stream::{chacha20, rc4, sober128, SoberErr};

#[cfg(test)]
mod tests {
    use super::*;

    fn hex(b: &[u8]) -> String {
        b.iter().map(|x| format!("{x:02X}")).collect()
    }
    const D: &[u8] = b"0123456789abcdef";

    /// Resultados obtidos do Firebird 5.0.4.
    #[test]
    fn blocos_iguais_aos_do_firebird() {
        let k40 = b"0123456789abcdef0123456789abcdef01234567";
        for (alg, k, r) in [
            ("AES", 16, "72727E881EDCFD0100A718687909B565"),
            ("AES", 24, "DA6C0E29C6927225E61F590DB4EA78F7"),
            ("AES", 32, "F83C9A60DC0CDB98219F79D6D5DB1635"),
            ("ANUBIS", 16, "E99F8179AFEB42BA4183E31F36BD07DF"),
            ("ANUBIS", 20, "CC7666CDB7851E4CBFF82586CDA72DE2"),
            ("ANUBIS", 40, "E8ED0A3928522CED2EF72FC2A04D66E0"),
            ("BLOWFISH", 16, "3B77046AFC05DC992EC7B0B2220B98BF"),
            ("BLOWFISH", 8, "406A63E2E6B149C1E5557F25FE7BB676"),
            ("KHAZAD", 16, "5D29AAF91A8E90F8A226920CD6BE9856"),
            ("RC5", 16, "2EBD75E0E28A191E26CA1BFDC4C4F9C1"),
            ("RC6", 16, "EBFE0A5FA0063A874FAD6DDBB44B13FD"),
            ("SAFER+", 16, "E40C8C9861A7145C37C3EE4476891EA1"),
            ("SAFER+", 24, "4514F11C307E5F19920095DF4D5803C5"),
            ("SAFER+", 32, "B198DD2E2DC5782899650972CC508E3F"),
            ("TWOFISH", 16, "44802EEFAED5A6F0409D9341EC53E267"),
            ("TWOFISH", 24, "ECA89BE9844AE1362711F9AEA8921078"),
            ("TWOFISH", 32, "2F9557F221719BC4DA362988F4752EB7"),
            ("XTEA", 16, "2E5736783D881F5DB1BE3854CCC8830F"),
        ] {
            let c = || Cipher::new(alg, Mode::Ecb, &k40[..k], b"", Counter::default()).unwrap();
            let e = c().encrypt(D.to_vec()).unwrap();
            assert_eq!(hex(&e), r, "{alg} {k}");
            assert_eq!(c().decrypt(e).unwrap(), D, "{alg} {k}");
        }
        assert!(matches!(Cipher::new("AES", Mode::Ecb, b"0123", b"", Counter::default()), Err(err::KEY)));
    }

    #[test]
    fn modos_iguais_aos_do_firebird() {
        let ff = [0xff; 16];
        let z = [b'0'; 40];
        for (m, d, iv, ctr, r) in [
            (Mode::Cbc, &b"0123456789abcdef0123456789abcdef"[..], D, (false, 0), "0B9B15DA4B44A0F5151DCFC4C01F35D5B8C81B547790FA817FD045C981A2A6F0"),
            (Mode::Cfb, b"0123456789abcdef0123456789abcdef01", D, (false, 0), "42434CBB2AE9CB36389E790A1A6DD003D6AA8225BA172327ECFB6F288D0BB30E47A5"),
            (Mode::Ofb, b"0123456789abcdef0123456789abcdef01", D, (false, 0), "42434CBB2AE9CB36389E790A1A6DD0035444E07689A3C2DF9028EF03439FD7BA146A"),
            (Mode::Ctr, &z, &ff, (false, 0), "01D24F4C0BA1EC0143DF678F7F590CDB3BAB25EA7B7490C5252DFFF4F02F05E531807C082A56D4D9"),
            (Mode::Ctr, &z, &ff, (true, 0), "01D24F4C0BA1EC0143DF678F7F590CDB3BAB25EA7B7490C5252DFFF4F02F05E527CF762E3C5F08F7"),
            (Mode::Ctr, &z, &ff, (false, 4), "01D24F4C0BA1EC0143DF678F7F590CDBCCB638B58D669ADA1FF94D1CE23C4DF414D2B8B7786731BA"),
            (Mode::Ctr, &z, &ff, (true, 4), "01D24F4C0BA1EC0143DF678F7F590CDB5E2309D52D342466CA2497EB659D1648B4B0B04FD590B625"),
        ] {
            let c = || Cipher::new("AES", m, D, iv, Counter { little: ctr.0, len: ctr.1 }).unwrap();
            let e = c().encrypt(d.to_vec()).unwrap();
            assert_eq!(hex(&e), r, "{m:?} {ctr:?}");
            assert_eq!(c().decrypt(e).unwrap(), d);
        }
    }

    #[test]
    fn fluxos_iguais_aos_do_firebird() {
        assert_eq!(hex(&rc4(D, D.to_vec())), "B459726AC97B96AF31CF3BFCA3F73623");
        let two = [D, D].concat();
        for (k, iv, n, r) in [
            (D, &b"01234567"[..], 0, "9543C40D05D6A67379A747577AD05E0C"),
            (&two, b"01234567", 0, "1F6F6A6D2FEEB7B3BA3A5A4CD0BF55BB"),
            (&two, b"0123456789ab", 0, "F7C2C762DA002B7EB7CE4DF411DBAFA4"),
            (&two, b"01234567", 5, "885BBE41B56EF0FC9F55D564DB2A2B79"),
            (&two, b"0123456789ab", 5, "93A72020A8C5CE32A7CBD0346B641276"),
        ] {
            assert_eq!(hex(&chacha20(k, iv, n, D.to_vec()).unwrap()), r);
        }
        assert_eq!(chacha20(D, b"01234567", u64::MAX, D.to_vec()), Err(err::OVERFLOW));
        assert_eq!(chacha20(D, b"0123456789ab", u32::MAX as u64, vec![0]), Err(err::OVERFLOW));
        for (k, iv, d, r) in [
            (D, &b"01234567"[..], D, "F87DE07563C603062747E0261F2BDEBC"),
            (D, b"012345678901", b"0123456789abcdefghijk", "E80908F51E993288587475FCC6F5A64F0F5BF7B58E"),
            (b"0123", b"0123", D, "9F9EB8DC49CB8DD8A773F6062F5DA7E2"),
        ] {
            assert_eq!(hex(&sober128(k, iv, d.to_vec()).ok().unwrap()), r);
        }
    }
}
