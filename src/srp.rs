//! SRP-6a como o Firebird o usa: SHA-1 na sessão e no verificador, e o hash do plugin na prova.

use num_bigint::BigUint;
use sha1::{Digest, Sha1};
use sha2::{Sha224, Sha256, Sha384, Sha512};

const N: &str = "E67D2E994B2F900C3F41F08F5BB2627ED0D49EE1FE767A52EFCD565CD6E768812C3E1E9CE8F0A8BEA6CB13CD29DDEBF7A96D4A93B55D488DF099A15C89DCB0640738EB2CBDD9A8F7BAB561AB1B0DC1C6CDABF303264A08D1BCA932D1F1EE428B619D970F342ABA9A65793B8B2F041AE5364350C16F735F56ECBCA87BD57B29E7";
const K: &str = "1277432915985975349439481660349303019122249719989";

/// Plugins aceitos, do preferido ao mais antigo.
pub const PLUGINS: [&str; 5] = ["Srp256", "Srp512", "Srp384", "Srp224", "Srp"];

fn num(hex: &str) -> BigUint {
    BigUint::parse_bytes(hex.as_bytes(), 16).unwrap_or_default()
}
fn n() -> BigUint {
    num(N)
}
fn g() -> BigUint {
    BigUint::from(2u8)
}
fn sha(parts: &[&[u8]]) -> Vec<u8> {
    let mut h = Sha1::new();
    parts.iter().for_each(|p| h.update(p));
    h.finalize().to_vec()
}
fn bytes(x: &BigUint) -> Vec<u8> {
    x.to_bytes_be()
}
pub fn random(len: usize) -> Vec<u8> {
    let mut v = vec![0u8; len];
    if getrandom::fill(&mut v).is_err() {
        // Sem fonte de aleatoriedade não há autenticação segura.
        panic!("no system randomness");
    }
    v
}

/// Verificador guardado no lugar da senha.
pub fn verifier(user: &str, password: &str, salt: &str) -> String {
    let inner = sha(&[user.as_bytes(), b":", password.as_bytes()]);
    let x = BigUint::from_bytes_be(&sha(&[salt.as_bytes(), &inner]));
    g().modpow(&x, &n()).to_str_radix(16)
}

/// Lado servidor de uma autenticação.
pub struct Server {
    user: String,
    salt: String,
    v: BigUint,
    b: BigUint,
    pubkey: BigUint,
}
impl Server {
    pub fn new(user: &str, salt: &str, verifier: &str) -> Server {
        let (n, v) = (n(), num(verifier));
        let b = BigUint::from_bytes_be(&random(128)) % &n;
        let k = BigUint::parse_bytes(K.as_bytes(), 10).unwrap_or_default();
        let pubkey = (k * &v + g().modpow(&b, &n)) % &n;
        Server { user: user.into(), salt: salt.into(), v, b, pubkey }
    }
    /// Dados enviados ao cliente: sal e chave pública, cada um precedido do tamanho.
    pub fn challenge(&self) -> Vec<u8> {
        let key = self.pubkey.to_str_radix(16).to_uppercase();
        let mut o = (self.salt.len() as u16).to_le_bytes().to_vec();
        o.extend(self.salt.as_bytes());
        o.extend((key.len() as u16).to_le_bytes());
        o.extend(key.as_bytes());
        o
    }
    /// Confere a prova do cliente e devolve a chave de sessão.
    pub fn verify(&self, plugin: &str, client_key: &str, proof: &str) -> Option<Vec<u8>> {
        let n = n();
        let a = BigUint::parse_bytes(client_key.trim().as_bytes(), 16)?;
        if &a % &n == BigUint::default() {
            return None;
        }
        let u = BigUint::from_bytes_be(&sha(&[&bytes(&a), &bytes(&self.pubkey)]));
        let s = ((&a * self.v.modpow(&u, &n)) % &n).modpow(&self.b, &n);
        let key = sha(&[&bytes(&s)]);
        let n1 = BigUint::from_bytes_be(&sha(&[&bytes(&n)]));
        let n2 = BigUint::from_bytes_be(&sha(&[&bytes(&g())]));
        let parts = [
            bytes(&n1.modpow(&n2, &n)),
            bytes(&BigUint::from_bytes_be(&sha(&[self.user.as_bytes()]))),
            self.salt.as_bytes().to_vec(),
            bytes(&a),
            bytes(&self.pubkey),
            key.clone(),
        ]
        .concat();
        let m = match plugin {
            "Srp" => Sha1::digest(&parts).to_vec(),
            "Srp224" => Sha224::digest(&parts).to_vec(),
            "Srp256" => Sha256::digest(&parts).to_vec(),
            "Srp384" => Sha384::digest(&parts).to_vec(),
            "Srp512" => Sha512::digest(&parts).to_vec(),
            _ => return None,
        };
        let got = num(proof.trim());
        // Comparação sem saída antecipada.
        let (x, y) = (BigUint::from_bytes_be(&m).to_bytes_be(), got.to_bytes_be());
        let diff = x.len() ^ y.len() | x.iter().zip(&y).fold(0usize, |d, (p, q)| d | (p ^ q) as usize);
        (diff == 0).then_some(key)
    }
}
