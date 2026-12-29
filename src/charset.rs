//! Conjuntos de caracteres e collations.
//!
//! Internamente todo texto é Unicode. No charset NONE (e nos dados inválidos) cada byte
//! vira o caractere U+0000..U+00FF correspondente, de forma que a ida e volta é exata.

use encoding_rs as er;
use std::cmp::Ordering;
use std::sync::OnceLock;
use unicode_normalization::UnicodeNormalization;

pub const NONE: u8 = 0;
pub const OCTETS: u8 = 1;
pub const ASCII: u8 = 2;
pub const UTF8: u8 = 4;

pub struct CharSet {
    pub id: u8,
    pub name: &'static str,
    pub bytes: u8,
}

pub fn all() -> &'static Vec<CharSet> {
    static T: OnceLock<Vec<CharSet>> = OnceLock::new();
    T.get_or_init(|| {
        include_str!("../data/charsets.txt")
            .lines()
            .filter_map(|l| {
                let mut p = l.split(':');
                Some(CharSet { id: p.next()?.parse().ok()?, name: p.next()?, bytes: p.next()?.parse().ok()? })
            })
            .collect()
    })
}

pub fn by_id(id: u8) -> &'static CharSet {
    all().iter().find(|c| c.id == id).unwrap_or(&all()[0])
}
pub fn by_name(n: &str) -> Option<u8> {
    let n = n.to_ascii_uppercase();
    let n = match n.as_str() {
        "UTF-8" => "UTF8",
        "BINARY" => "OCTETS",
        "LATIN1" | "ISO88591" | "ANSI" => "ISO8859_1",
        "LATIN2" => "ISO8859_2",
        "WIN_1252" => "WIN1252",
        "WIN_1251" => "WIN1251",
        "WIN_1250" => "WIN1250",
        "SJIS" => "SJIS_0208",
        "EUCJ" => "EUCJ_0208",
        "BIG5" => "BIG_5",
        "GB2312" => "GB_2312",
        "KSC5601" => "KSC_5601",
        n => n,
    };
    all().iter().find(|c| c.name == n).map(|c| c.id)
}
/// Bytes por caractere, no pior caso.
pub fn bpc(id: u8) -> u32 {
    by_id(id).bytes as u32
}

fn encoding(id: u8) -> Option<&'static er::Encoding> {
    Some(match id {
        5 | 68 => er::SHIFT_JIS,
        6 => er::EUC_JP,
        22 => er::ISO_8859_2,
        23 => er::ISO_8859_3,
        34 => er::ISO_8859_4,
        35 => er::ISO_8859_5,
        36 => er::ISO_8859_6,
        37 => er::ISO_8859_7,
        38 => er::ISO_8859_8,
        39 | 55 => er::WINDOWS_1254,
        40 => er::ISO_8859_13,
        48 => er::IBM866,
        51 => er::WINDOWS_1250,
        52 => er::WINDOWS_1251,
        53 => er::WINDOWS_1252,
        54 => er::WINDOWS_1253,
        58 => er::WINDOWS_1255,
        59 => er::WINDOWS_1256,
        60 => er::WINDOWS_1257,
        63 => er::KOI8_R,
        64 => er::KOI8_U,
        65 => er::WINDOWS_1258,
        66 => er::WINDOWS_874,
        44 => er::EUC_KR,
        56 => er::BIG5,
        57 | 67 => er::GBK,
        69 => er::GB18030,
        _ => return None,
    })
}

const CP437: &str = "ÇüéâäàåçêëèïîìÄÅÉæÆôöòûùÿÖÜ¢£¥₧ƒáíóúñÑªº¿⌐¬½¼¡«»░▒▓│┤╡╢╖╕╣║╗╝╜╛┐└┴┬├─┼╞╟╚╔╩╦╠═╬╧╨╤╥╙╘╒╓╫╪┘┌█▄▌▐▀αßΓπΣσµτΦΘΩδ∞φε∩≡±≥≤⌠⌡÷≈°∙·√ⁿ²■\u{a0}";
const CP850: &str = "ÇüéâäàåçêëèïîìÄÅÉæÆôöòûùÿÖÜø£Ø×ƒáíóúñÑªº¿®¬½¼¡«»░▒▓│┤ÁÂÀ©╣║╗╝¢¥┐└┴┬├─┼ãÃ╚╔╩╦╠═╬¤ðÐÊËÈıÍÎÏ┘┌█▄¦Ì▀ÓßÔÒõÕµþÞÚÛÙýÝ¯´\u{ad}±‗¾¶§÷¸°¨·¹³²■\u{a0}";
const CP860: &str = "ÇüéâãàÁçêÊèÍÔìÃÂÉÀÈôõòÚùÌÕÜ¢£Ù₧ÓáíóúñÑªº¿Ò¬½¼¡«»░▒▓│┤╡╢╖╕╣║╗╝╜╛┐└┴┬├─┼╞╟╚╔╩╦╠═╬╧╨╤╥╙╘╒╓╫╪┘┌█▄▌▐▀αßΓπΣσµτΦΘΩδ∞φε∩≡±≥≤⌠⌡÷≈°∙·√ⁿ²■\u{a0}";
const CP852: &str = "ÇüéâäůćçłëŐőîŹÄĆÉĹĺôöĽľŚśÖÜŤťŁ×čáíóúĄąŽžĘę¬źČş«»░▒▓│┤ÁÂĚŞ╣║╗╝Żż┐└┴┬├─┼Ăă╚╔╩╦╠═╬¤đĐĎËďŇÍÎě┘┌█▄ŢŮ▀ÓßÔŃńňŠšŔÚŕŰýÝţ´\u{ad}˝˛ˇ˘§÷¸°¨˙űŘř■\u{a0}";

fn table(id: u8) -> Option<&'static Vec<char>> {
    static T: OnceLock<[Vec<char>; 5]> = OnceLock::new();
    let t = T.get_or_init(|| {
        let v = |s: &str| s.chars().collect::<Vec<_>>();
        [v(CP437), v(CP850), v(CP860), v(CP852), v(&CP850.replace('ı', "€"))]
    });
    match id {
        10 | 12 | 14 | 47 => Some(&t[0]),
        11 => Some(&t[1]),
        13 => Some(&t[2]),
        45 => Some(&t[3]),
        16 => Some(&t[4]),
        _ => None,
    }
}

/// Decodifica bytes do charset; `None` se houver sequência inválida.
pub fn decode(cs: u8, b: &[u8]) -> Option<String> {
    match cs {
        UTF8 | 3 => std::str::from_utf8(b).ok().map(str::to_string),
        ASCII => Some(b.iter().map(|&x| x as char).collect()),
        _ => {
            if b.is_ascii() {
                return String::from_utf8(b.to_vec()).ok();
            }
            if let Some(t) = table(cs) {
                return Some(b.iter().map(|&x| if x < 128 { x as char } else { t[x as usize - 128] }).collect());
            }
            match encoding(cs) {
                Some(e) => e.decode_without_bom_handling_and_without_replacement(b).map(|s| s.into_owned()),
                None => Some(b.iter().map(|&x| x as char).collect()),
            }
        }
    }
}

/// Codifica para o charset; `None` se um caractere não existir nele.
pub fn encode(cs: u8, s: &str) -> Option<Vec<u8>> {
    if s.is_ascii() || cs == UTF8 || cs == 3 {
        return Some(s.as_bytes().to_vec());
    }
    if let Some(t) = table(cs) {
        return s
            .chars()
            .map(|c| if c < '\u{80}' { Some(c as u8) } else { t.iter().position(|&x| x == c).map(|p| p as u8 + 128) })
            .collect();
    }
    match encoding(cs) {
        Some(e) => {
            let (b, _, bad) = e.encode(s);
            if bad { None } else { Some(b.into_owned()) }
        }
        None => s.chars().map(|c| u8::try_from(c as u32).ok()).collect(),
    }
}

/// Converte um texto entre charsets (só NONE/OCTETS mudam a representação interna).
pub fn convert(s: &str, from: u8, to: u8) -> Option<String> {
    if from == to || s.is_ascii() {
        return Some(s.to_string());
    }
    match (from <= 1, to <= 1) {
        (true, false) => decode(to, &encode(NONE, s)?),
        (false, true) => Some(encode(from, s)?.iter().map(|&b| b as char).collect()),
        (true, true) => Some(s.to_string()),
        (false, false) => encode(to, s).map(|_| s.to_string()),
    }
}

/// Bytes que o texto ocupa no charset.
pub fn byte_len(cs: u8, s: &str) -> usize {
    if s.is_ascii() || cs == UTF8 { s.len() } else { encode(cs, s).map_or(s.len(), |b| b.len()) }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default, serde::Serialize, serde::Deserialize)]
pub struct Coll {
    pub id: u16,
    pub ci: bool,
    pub ai: bool,
    /// Ordem linguística (Unicode/locale) em vez de binária.
    pub ling: bool,
}

pub struct CollDef {
    pub cs: u8,
    pub id: u16,
    pub name: &'static str,
    pub attr: u8,
}

pub fn collations() -> &'static Vec<CollDef> {
    static T: OnceLock<Vec<CollDef>> = OnceLock::new();
    T.get_or_init(|| {
        include_str!("../data/collations.txt")
            .lines()
            .filter_map(|l| {
                let mut p = l.split(':');
                Some(CollDef {
                    cs: p.next()?.parse().ok()?,
                    id: p.next()?.parse().ok()?,
                    name: p.next()?,
                    attr: p.next()?.parse().ok()?,
                })
            })
            .collect()
    })
}

pub fn coll_by_name(cs: u8, name: &str) -> Option<Coll> {
    collations().iter().find(|c| c.cs == cs && c.name == name).map(make_coll)
}
pub fn coll_by_id(cs: u8, id: u16) -> Coll {
    collations().iter().find(|c| c.cs == cs && c.id == id).map(make_coll).unwrap_or_default()
}
fn make_coll(c: &CollDef) -> Coll {
    Coll { id: c.id, ci: c.attr & 2 != 0, ai: c.attr & 4 != 0, ling: c.id != 0 && c.name != "UCS_BASIC" }
}

pub fn strip_accents(s: &str) -> String {
    if s.is_ascii() {
        return s.to_string();
    }
    s.nfd().filter(|c| !unicode_normalization::char::is_combining_mark(*c)).collect()
}

/// Forma canônica usada por comparações insensíveis (LIKE, CONTAINING, STARTING...).
pub fn fold(s: &str, c: Coll) -> String {
    let s = if c.ai { strip_accents(s) } else { s.to_string() };
    if c.ci { s.to_uppercase() } else { s }
}

/// Compara com semântica PAD SPACE.
pub fn compare(a: &str, b: &str, c: Coll) -> Ordering {
    let (a, b) = (a.trim_end_matches(' '), b.trim_end_matches(' '));
    if !c.ling && !c.ci && !c.ai {
        // Bytes abaixo do espaço ordenam antes do preenchimento.
        let n = a.len().min(b.len());
        return match a.as_bytes()[..n].cmp(&b.as_bytes()[..n]) {
            Ordering::Equal => match a.len().cmp(&b.len()) {
                Ordering::Less => if b.as_bytes()[n] < b' ' { Ordering::Greater } else { Ordering::Less },
                Ordering::Greater => if a.as_bytes()[n] < b' ' { Ordering::Less } else { Ordering::Greater },
                o => o,
            },
            o => o,
        };
    }
    coll_key(a, c).cmp(&coll_key(b, c))
}

/// Chave de ordenação; igualdade de chaves equivale à igualdade na collation.
pub fn coll_key(s: &str, c: Coll) -> Vec<u8> {
    let s = s.trim_end_matches(' ');
    if !c.ling && !c.ci && !c.ai {
        return s.as_bytes().to_vec();
    }
    // Nível 1: letra base; nível 2: acentos; nível 3: caixa (minúscula antes).
    let mut k: Vec<u8> = Vec::with_capacity(s.len() * 2 + 2);
    let mut acc: Vec<u8> = vec![];
    let mut case: Vec<u8> = vec![];
    for ch in s.nfd() {
        if unicode_normalization::char::is_combining_mark(ch) {
            let mut b = [0; 4];
            acc.extend_from_slice(ch.encode_utf8(&mut b).as_bytes());
            continue;
        }
        acc.push(1);
        case.push(1 + ch.is_uppercase() as u8);
        // Pontuação < dígitos < letras.
        k.push(if ch.is_alphabetic() { 4 } else if ch.is_numeric() { 3 } else { 2 });
        for l in ch.to_lowercase() {
            let mut b = [0; 4];
            k.extend_from_slice(l.encode_utf8(&mut b).as_bytes());
        }
    }
    if !c.ai {
        k.push(0);
        k.extend(acc);
    }
    if !c.ci {
        k.push(0);
        k.extend(case);
    }
    k
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn collation_rules() {
        let ptbr = coll_by_name(53, "WIN_PTBR").unwrap();
        assert_eq!(compare("AÇÃO", "acao  ", ptbr), Ordering::Equal);
        let uni = coll_by_name(4, "UNICODE").unwrap();
        assert_eq!(compare("a", "B", uni), Ordering::Less);
        assert_eq!(compare("a", "B", Coll::default()), Ordering::Greater);
        assert_eq!(convert("Ã§", 0, 4).as_deref(), Some("ç"));
    }
}
