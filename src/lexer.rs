//! Analisador léxico do dialeto 3.

use crate::error::*;

#[derive(Clone, Debug, PartialEq)]
pub enum Tok {
    /// Identificador ou palavra-chave; `true` quando veio entre aspas duplas.
    Id(String, bool),
    Num(String),
    /// Texto e, se houver, o introdutor `_CHARSET`.
    Str(String, Option<String>),
    /// Bytes e o charset de um prefixo `_charset`.
    Hex(Vec<u8>, Option<String>),
    Sym(&'static str),
    Eof,
}

#[derive(Clone, Debug)]
pub struct Token {
    pub tok: Tok,
    pub start: usize,
    pub end: usize,
}

const SYMS: &[&str] = &[
    "<=>", "||", "<>", "!=", "~=", "^=", "<=", ">=", "!<", "!>", "~<", "~>", "^<", "^>", ":=", "=>", "(", ")", ",",
    ";", ".", "+", "-", "*", "/", "<", ">", "=", "?", ":", "[", "]", "{", "}", "@", "^", "%", "&", "|", "~", "!", "#",
];

/// Linha e coluna (base 1) de uma posição em bytes.
pub fn line_col(src: &str, pos: usize) -> (i32, i32) {
    let pre = &src[..pos.min(src.len())];
    let line = pre.matches('\n').count() as i32 + 1;
    let col = pre.rsplit('\n').next().map_or(0, |l| l.chars().count()) as i32 + 1;
    (line, col)
}

fn id_start(c: char) -> bool {
    c.is_ascii_alphabetic()
}
fn id_part(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_' || c == '$'
}

/// Retira o `_charset` escrito logo antes de um literal.
fn introducer(out: &mut Vec<Token>, src: &str, start: usize) -> Option<String> {
    let Some(Token { tok: Tok::Id(n, false), end, .. }) = out.last() else { return None };
    let cs = (n.starts_with('_') && src[*end..start].trim().is_empty()).then(|| n[1..].to_string())?;
    out.pop();
    Some(cs)
}

pub fn lex(src: &str) -> Res<Vec<Token>> {
    let b = src.as_bytes();
    let mut out: Vec<Token> = Vec::with_capacity(src.len() / 4 + 4);
    let mut i = 0;
    let unterminated = |p: usize| {
        let (l, c) = line_col(src, p);
        dsql(-104).gds("command_end_err2").n(l).n(c)
    };
    // Lê até a aspa de fechamento; aspas dobradas viram uma.
    let quoted = |mut i: usize, q: u8| -> Res<(String, usize)> {
        let start = i;
        i += 1;
        let mut s = String::new();
        let mut from = i;
        loop {
            if i >= b.len() {
                return Err(unterminated(start));
            }
            if b[i] == q {
                s.push_str(&src[from..i]);
                if b.get(i + 1) == Some(&q) {
                    s.push(q as char);
                    i += 2;
                    from = i;
                } else {
                    return Ok((s, i + 1));
                }
            } else {
                i += 1;
            }
        }
    };
    while i < b.len() {
        let c = src[i..].chars().next().unwrap_or(' ');
        if c.is_whitespace() || c == '\0' {
            i += c.len_utf8();
            continue;
        }
        if src[i..].starts_with("--") {
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if src[i..].starts_with("/*") {
            i = src[i + 2..].find("*/").map(|p| i + 2 + p + 2).ok_or_else(|| unterminated(i))?;
            continue;
        }
        let start = i;
        let tok;
        if c == '\'' {
            let (mut s, e) = quoted(i, b'\'')?;
            i = e;
            // Continuação do padrão SQL: 'a' <quebra de linha> 'b'
            loop {
                let ws = src[i..].len() - src[i..].trim_start().len();
                if ws > 0 && src[i..i + ws].contains('\n') && b.get(i + ws) == Some(&b'\'') {
                    let (t, e) = quoted(i + ws, b'\'')?;
                    s.push_str(&t);
                    i = e;
                } else {
                    break;
                }
            }
            tok = Tok::Str(s, introducer(&mut out, src, start));
        } else if c == '"' {
            let (s, e) = quoted(i, b'"')?;
            if s.is_empty() {
                let (l, c) = line_col(src, i);
                return Err(gds("dsql_error").gds("sqlerr").n(-104).gds("dyn_zero_len_id").gds("dsql_line_col_error").n(l).n(c));
            }
            i = e;
            tok = Tok::Id(s.trim_end().to_string(), true);
        } else if (c == 'x' || c == 'X') && b.get(i + 1) == Some(&b'\'') {
            let (mut s, e) = quoted(i + 1, b'\'')?;
            i = e;
            loop {
                let ws = src[i..].len() - src[i..].trim_start().len();
                if ws > 0 && src[i..i + ws].contains('\n') && b.get(i + ws) == Some(&b'\'') {
                    let (t, e) = quoted(i + ws, b'\'')?;
                    s.push_str(&t);
                    i = e;
                } else {
                    break;
                }
            }
            s.retain(|c| c != ' ');
            tok = Tok::Hex(unhex(&s).ok_or_else(|| unterminated(start))?, introducer(&mut out, src, start));
        } else if (c == 'q' || c == 'Q') && b.get(i + 1) == Some(&b'\'') && i + 2 < b.len() {
            let open = src[i + 2..].chars().next().unwrap_or('\'');
            let close = match open {
                '{' => '}',
                '[' => ']',
                '(' => ')',
                '<' => '>',
                c => c,
            };
            let from = i + 2 + open.len_utf8();
            let pat = format!("{close}'");
            let p = src[from..].find(&pat).ok_or_else(|| unterminated(start))?;
            i = from + p + pat.len();
            tok = Tok::Str(src[from..from + p].to_string(), None);
        } else if id_start(c) || (c == '_' && b.get(i + 1).is_some_and(|x| x.is_ascii_alphabetic())) {
            i += 1;
            while i < b.len() && id_part(b[i] as char) {
                i += 1;
            }
            tok = Tok::Id(src[start..i].to_ascii_uppercase(), false);
        } else if c.is_ascii_digit() || (c == '.' && b.get(i + 1).is_some_and(u8::is_ascii_digit)) {
            if c == '0' && matches!(b.get(i + 1), Some(b'x' | b'X')) && b.get(i + 2).is_some_and(u8::is_ascii_hexdigit) {
                i += 2;
                while i < b.len() && b[i].is_ascii_hexdigit() {
                    i += 1;
                }
            } else {
                while i < b.len() && b[i].is_ascii_digit() {
                    i += 1;
                }
                if i < b.len() && b[i] == b'.' {
                    i += 1;
                    while i < b.len() && b[i].is_ascii_digit() {
                        i += 1;
                    }
                }
                if i < b.len() && (b[i] == b'e' || b[i] == b'E') {
                    let mut j = i + 1;
                    if j < b.len() && (b[j] == b'+' || b[j] == b'-') {
                        j += 1;
                    }
                    if j < b.len() && b[j].is_ascii_digit() {
                        while j < b.len() && b[j].is_ascii_digit() {
                            j += 1;
                        }
                        i = j;
                    }
                }
            }
            tok = Tok::Num(src[start..i].to_string());
        } else if let Some(s) = SYMS.iter().find(|s| src[i..].starts_with(**s)) {
            i += s.len();
            tok = Tok::Sym(match *s {
                "!=" | "~=" | "^=" => "<>",
                "!<" | "~<" | "^<" => ">=",
                "!>" | "~>" | "^>" => "<=",
                s => s,
            });
        } else {
            let (l, col) = line_col(src, i);
            return Err(dsql(-104).gds("dsql_token_unk_err").n(l).n(col).gds("random").s(c.to_string()));
        }
        out.push(Token { tok, start, end: i });
    }
    out.push(Token { tok: Tok::Eof, start: src.trim_end().len(), end: src.len() });
    Ok(out)
}

pub fn unhex(s: &str) -> Option<Vec<u8>> {
    let b = s.as_bytes();
    if b.len() % 2 != 0 {
        return None;
    }
    b.chunks(2)
        .map(|c| Some(((c[0] as char).to_digit(16)? * 16 + (c[1] as char).to_digit(16)?) as u8))
        .collect()
}

pub fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02X}")).collect()
}

/// Verdadeiro se `w` (maiúsculas) é palavra reservada no Firebird 5.
pub fn is_reserved(w: &str) -> bool {
    use std::collections::HashSet;
    use std::sync::OnceLock;
    static R: OnceLock<HashSet<&'static str>> = OnceLock::new();
    R.get_or_init(|| {
        include_str!("../data/keywords.txt").lines().filter_map(|l| l.strip_suffix(":TRUE")).collect()
    })
    .contains(w)
}
