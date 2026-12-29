//! LIKE e SIMILAR TO.

use crate::error::*;

/// LIKE com `%`, `_` e escape opcional; casamento guloso com retrocesso linear.
pub fn like(s: &[char], p: &[char], esc: Option<char>) -> Res<bool> {
    #[derive(Clone, Copy, PartialEq)]
    enum T {
        Any,
        One,
        C(char),
    }
    let mut t = Vec::with_capacity(p.len());
    let mut i = 0;
    while i < p.len() {
        if Some(p[i]) == esc {
            i += 1;
            match p.get(i) {
                Some(&c) if c == '%' || c == '_' || Some(c) == esc => t.push(T::C(c)),
                _ => return Err(gds("escape_invalid")),
            }
        } else {
            t.push(match p[i] {
                '%' => T::Any,
                '_' => T::One,
                c => T::C(c),
            });
        }
        i += 1;
    }
    let (mut i, mut j) = (0, 0);
    let mut back: Option<(usize, usize)> = None;
    while i < s.len() {
        match t.get(j) {
            Some(T::Any) => {
                back = Some((j, i));
                j += 1;
            }
            Some(T::One) => {
                i += 1;
                j += 1;
            }
            Some(T::C(c)) if *c == s[i] => {
                i += 1;
                j += 1;
            }
            _ => match back {
                Some((bj, bi)) => {
                    j = bj + 1;
                    i = bi + 1;
                    back = Some((bj, bi + 1));
                }
                None => return Ok(false),
            },
        }
    }
    Ok(t[j..].iter().all(|x| *x == T::Any))
}

#[derive(Debug, Clone)]
enum Re {
    Char(char),
    One,
    Set(bool, Vec<(char, char)>, Vec<(char, char)>),
    Seq(Vec<Re>),
    Alt(Vec<Re>),
    Rep(Box<Re>, usize, usize),
}

struct P<'a> {
    c: &'a [char],
    i: usize,
    esc: Option<char>,
}

fn bad() -> Error {
    gds("invalid_similar_pattern")
}

impl P<'_> {
    fn peek(&self) -> Option<char> {
        self.c.get(self.i).copied()
    }
    fn alt(&mut self) -> Res<Re> {
        let mut v = vec![self.seq()?];
        while self.peek() == Some('|') {
            self.i += 1;
            v.push(self.seq()?);
        }
        Ok(if v.len() == 1 { v.remove(0) } else { Re::Alt(v) })
    }
    fn seq(&mut self) -> Res<Re> {
        let mut v = vec![];
        while let Some(c) = self.peek() {
            if c == '|' || c == ')' {
                break;
            }
            let mut a = self.atom()?;
            loop {
                let (lo, hi) = match self.peek() {
                    Some('*') => (0, usize::MAX),
                    Some('+') => (1, usize::MAX),
                    Some('?') => (0, 1),
                    Some('{') => {
                        let e = self.c[self.i..].iter().position(|&c| c == '}').ok_or_else(bad)? + self.i;
                        let t: String = self.c[self.i + 1..e].iter().collect();
                        self.i = e;
                        let n = |s: &str| s.trim().parse::<usize>().map_err(|_| bad());
                        match t.split_once(',') {
                            None => (n(&t)?, n(&t)?),
                            Some((a, "")) => (n(a)?, usize::MAX),
                            Some((a, b)) => (n(a)?, n(b)?),
                        }
                    }
                    _ => break,
                };
                self.i += 1;
                a = Re::Rep(Box::new(a), lo, hi);
            }
            v.push(a);
        }
        Ok(if v.len() == 1 { v.remove(0) } else { Re::Seq(v) })
    }
    fn atom(&mut self) -> Res<Re> {
        let c = self.peek().ok_or_else(bad)?;
        self.i += 1;
        if Some(c) == self.esc {
            let x = self.peek().ok_or_else(|| gds("escape_invalid"))?;
            self.i += 1;
            return Ok(Re::Char(x));
        }
        Ok(match c {
            '%' => Re::Rep(Box::new(Re::One), 0, usize::MAX),
            '_' => Re::One,
            '(' => {
                let r = self.alt()?;
                if self.peek() != Some(')') {
                    return Err(bad());
                }
                self.i += 1;
                r
            }
            '[' => self.set()?,
            ')' | ']' | '{' | '}' | '*' | '+' | '?' | '^' => return Err(bad()),
            c => Re::Char(c),
        })
    }
    fn set(&mut self) -> Res<Re> {
        let (mut inc, mut exc) = (vec![], vec![]);
        let mut neg = false;
        let mut first = true;
        loop {
            let c = self.peek().ok_or_else(bad)?;
            self.i += 1;
            match c {
                ']' if !first => break,
                '^' => {
                    neg = true;
                    first = false;
                    continue;
                }
                '[' if self.peek() == Some(':') => {
                    let e = self.c[self.i..].iter().position(|&c| c == ']').ok_or_else(bad)? + self.i;
                    let n: String = self.c[self.i + 1..e.saturating_sub(1)].iter().collect();
                    self.i = e + 1;
                    let r: &[(char, char)] = match n.to_uppercase().as_str() {
                        "ALPHA" => &[('a', 'z'), ('A', 'Z')],
                        "UPPER" => &[('A', 'Z')],
                        "LOWER" => &[('a', 'z')],
                        "DIGIT" => &[('0', '9')],
                        "SPACE" => &[(' ', ' ')],
                        "WHITESPACE" => &[(' ', ' '), ('\t', '\r')],
                        "ALNUM" => &[('a', 'z'), ('A', 'Z'), ('0', '9')],
                        _ => return Err(bad()),
                    };
                    if neg { &mut exc } else { &mut inc }.extend_from_slice(r);
                }
                c => {
                    let c = if Some(c) == self.esc {
                        let x = self.peek().ok_or_else(bad)?;
                        self.i += 1;
                        x
                    } else {
                        c
                    };
                    let mut hi = c;
                    if self.peek() == Some('-') && self.c.get(self.i + 1).is_some_and(|&x| x != ']') {
                        hi = self.c[self.i + 1];
                        self.i += 2;
                    }
                    if neg { &mut exc } else { &mut inc }.push((c, hi));
                }
            }
            first = false;
        }
        Ok(Re::Set(neg && inc.is_empty(), inc, exc))
    }
}

// Autômato não determinístico: tempo proporcional a texto x padrão.
#[derive(Debug)]
enum N {
    C(Re),
    Split(usize, usize),
    Jmp(usize),
    End,
}

fn build(r: &Re, o: &mut Vec<N>) -> Res<()> {
    if o.len() > 50_000 {
        return Err(bad());
    }
    match r {
        Re::Char(_) | Re::One | Re::Set(..) => o.push(N::C(r.clone())),
        Re::Seq(v) => {
            for x in v {
                build(x, o)?;
            }
        }
        Re::Alt(v) => {
            let mut ends = vec![];
            for (k, x) in v.iter().enumerate() {
                if k + 1 < v.len() {
                    let s = o.len();
                    o.push(N::End);
                    build(x, o)?;
                    ends.push(o.len());
                    o.push(N::End);
                    o[s] = N::Split(s + 1, o.len());
                } else {
                    build(x, o)?;
                }
            }
            let e = o.len();
            for x in ends {
                o[x] = N::Jmp(e);
            }
        }
        Re::Rep(x, lo, hi) => {
            for _ in 0..*lo {
                build(x, o)?;
            }
            if *hi == usize::MAX {
                let s = o.len();
                o.push(N::End);
                build(x, o)?;
                o.push(N::Jmp(s));
                o[s] = N::Split(s + 1, o.len());
            } else {
                let mut ss = vec![];
                for _ in *lo..*hi {
                    ss.push(o.len());
                    o.push(N::End);
                    build(x, o)?;
                }
                let e = o.len();
                for s in ss {
                    o[s] = N::Split(s + 1, e);
                }
            }
        }
    }
    Ok(())
}

pub struct Similar(Vec<N>);

impl Similar {
    pub fn new(p: &str, esc: Option<char>) -> Res<Similar> {
        let c: Vec<char> = p.chars().collect();
        let mut x = P { c: &c, i: 0, esc };
        let r = x.alt()?;
        if x.i < c.len() {
            return Err(bad());
        }
        let mut o = vec![];
        build(&r, &mut o)?;
        o.push(N::End);
        Ok(Similar(o))
    }
    fn add(&self, set: &mut Vec<usize>, seen: &mut [bool], i: usize) {
        let mut st = vec![i];
        while let Some(i) = st.pop() {
            if std::mem::replace(&mut seen[i], true) {
                continue;
            }
            match &self.0[i] {
                N::Jmp(a) => st.push(*a),
                N::Split(a, b) => {
                    st.push(*b);
                    st.push(*a);
                }
                _ => set.push(i),
            }
        }
    }
    pub fn matches(&self, s: &[char]) -> bool {
        let mut cur = vec![];
        self.add(&mut cur, &mut vec![false; self.0.len()], 0);
        for &c in s {
            let mut next = vec![];
            let mut seen = vec![false; self.0.len()];
            for &i in &cur {
                if let N::C(r) = &self.0[i] {
                    let hit = |v: &[(char, char)]| v.iter().any(|&(a, b)| a <= c && c <= b);
                    let ok = match r {
                        Re::Char(x) => *x == c,
                        Re::One => true,
                        Re::Set(all, inc, exc) => (*all || hit(inc)) && !hit(exc),
                        _ => false,
                    };
                    if ok {
                        self.add(&mut next, &mut seen, i + 1);
                    }
                }
            }
            if next.is_empty() {
                return false;
            }
            cur = next;
        }
        cur.iter().any(|&i| matches!(self.0[i], N::End))
    }
}

/// `SUBSTRING(texto SIMILAR 'R1#"R2#"R3' ESCAPE '#')`: parte que casa com R2.
pub fn substring(s: &str, p: &str, esc: char) -> Res<Option<String>> {
    let sep = format!("{esc}\"");
    let v: Vec<&str> = p.split(&sep).collect();
    if v.len() != 3 {
        return Err(bad());
    }
    let r = [Similar::new(v[0], Some(esc))?, Similar::new(v[1], Some(esc))?, Similar::new(v[2], Some(esc))?];
    let c: Vec<char> = s.chars().collect();
    // R1 o mais curto possível; R3 idem.
    for a in 0..=c.len() {
        if !r[0].matches(&c[..a]) {
            continue;
        }
        for b in (a..=c.len()).rev() {
            if r[2].matches(&c[b..]) && r[1].matches(&c[a..b]) {
                return Ok(Some(c[a..b].iter().collect()));
            }
        }
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn l(s: &str, p: &str) -> bool {
        like(&s.chars().collect::<Vec<_>>(), &p.chars().collect::<Vec<_>>(), Some('\\')).unwrap()
    }
    fn s(t: &str, p: &str) -> bool {
        Similar::new(p, Some('\\')).unwrap().matches(&t.chars().collect::<Vec<_>>())
    }
    #[test]
    fn patterns() {
        assert!(l("abcabd", "%ab_") && l("", "%") && !l("a", "") && l("50%", "50\\%") && !l("50x", "50\\%"));
        assert!(s("2020-01-15", "[0-9]{4}-[0-9]{2}-[0-9]{2}") && !s("x", "[^a-z]") && s("aaab", "a+b") && s("cat", "(dog|cat)"));
        assert!(s("ab12", "[[:ALPHA:]]+[[:DIGIT:]]{1,3}") && !s("ab1234", "[[:ALPHA:]]+[[:DIGIT:]]{1,3}"));
        // Padrão que explode em motores com retrocesso.
        assert!(!s(&"a".repeat(60), "(a|a)*(a|a)*(a|a)*b"));
        assert_eq!(substring("abc123def", "[a-z]*#\"[0-9]+#\"[a-z]*", '#').unwrap().as_deref(), Some("123"));
    }
}
