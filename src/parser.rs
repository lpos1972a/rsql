//! Parser descendente recursivo: expressões, consultas e DML.
//! PSQL e DDL ficam em `parser_ddl.rs`.

use crate::ast::*;
use crate::error::*;
use crate::lexer::*;

pub struct Parser<'a> {
    pub src: &'a str,
    pub toks: Vec<Token>,
    pub pos: usize,
    pub nparams: usize,
    depth: u32,
    /// Dentro de PSQL (habilita INTO e desabilita `?`).
    pub psql: bool,
    /// Num valor padrão, COLLATE é da coluna, não da expressão.
    pub default: bool,
}

pub fn parse(src: &str) -> Res<(Stmt, usize)> {
    let mut p = Parser::new(src)?;
    let s = p.statement()?;
    p.eat(";");
    if !p.at_eof() {
        return Err(p.unexpected());
    }
    Ok((s, p.nparams))
}

pub fn parse_expr(src: &str) -> Res<Ex> {
    let mut p = Parser::new(src)?;
    p.psql = true;
    let e = p.expr()?;
    if p.at_eof() { Ok(e) } else { Err(p.unexpected()) }
}

pub fn parse_query(src: &str) -> Res<Query> {
    let mut p = Parser::new(src)?;
    let q = p.query()?;
    p.eat(";");
    if p.at_eof() { Ok(q) } else { Err(p.unexpected()) }
}

const AGGS: &[&str] = &[
    "COUNT", "SUM", "AVG", "MIN", "MAX", "LIST", "STDDEV_POP", "STDDEV_SAMP", "VAR_POP", "VAR_SAMP", "COVAR_POP",
    "COVAR_SAMP", "CORR", "REGR_AVGX", "REGR_AVGY", "REGR_COUNT", "REGR_INTERCEPT", "REGR_R2", "REGR_SLOPE",
    "REGR_SXX", "REGR_SXY", "REGR_SYY",
];
const WINS: &[&str] = &[
    "ROW_NUMBER", "RANK", "DENSE_RANK", "PERCENT_RANK", "CUME_DIST", "NTILE", "LAG", "LEAD", "FIRST_VALUE",
    "LAST_VALUE", "NTH_VALUE",
];

impl<'a> Parser<'a> {
    pub fn new(src: &'a str) -> Res<Self> {
        Ok(Parser { src, toks: lex(src)?, pos: 0, nparams: 0, depth: 0, psql: false, default: false })
    }

    // ---- primitivas ----
    pub fn tok(&self) -> &Tok {
        &self.toks[self.pos.min(self.toks.len() - 1)].tok
    }
    pub fn tok_at(&self, n: usize) -> &Tok {
        &self.toks[(self.pos + n).min(self.toks.len() - 1)].tok
    }
    pub fn at_eof(&self) -> bool {
        *self.tok() == Tok::Eof
    }
    pub fn start(&self) -> usize {
        self.toks[self.pos.min(self.toks.len() - 1)].start
    }
    pub fn prev_end(&self) -> usize {
        if self.pos == 0 { 0 } else { self.toks[self.pos - 1].end }
    }
    pub fn unexpected(&self) -> Error {
        let t = &self.toks[self.pos.min(self.toks.len() - 1)];
        let (l, c) = line_col(self.src, t.start);
        if t.tok == Tok::Eof {
            // O fim inesperado é atribuído ao último token lido.
            let last = self.pos.min(self.toks.len() - 1).saturating_sub(1);
            let (l, c) = line_col(self.src, self.toks[last].start);
            return dsql(-104).gds("command_end_err2").n(l).n(c);
        }
        dsql(-104).gds("dsql_token_unk_err").n(l).n(c).gds("random").s(&self.src[t.start..t.end])
    }
    pub fn is(&self, w: &str) -> bool {
        self.is_at(0, w)
    }
    pub fn is_at(&self, n: usize, w: &str) -> bool {
        match self.tok_at(n) {
            Tok::Id(s, false) => s == w,
            Tok::Sym(s) => *s == w,
            _ => false,
        }
    }
    pub fn eat(&mut self, w: &str) -> bool {
        if self.is(w) {
            self.pos += 1;
            true
        } else {
            false
        }
    }
    /// Consome uma sequência de palavras, se todas estiverem presentes.
    pub fn eat_all(&mut self, ws: &str) -> bool {
        let mut n = 0;
        for w in ws.split(' ') {
            if !self.is_at(n, w) {
                return false;
            }
            n += 1;
        }
        self.pos += n;
        true
    }
    pub fn expect(&mut self, w: &str) -> Res<()> {
        for x in w.split(' ') {
            if !self.eat(x) {
                return Err(self.unexpected());
            }
        }
        Ok(())
    }
    pub fn ident(&mut self) -> Res<String> {
        match self.tok() {
            Tok::Id(s, q) if *q || !is_reserved(s) => {
                let s = s.clone();
                if s.chars().count() > 63 {
                    return Err(gds("dsql_error").gds("dyn_name_longer").s(s));
                }
                self.pos += 1;
                Ok(s)
            }
            _ => Err(self.unexpected()),
        }
    }
    pub fn ident_list(&mut self) -> Res<Vec<String>> {
        self.expect("(")?;
        let mut v = vec![self.ident()?];
        while self.eat(",") {
            v.push(self.ident()?);
        }
        self.expect(")")?;
        Ok(v)
    }
    pub fn string(&mut self) -> Res<String> {
        if let Tok::Str(s, _) = self.tok() {
            let s = s.clone();
            self.pos += 1;
            return Ok(s);
        }
        Err(self.unexpected())
    }
    pub fn int(&mut self) -> Res<i64> {
        let neg = self.eat("-");
        if !neg {
            self.eat("+");
        }
        if let Tok::Num(s) = self.tok() {
            let v = if let Some(h) = s.strip_prefix("0x").or(s.strip_prefix("0X")) {
                i64::from_str_radix(h, 16).ok()
            } else {
                format!("{}{s}", if neg { "-" } else { "" }).parse().ok()
            };
            if let Some(v) = v {
                self.pos += 1;
                return Ok(v);
            }
        }
        Err(self.unexpected())
    }
    /// Executa `f` e devolve também o texto fonte consumido.
    pub fn with_src<T>(&mut self, f: impl FnOnce(&mut Self) -> Res<T>) -> Res<Src<T>> {
        let s = self.start();
        let node = f(self)?;
        Ok(Src { text: self.src[s..self.prev_end().max(s)].to_string(), start: s, node })
    }
    pub fn enter(&mut self) -> Res<()> {
        self.depth += 1;
        if self.depth > 400 {
            return Err(dsql(-104).gds("dsql_max_nesting").n(512));
        }
        Ok(())
    }
    pub fn leave(&mut self) {
        self.depth -= 1;
    }

    // ---- expressões ----
    pub fn expr(&mut self) -> Res<Ex> {
        self.enter()?;
        let r = self.or_expr();
        self.leave();
        r
    }
    fn or_expr(&mut self) -> Res<Ex> {
        let mut l = self.and_expr()?;
        while self.eat("OR") {
            l = Ex::Bin(BinOp::Or, Box::new(l), Box::new(self.and_expr()?));
        }
        Ok(l)
    }
    fn and_expr(&mut self) -> Res<Ex> {
        let mut l = self.not_expr()?;
        while self.eat("AND") {
            l = Ex::Bin(BinOp::And, Box::new(l), Box::new(self.not_expr()?));
        }
        Ok(l)
    }
    fn not_expr(&mut self) -> Res<Ex> {
        if self.eat("NOT") {
            self.enter()?;
            let e = self.not_expr();
            self.leave();
            return Ok(Ex::Not(Box::new(e?)));
        }
        self.predicate()
    }
    fn predicate(&mut self) -> Res<Ex> {
        let mut l = self.additive()?;
        loop {
            let op = match self.tok() {
                Tok::Sym("=") => BinOp::Eq,
                Tok::Sym("<>") => BinOp::Ne,
                Tok::Sym("<") => BinOp::Lt,
                Tok::Sym("<=") => BinOp::Le,
                Tok::Sym(">") => BinOp::Gt,
                Tok::Sym(">=") => BinOp::Ge,
                Tok::Id(_, false) => {
                    let not = self.is("NOT")
                        && ["LIKE", "IN", "BETWEEN", "CONTAINING", "STARTING", "SIMILAR"].iter().any(|k| self.is_at(1, k));
                    if not {
                        self.pos += 1;
                    }
                    let bl = Box::new(l);
                    let r = if self.eat("IS") {
                        let neg = self.eat("NOT");
                        let e = if self.eat("NULL") {
                            Ex::IsNull(bl)
                        } else if self.eat("TRUE") {
                            Ex::Bin(BinOp::Same, bl, Box::new(Ex::Bool(true)))
                        } else if self.eat("FALSE") {
                            Ex::Bin(BinOp::Same, bl, Box::new(Ex::Bool(false)))
                        } else if self.eat("UNKNOWN") {
                            Ex::IsNull(bl)
                        } else {
                            self.expect("DISTINCT FROM")?;
                            let r = Box::new(self.additive()?);
                            let same = Ex::Bin(BinOp::Same, bl, r);
                            l = if neg { same } else { Ex::Not(Box::new(same)) };
                            continue;
                        };
                        if neg { Ex::Not(Box::new(e)) } else { e }
                    } else if self.eat("LIKE") {
                        let p = Box::new(self.additive()?);
                        let esc = if self.eat("ESCAPE") { Some(Box::new(self.additive()?)) } else { None };
                        Ex::Like(bl, p, esc)
                    } else if self.is_at(1, "TO") && self.eat("SIMILAR") {
                        self.expect("TO")?;
                        let p = Box::new(self.additive()?);
                        let esc = if self.eat("ESCAPE") { Some(Box::new(self.additive()?)) } else { None };
                        Ex::Similar(bl, p, esc)
                    } else if self.eat("BETWEEN") {
                        let a = Box::new(self.additive()?);
                        self.expect("AND")?;
                        Ex::Between(bl, a, Box::new(self.additive()?))
                    } else if self.eat("CONTAINING") {
                        Ex::Containing(bl, Box::new(self.additive()?))
                    } else if self.eat("STARTING") {
                        self.eat("WITH");
                        Ex::Starting(bl, Box::new(self.additive()?))
                    } else if self.eat("IN") {
                        self.expect("(")?;
                        let e = if self.at_query() {
                            Ex::InSub(bl, Box::new(self.query()?))
                        } else {
                            Ex::In(bl, self.exprs()?)
                        };
                        self.expect(")")?;
                        e
                    } else {
                        return Ok(*bl);
                    };
                    l = if not { Ex::Not(Box::new(r)) } else { r };
                    continue;
                }
                _ => return Ok(l),
            };
            self.pos += 1;
            for (k, all) in [("ALL", true), ("ANY", false), ("SOME", false)] {
                if self.is(k) && self.is_at(1, "(") {
                    self.pos += 2;
                    let q = self.query()?;
                    self.expect(")")?;
                    return Ok(Ex::Quant(op, all, Box::new(l), Box::new(q)));
                }
            }
            l = Ex::Bin(op, Box::new(l), Box::new(self.additive()?));
        }
    }
    fn additive(&mut self) -> Res<Ex> {
        let mut l = self.mult()?;
        loop {
            let op = if self.eat("+") {
                BinOp::Add
            } else if self.eat("-") {
                BinOp::Sub
            } else {
                return Ok(l);
            };
            l = Ex::Bin(op, Box::new(l), Box::new(self.mult()?));
        }
    }
    fn mult(&mut self) -> Res<Ex> {
        let mut l = self.concat()?;
        loop {
            let op = if self.eat("*") {
                BinOp::Mul
            } else if self.eat("/") {
                BinOp::Div
            } else {
                return Ok(l);
            };
            l = Ex::Bin(op, Box::new(l), Box::new(self.concat()?));
        }
    }
    fn concat(&mut self) -> Res<Ex> {
        let mut l = self.unary()?;
        while self.eat("||") {
            l = Ex::Bin(BinOp::Concat, Box::new(l), Box::new(self.unary()?));
        }
        Ok(l)
    }
    fn unary(&mut self) -> Res<Ex> {
        if self.eat("-") {
            if let Tok::Num(s) = self.tok() {
                if !s.starts_with("0x") && !s.starts_with("0X") {
                    let e = Ex::Num(format!("-{s}"));
                    self.pos += 1;
                    return self.postfix(e);
                }
            }
            self.enter()?;
            let e = self.unary();
            self.leave();
            return Ok(Ex::Neg(Box::new(e?)));
        }
        if self.eat("+") {
            return self.unary();
        }
        let p = self.primary()?;
        self.postfix(p)
    }
    fn postfix(&mut self, mut e: Ex) -> Res<Ex> {
        loop {
            if !self.default && self.eat("COLLATE") {
                e = Ex::Collate(Box::new(e), self.ident()?);
            } else if self.is("AT") && self.is_at(1, "LOCAL") {
                self.pos += 2;
                e = Ex::AtZone(Box::new(e), None);
            } else if self.eat_all("AT TIME ZONE") {
                let z = self.primary()?;
                e = Ex::AtZone(Box::new(e), Some(Box::new(z)));
            } else {
                return Ok(e);
            }
        }
    }
    pub fn exprs(&mut self) -> Res<Vec<Ex>> {
        let mut v = vec![self.expr()?];
        while self.eat(",") {
            v.push(self.expr()?);
        }
        Ok(v)
    }
    pub fn at_query(&self) -> bool {
        let mut n = 0;
        while self.is_at(n, "(") {
            n += 1;
        }
        self.is_at(n, "SELECT") || self.is_at(n, "WITH")
    }
    fn call(name: &str, args: Vec<Ex>) -> Ex {
        Ex::Call(None, name.into(), args)
    }
    fn lit(s: &str) -> Ex {
        Ex::Str(s.into(), None)
    }

    fn primary(&mut self) -> Res<Ex> {
        let t = self.tok().clone();
        match t {
            Tok::Num(s) => {
                self.pos += 1;
                Ok(Ex::Num(s))
            }
            Tok::Str(s, cs) => {
                self.pos += 1;
                Ok(Ex::Str(s, cs))
            }
            Tok::Hex(b, cs) => {
                self.pos += 1;
                Ok(Ex::Hex(b, cs))
            }
            Tok::Sym("?") => {
                self.pos += 1;
                self.nparams += 1;
                Ok(Ex::Param(self.nparams - 1))
            }
            Tok::Sym(":") => {
                self.pos += 1;
                let n = match self.tok() {
                    Tok::Id(s, _) => s.clone(),
                    _ => return Err(self.unexpected()),
                };
                self.pos += 1;
                if (n == "NEW" || n == "OLD" || self.is(".")) && self.eat(".") {
                    let c = self.ident()?;
                    return self.subscript(vec![n, c]);
                }
                Ok(Ex::Var(n))
            }
            Tok::Sym("(") => {
                // Pode ser subconsulta ou expressão entre parênteses.
                if self.at_query() {
                    let save = (self.pos, self.nparams);
                    self.pos += 1;
                    if let Ok(q) = self.query() {
                        if self.eat(")") {
                            return Ok(Ex::Sub(Box::new(q)));
                        }
                    }
                    if !self.toks[save.0 + 1].tok.eq(&Tok::Sym("(")) {
                        (self.pos, self.nparams) = save;
                        self.pos += 1;
                        self.query()?;
                        return Err(self.unexpected());
                    }
                    (self.pos, self.nparams) = save;
                }
                self.pos += 1;
                let e = self.expr()?;
                self.expect(")")?;
                Ok(e)
            }
            Tok::Id(name, true) => {
                self.pos += 1;
                self.name_rest(name)
            }
            Tok::Id(name, false) => self.word(name),
            _ => Err(self.unexpected()),
        }
    }

    /// Nome já consumido: qualificação, chamada de função ou coluna.
    fn name_rest(&mut self, name: String) -> Res<Ex> {
        if self.eat(".") {
            if self.is("RDB$DB_KEY") {
                self.pos += 1;
                return Ok(Ex::Name(vec![name, "RDB$DB_KEY".into()]));
            }
            let c = self.ident()?;
            if self.eat("(") {
                let args = self.call_args()?;
                return Ok(Ex::Call(Some(name), c, args));
            }
            return self.subscript(vec![name, c]);
        }
        if self.eat("(") {
            let args = self.call_args()?;
            return Ok(Ex::Call(None, name, args));
        }
        self.subscript(vec![name])
    }
    fn subscript(&mut self, n: Vec<String>) -> Res<Ex> {
        let e = Ex::Name(n);
        if !self.eat("[") {
            return Ok(e);
        }
        let v = self.exprs()?;
        self.expect("]")?;
        Ok(Ex::Elem(Box::new(e), v))
    }
    fn call_args(&mut self) -> Res<Vec<Ex>> {
        if self.eat(")") {
            return Ok(vec![]);
        }
        let v = self.exprs()?;
        self.expect(")")?;
        Ok(v)
    }

    fn word(&mut self, w: String) -> Res<Ex> {
        let paren = self.is_at(1, "(");
        let strnext = matches!(self.tok_at(1), Tok::Str(..));
        self.pos += 1;
        match w.as_str() {
            "NULL" => return Ok(Ex::Null),
            "VALUE" => return Ok(Ex::Name(vec![w])),
            "TRUE" => return Ok(Ex::Bool(true)),
            "FALSE" => return Ok(Ex::Bool(false)),
            "DATE" if strnext => return Ok(Ex::Date(self.string()?)),
            "TIME" if strnext => return Ok(Ex::Time(self.string()?)),
            "TIMESTAMP" if strnext => return Ok(Ex::Timestamp(self.string()?)),
            "CASE" => return self.case(),
            "EXISTS" | "SINGULAR" if paren => {
                self.pos += 1;
                let q = Box::new(self.query()?);
                self.expect(")")?;
                return Ok(if w == "EXISTS" { Ex::Exists(q) } else { Ex::Singular(q) });
            }
            "NEXT" if self.eat_all("VALUE FOR") => return Ok(Ex::NextVal(self.ident()?)),
            "CURRENT_TIME" | "CURRENT_TIMESTAMP" | "LOCALTIME" | "LOCALTIMESTAMP" => {
                let mut args = vec![];
                if self.eat("(") {
                    args.push(self.expr()?);
                    self.expect(")")?;
                }
                return Ok(Ex::Call(None, w, args));
            }
            "CURRENT_DATE" | "CURRENT_USER" | "CURRENT_ROLE" | "USER" | "CURRENT_CONNECTION" | "CURRENT_TRANSACTION"
            | "ROW_COUNT" | "SQLCODE" | "GDSCODE" | "SQLSTATE" | "INSERTING" | "UPDATING" | "DELETING"
            | "RESETTING" => return Ok(Ex::Call(None, w, vec![])),
            _ => {}
        }
        if paren {
            if AGGS.contains(&w.as_str()) || WINS.contains(&w.as_str()) {
                self.pos += 1;
                return self.aggregate(w);
            }
            let save = self.pos;
            self.pos += 1;
            if let Some(e) = self.special(&w)? {
                self.expect(")")?;
                return Ok(e);
            }
            self.pos = save;
        }
        const FN_KW: &[&str] = &[
            "ABS", "LEFT", "RIGHT", "UPPER", "LOWER", "CHAR_LENGTH", "CHARACTER_LENGTH", "BIT_LENGTH", "OCTET_LENGTH",
            "MINVALUE", "MAXVALUE", "SIN", "COS", "TAN", "SINH", "COSH", "TANH", "ASIN", "ACOS", "ATAN", "ASINH",
            "ACOSH", "ATANH", "CEIL", "CEILING", "EXP", "FLOOR", "LN", "LOG", "LOG10", "MOD", "POWER", "SQRT",
        ];
        if is_reserved(&w) && !(paren && FN_KW.contains(&w.as_str())) && !matches!(w.as_str(), "RDB$DB_KEY" | "RDB$RECORD_VERSION") && !(paren && w.starts_with("RDB$")) {
            self.pos -= 1;
            return Err(self.unexpected());
        }
        self.name_rest(w)
    }

    fn case(&mut self) -> Res<Ex> {
        let operand = if self.is("WHEN") { None } else { Some(Box::new(self.expr()?)) };
        let mut whens = vec![];
        while self.eat("WHEN") {
            let c = self.expr()?;
            self.expect("THEN")?;
            whens.push((c, self.expr()?));
        }
        if whens.is_empty() {
            return Err(self.unexpected());
        }
        let els = if self.eat("ELSE") { Some(Box::new(self.expr()?)) } else { None };
        self.expect("END")?;
        Ok(Ex::Case(operand, whens, els))
    }

    /// Funções com sintaxe própria. O `(` já foi consumido; `None` = função comum.
    fn special(&mut self, w: &str) -> Res<Option<Ex>> {
        let e = match w {
            "CAST" => {
                let e = self.expr()?;
                self.expect("AS")?;
                // As dimensões são aceitas em CAST, mas não mudam o tipo.
                let t = TypeRef { dims: vec![], ..self.type_dims(true)? };
                Ex::Cast(Box::new(e), t)
            }
            "EXTRACT" => {
                let Tok::Id(p, _) = self.tok().clone() else { return Err(self.unexpected()) };
                self.pos += 1;
                self.expect("FROM")?;
                Self::call("EXTRACT", vec![Self::lit(&p), self.expr()?])
            }
            "FIRST_DAY" | "LAST_DAY" => {
                self.expect("OF")?;
                let Tok::Id(p, _) = self.tok().clone() else { return Err(self.unexpected()) };
                self.pos += 1;
                self.expect("FROM")?;
                Self::call(w, vec![Self::lit(&p), self.expr()?])
            }
            "SUBSTRING" => {
                let e = self.expr()?;
                if self.eat("SIMILAR") {
                    let p = self.expr()?;
                    self.expect("ESCAPE")?;
                    Self::call("SUBSTRING_SIMILAR", vec![e, p, self.expr()?])
                } else {
                    let mut a = vec![e];
                    if self.eat("FROM") || self.eat(",") {
                        a.push(self.expr()?);
                    } else {
                        return Err(self.unexpected());
                    }
                    if self.eat("FOR") || self.eat(",") {
                        a.push(self.expr()?);
                    }
                    Self::call("SUBSTRING", a)
                }
            }
            "TRIM" => {
                let mut side = "BOTH";
                let mut kw = false;
                for s in ["BOTH", "LEADING", "TRAILING"] {
                    if self.eat(s) {
                        side = s;
                        kw = true;
                    }
                }
                if kw && self.eat("FROM") {
                    Self::call("TRIM", vec![Self::lit(side), self.expr()?])
                } else {
                    let a = self.expr()?;
                    if self.eat("FROM") {
                        let b = self.expr()?;
                        Self::call("TRIM", vec![Self::lit(side), b, a])
                    } else {
                        Self::call("TRIM", vec![Self::lit(side), a])
                    }
                }
            }
            "POSITION" => {
                let a = self.additive()?;
                if self.eat("IN") {
                    Self::call("POSITION", vec![a, self.expr()?])
                } else {
                    let mut v = vec![a];
                    while self.eat(",") {
                        v.push(self.expr()?);
                    }
                    Self::call("POSITION", v)
                }
            }
            "OVERLAY" => {
                let mut v = vec![self.expr()?];
                self.expect("PLACING")?;
                v.push(self.expr()?);
                self.expect("FROM")?;
                v.push(self.expr()?);
                if self.eat("FOR") {
                    v.push(self.expr()?);
                }
                Self::call("OVERLAY", v)
            }
            "DATEADD" => {
                const U: &[&str] = &["YEAR", "QUARTER", "MONTH", "WEEK", "DAY", "HOUR", "MINUTE", "SECOND", "MILLISECOND"];
                if let Tok::Id(u, false) = self.tok().clone() {
                    if U.contains(&u.as_str()) && self.is_at(1, ",") {
                        self.pos += 2;
                        let n = self.expr()?;
                        self.expect(",")?;
                        return Ok(Some(Self::call("DATEADD", vec![Self::lit(&u), n, self.expr()?])));
                    }
                }
                let n = self.expr()?;
                let Tok::Id(u, false) = self.tok().clone() else { return Err(self.unexpected()) };
                if !U.contains(&u.as_str()) {
                    return Err(self.unexpected());
                }
                self.pos += 1;
                self.expect("TO")?;
                Self::call("DATEADD", vec![Self::lit(&u), n, self.expr()?])
            }
            "DATEDIFF" => {
                let Tok::Id(u, false) = self.tok().clone() else { return Err(self.unexpected()) };
                self.pos += 1;
                if self.eat("FROM") {
                    let a = self.expr()?;
                    self.expect("TO")?;
                    Self::call("DATEDIFF", vec![Self::lit(&u), a, self.expr()?])
                } else {
                    self.expect(",")?;
                    let a = self.expr()?;
                    self.expect(",")?;
                    Self::call("DATEDIFF", vec![Self::lit(&u), a, self.expr()?])
                }
            }
            "HASH" | "CRYPT_HASH" => {
                let mut v = vec![self.expr()?];
                if self.eat("USING") {
                    let Tok::Id(a, _) = self.tok().clone() else { return Err(self.unexpected()) };
                    self.pos += 1;
                    v.push(Self::lit(&a));
                }
                Self::call(w, v)
            }
            "ENCRYPT" | "DECRYPT" => {
                // Argumentos fixos: dado, algoritmo, modo, chave, vetor, ordem do contador, contador.
                let d = self.expr()?;
                self.expect("USING")?;
                let alg = self.ident()?.to_uppercase();
                let mode = if self.eat("MODE") { self.ident()?.to_string() } else { String::new() };
                self.expect("KEY")?;
                let key = self.expr()?;
                let iv = if self.eat("IV") { self.expr()? } else { Ex::Null };
                let order = ["CTR_BIG_ENDIAN", "CTR_LITTLE_ENDIAN"].into_iter().find(|x| self.eat(x)).unwrap_or("");
                let ctr = if self.eat("CTR_LENGTH") || self.eat("COUNTER") { self.expr()? } else { Ex::Null };
                Self::call(w, vec![d, Self::lit(&alg), Self::lit(&mode), key, iv, Self::lit(order), ctr])
            }
            "RSA_ENCRYPT" | "RSA_DECRYPT" | "RSA_SIGN_HASH" | "RSA_VERIFY_HASH" => {
                // Argumentos fixos: dado, chave, rótulo ou sal, resumo, preenchimento e assinatura.
                let mut v = vec![self.expr()?];
                let sig = if w == "RSA_VERIFY_HASH" {
                    self.expect("SIGNATURE")?;
                    Some(self.expr()?)
                } else {
                    None
                };
                self.expect("KEY")?;
                v.push(self.expr()?);
                let label = if !w.ends_with("HASH") && self.eat("LPARAM") { Some(self.expr()?) } else { None };
                let hash = if self.eat("HASH") { self.ident()?.to_uppercase() } else { "SHA256".into() };
                let salt = if w.ends_with("HASH") && self.eat("SALT_LENGTH") { Some(self.expr()?) } else { None };
                v.push(label.or(salt).unwrap_or(Ex::Null));
                v.push(Self::lit(&hash));
                v.push(Self::lit(if self.eat("PKCS_1_5") { "PKCS_1_5" } else { "" }));
                v.extend(sig);
                Self::call(w, v)
            }
            "GEN_ID" => {
                let g = self.ident()?;
                self.expect(",")?;
                Ex::GenId(g, Box::new(self.expr()?))
            }
            "RDB$ERROR" => {
                let Tok::Id(a, _) = self.tok().clone() else { return Err(self.unexpected()) };
                self.pos += 1;
                Self::call(w, vec![Self::lit(&a)])
            }
            "MAKE_DBKEY" => Self::call(w, self.exprs()?),
            _ => return Ok(None),
        };
        Ok(Some(e))
    }

    fn aggregate(&mut self, name: String) -> Res<Ex> {
        let mut a = Agg { name, args: vec![], distinct: false, filter: None, over: None, from_last: false };
        if self.eat("*") {
            if a.name != "COUNT" {
                self.pos -= 1;
                return Err(self.unexpected());
            }
        } else {
            // A gramática fixa o número de argumentos.
            let (min, max) = match a.name.as_str() {
                "ROW_NUMBER" | "RANK" | "DENSE_RANK" | "PERCENT_RANK" | "CUME_DIST" => (0, 0),
                "LIST" => (1, 2),
                "LAG" | "LEAD" => (1, 3),
                "NTH_VALUE" | "COVAR_POP" | "COVAR_SAMP" | "CORR" => (2, 2),
                n if n.starts_with("REGR_") => (2, 2),
                _ => (1, 1),
            };
            if (max == 1 || a.name == "LIST") && AGGS.contains(&a.name.as_str()) && !self.eat("ALL") {
                a.distinct = self.eat("DISTINCT");
            }
            while a.args.len() < max && (a.args.len() < min || self.is(",")) {
                if !a.args.is_empty() {
                    self.expect(",")?;
                }
                a.args.push(self.expr()?);
            }
        }
        self.expect(")")?;
        if self.is("FROM") && (self.is_at(1, "FIRST") || self.is_at(1, "LAST")) {
            a.from_last = self.is_at(1, "LAST");
            self.pos += 2;
        }
        if self.is("FILTER") && self.is_at(1, "(") {
            self.pos += 2;
            self.expect("WHERE")?;
            a.filter = Some(self.expr()?);
            self.expect(")")?;
        }
        if self.eat("OVER") {
            a.over = Some(if self.eat("(") {
                let w = self.window()?;
                self.expect(")")?;
                w
            } else {
                Window { base: Some(self.ident()?), ..Default::default() }
            });
        } else if WINS.contains(&a.name.as_str()) {
            return Err(self.unexpected());
        }
        Ok(Ex::Agg(Box::new(a)))
    }

    fn window(&mut self) -> Res<Window> {
        let mut w = Window::default();
        if !["PARTITION", "ORDER", "ROWS", "RANGE", ")"].iter().any(|k| self.is(k)) {
            w.base = Some(self.ident()?);
        }
        if self.eat("PARTITION") {
            self.expect("BY")?;
            w.partition = self.exprs()?;
        }
        if self.eat("ORDER") {
            self.expect("BY")?;
            w.order = self.order_items()?;
        }
        let rows = self.is("ROWS");
        if rows || self.is("RANGE") {
            self.pos += 1;
            let (start, end) = if self.eat("BETWEEN") {
                let s = self.bound()?;
                self.expect("AND")?;
                (s, self.bound()?)
            } else {
                (self.bound()?, Bound::Current)
            };
            let mut exclude = Exclude::None;
            if self.eat("EXCLUDE") {
                exclude = if self.eat_all("NO OTHERS") {
                    Exclude::None
                } else if self.eat_all("CURRENT ROW") {
                    Exclude::Current
                } else if self.eat("GROUP") {
                    Exclude::Group
                } else {
                    self.expect("TIES")?;
                    Exclude::Ties
                };
            }
            w.frame = Some(WinFrame { rows, start, end, exclude });
        }
        Ok(w)
    }
    fn bound(&mut self) -> Res<Bound> {
        if self.eat_all("CURRENT ROW") {
            return Ok(Bound::Current);
        }
        if self.eat("UNBOUNDED") {
            if self.eat("PRECEDING") {
                return Ok(Bound::UnboundedPreceding);
            }
            self.expect("FOLLOWING")?;
            return Ok(Bound::UnboundedFollowing);
        }
        let e = self.expr()?;
        if self.eat("PRECEDING") {
            return Ok(Bound::Preceding(e));
        }
        self.expect("FOLLOWING")?;
        Ok(Bound::Following(e))
    }

    // ---- tipos ----
    pub fn type_ref(&mut self) -> Res<TypeRef> {
        self.type_dims(false)
    }
    /// Tipo de coluna ou domínio, que pode ser um array.
    pub fn type_dims(&mut self, array: bool) -> Res<TypeRef> {
        let mut t = TypeRef { spec: self.type_spec()?, not_null: false, collate: None, dims: vec![] };
        if array && !matches!(t.spec, TypeSpec::Blob(..) | TypeSpec::Domain(_) | TypeSpec::TypeOf(_) | TypeSpec::ColumnOf(..)) && self.eat("[") {
            loop {
                let a = self.array_bound()?;
                // Um limite só: até ele a partir de 1, ou dele até 1 quando é menor.
                t.dims.push(if self.eat(":") { (a, self.array_bound()?) } else { (a.min(1), a.max(1)) });
                if !self.eat(",") {
                    break;
                }
            }
            self.expect("]")?;
        }
        if self.eat_all("CHARACTER SET") || self.eat("CHARSET") {
            let cs = Some(self.ident()?);
            match &mut t.spec {
                TypeSpec::Text(_, _, c) | TypeSpec::Blob(_, c) => *c = cs,
                _ => return Err(self.unexpected()),
            }
        }
        if self.eat("COLLATE") {
            t.collate = Some(self.ident()?);
        }
        Ok(t)
    }
    fn array_bound(&mut self) -> Res<i32> {
        i32::try_from(self.int()?).map_err(|_| dsql(-604).gds("dsql_arr_range_error"))
    }
    fn paren_num(&mut self) -> Res<Option<u32>> {
        if self.eat("(") {
            let n = self.int()?;
            self.expect(")")?;
            return Ok(Some(n.max(0) as u32));
        }
        Ok(None)
    }
    fn type_spec(&mut self) -> Res<TypeSpec> {
        let Tok::Id(w, q) = self.tok().clone() else { return Err(self.unexpected()) };
        if q {
            self.pos += 1;
            return Ok(TypeSpec::Domain(w));
        }
        self.pos += 1;
        Ok(match w.as_str() {
            "SMALLINT" => TypeSpec::SmallInt,
            "INTEGER" | "INT" => TypeSpec::Integer,
            "BIGINT" => TypeSpec::BigInt,
            "INT128" => TypeSpec::Int128,
            "FLOAT" => match self.paren_num()? {
                Some(n) if n > 24 => TypeSpec::Double,
                _ => TypeSpec::Float,
            },
            "REAL" => TypeSpec::Float,
            "LONG" => {
                self.expect("FLOAT")?;
                TypeSpec::Double
            }
            "DOUBLE" => {
                self.expect("PRECISION")?;
                TypeSpec::Double
            }
            "DECFLOAT" => match self.paren_num()? {
                Some(16) => TypeSpec::Dec16,
                None | Some(34) => TypeSpec::Dec34,
                _ => return Err(dsql(-842).gds("precision_err2").n(16).n(34)),
            },
            "BOOLEAN" => TypeSpec::Bool,
            "DATE" => TypeSpec::Date,
            "TIME" | "TIMESTAMP" => {
                let tz = if self.eat_all("WITH TIME ZONE") {
                    true
                } else {
                    self.eat_all("WITHOUT TIME ZONE");
                    false
                };
                if w == "TIME" { TypeSpec::Time(tz) } else { TypeSpec::Timestamp(tz) }
            }
            "NUMERIC" | "DECIMAL" | "DEC" => {
                let (mut p, mut s) = (9, 0);
                if self.eat("(") {
                    p = self.int()?;
                    if self.eat(",") {
                        s = self.int()?;
                    }
                    self.expect(")")?;
                }
                if !(1..=38).contains(&p) {
                    return Err(dsql(-842).gds("precision_err"));
                }
                if s < 0 || s > p {
                    return Err(dsql(-842).gds("scale_nogt"));
                }
                TypeSpec::Numeric(p as u8, s as u8, w != "NUMERIC")
            }
            "CHAR" | "CHARACTER" | "VARCHAR" | "NCHAR" | "NATIONAL" | "BINARY" | "VARBINARY" => {
                let mut var = w == "VARCHAR" || w == "VARBINARY";
                let national = w == "NCHAR" || w == "NATIONAL";
                if w == "NATIONAL" && !self.eat("CHAR") {
                    self.expect("CHARACTER")?;
                }
                if !var && self.eat("VARYING") {
                    var = true;
                }
                let n = self.paren_num()?;
                if n == Some(0) || n.is_some_and(|n| n > 32767) || (var && n.is_none()) {
                    self.pos -= 1;
                    return Err(self.unexpected());
                }
                let mut cs = None;
                if w.ends_with("BINARY") {
                    cs = Some("OCTETS".to_string());
                } else if national {
                    cs = Some("ISO8859_1".to_string());
                }
                TypeSpec::Text(n, var, cs)
            }
            "BLOB" => {
                let mut sub = 0;
                if self.eat("(") {
                    self.int()?;
                    if self.eat(",") {
                        sub = self.int()? as i16;
                    }
                    self.expect(")")?;
                }
                if self.eat("SUB_TYPE") {
                    sub = match self.tok().clone() {
                        Tok::Id(s, _) => {
                            self.pos += 1;
                            match s.as_str() {
                                "TEXT" => 1,
                                "BINARY" => 0,
                                "BLR" => 2,
                                "ACL" => 3,
                                "RANGES" => 4,
                                "SUMMARY" => 5,
                                "FORMAT" => 6,
                                _ => 0,
                            }
                        }
                        _ => self.int()? as i16,
                    };
                }
                if self.eat("SEGMENT") {
                    self.eat("SIZE");
                    self.int()?;
                }
                TypeSpec::Blob(sub, None)
            }
            "TYPE" if self.is("OF") => {
                self.pos += 1;
                if self.eat("COLUMN") {
                    let t = self.ident()?;
                    self.expect(".")?;
                    TypeSpec::ColumnOf(t, self.ident()?)
                } else {
                    TypeSpec::TypeOf(self.ident()?)
                }
            }
            _ if !is_reserved(&w) => TypeSpec::Domain(w),
            _ => {
                self.pos -= 1;
                return Err(self.unexpected());
            }
        })
    }

    // ---- consultas ----
    pub fn query(&mut self) -> Res<Query> {
        self.enter()?;
        let r = self.query_inner();
        self.leave();
        r
    }
    fn query_inner(&mut self) -> Res<Query> {
        let mut q = Query::default();
        if self.eat("WITH") {
            q.recursive = self.eat("RECURSIVE");
            loop {
                let name = self.ident()?;
                let cols = if self.is("(") { self.ident_list()? } else { vec![] };
                self.expect("AS")?;
                self.expect("(")?;
                let query = self.query()?;
                self.expect(")")?;
                q.with.push(Cte { name, cols, query });
                if !self.eat(",") {
                    break;
                }
            }
        }
        q.body = self.body()?;
        self.query_tail(&mut q)?;
        Ok(q)
    }
    fn body(&mut self) -> Res<Body> {
        let mut l = self.body_term()?;
        while self.eat("UNION") {
            let all = self.eat("ALL");
            if !all {
                self.eat("DISTINCT");
            }
            l = Body::Union(Box::new(l), Box::new(self.body_term()?), all);
        }
        Ok(l)
    }
    fn body_term(&mut self) -> Res<Body> {
        if self.eat("(") {
            let q = self.query()?;
            self.expect(")")?;
            return Ok(Body::Paren(Box::new(q)));
        }
        self.expect("SELECT")?;
        Ok(Body::Select(Box::new(self.select_core()?)))
    }
    fn first_arg(&mut self) -> Res<Ex> {
        if self.eat("(") {
            let e = self.expr()?;
            self.expect(")")?;
            return Ok(e);
        }
        self.primary()
    }
    fn select_core(&mut self) -> Res<Select> {
        let mut s = Select::default();
        let lim = |p: &Self| matches!(p.tok_at(1), Tok::Num(_) | Tok::Sym("(" | "?" | ":"));
        if self.is("FIRST") && lim(self) {
            self.pos += 1;
            s.first = Some(self.first_arg()?);
        }
        if self.is("SKIP") && lim(self) {
            self.pos += 1;
            s.skip = Some(self.first_arg()?);
        }
        if self.eat("DISTINCT") {
            s.distinct = true;
        } else {
            self.eat("ALL");
        }
        s.items = self.items()?;
        if self.eat("FROM") {
            s.from.push(self.from_item()?);
            while self.eat(",") {
                s.from.push(self.from_item()?);
            }
        }
        if self.eat("WHERE") {
            s.filter = Some(self.expr()?);
        }
        if self.eat("GROUP") {
            self.expect("BY")?;
            s.group = self.exprs()?;
        }
        if self.eat("HAVING") {
            s.having = Some(self.expr()?);
        }
        if self.is("WINDOW") && self.is_at(2, "AS") {
            self.pos += 1;
            loop {
                let n = self.ident()?;
                self.expect("AS")?;
                self.expect("(")?;
                let w = self.window()?;
                self.expect(")")?;
                s.windows.push((n, w));
                if !self.eat(",") {
                    break;
                }
            }
        }
        if self.eat("PLAN") {
            self.plan()?;
        }
        Ok(s)
    }
    /// O plano informado é aceito e ignorado: o otimizador escolhe o acesso.
    fn plan(&mut self) -> Res<()> {
        while matches!(self.tok(), Tok::Id(..)) && !self.is("(") {
            self.pos += 1;
        }
        self.expect("(")?;
        let mut d = 1;
        while d > 0 {
            match self.tok() {
                Tok::Sym("(") => d += 1,
                Tok::Sym(")") => d -= 1,
                Tok::Eof => return Err(self.unexpected()),
                _ => {}
            }
            self.pos += 1;
        }
        Ok(())
    }
    pub fn items(&mut self) -> Res<Vec<Item>> {
        let mut v = vec![];
        loop {
            if self.eat("*") {
                v.push(Item::Star);
            } else if matches!(self.tok(), Tok::Id(..)) && self.is_at(1, ".") && self.is_at(2, "*") {
                let Tok::Id(t, _) = self.tok().clone() else { unreachable!() };
                self.pos += 3;
                v.push(Item::TableStar(t));
            } else {
                let e = self.expr()?;
                let alias = if self.eat("AS") {
                    Some(self.ident()?)
                } else if matches!(self.tok(), Tok::Id(s, q) if *q || !is_reserved(s)) {
                    Some(self.ident()?)
                } else {
                    None
                };
                v.push(Item::Ex(e, alias));
            }
            if !self.eat(",") {
                return Ok(v);
            }
        }
    }
    fn alias(&mut self) -> Res<Option<String>> {
        // `FOR SELECT ... FROM t AS CURSOR c`
        if self.psql && self.is("AS") && self.is_at(1, "CURSOR") && self.is_at(3, "DO") {
            return Ok(None);
        }
        if self.eat("AS") {
            return Ok(Some(self.ident()?));
        }
        match self.tok() {
            Tok::Id(s, q)
                if *q
                    || (!is_reserved(s)
                        && s != "RETURNING"
                        && !(s == "SKIP" && self.is_at(1, "LOCKED"))
                        && !(s == "OPTIMIZE" && self.is_at(1, "FOR"))) =>
            {
                Ok(Some(self.ident()?))
            }
            _ => Ok(None),
        }
    }
    pub fn from_item(&mut self) -> Res<From> {
        self.enter()?;
        let r = self.from_joins();
        self.leave();
        r
    }
    fn from_joins(&mut self) -> Res<From> {
        let mut l = self.from_primary()?;
        loop {
            let natural = self.is("NATURAL");
            let n = natural as usize;
            let (kind, len) = if self.is_at(n, "JOIN") {
                (Some(JoinKind::Inner), 1)
            } else if self.is_at(n, "INNER") {
                (Some(JoinKind::Inner), 2)
            } else if self.is_at(n, "CROSS") {
                (None, 2)
            } else if let Some(k) = [("LEFT", JoinKind::Left), ("RIGHT", JoinKind::Right), ("FULL", JoinKind::Full)]
                .iter()
                .find(|k| self.is_at(n, k.0))
            {
                (Some(k.1), if self.is_at(n + 1, "OUTER") { 3 } else { 2 })
            } else {
                return Ok(l);
            };
            if !self.is_at(n + len - 1, "JOIN") {
                return Ok(l);
            }
            self.pos += n + len;
            let r = self.from_primary()?;
            let cross = kind.is_none();
            // Junções aninhadas: a JOIN b JOIN c ON .. ON ..
            let mut r = r;
            if !cross && !natural && !self.is("ON") && !self.is("USING") {
                r = self.from_nested(r)?;
            }
            let cond = if cross {
                JoinCond::None
            } else if natural {
                JoinCond::Natural
            } else if self.eat("ON") {
                JoinCond::On(self.expr()?)
            } else {
                self.expect("USING")?;
                JoinCond::Using(self.ident_list()?)
            };
            l = From::Join { left: Box::new(l), right: Box::new(r), kind: kind.unwrap_or(JoinKind::Inner), cond };
        }
    }
    fn from_nested(&mut self, l: From) -> Res<From> {
        let kind = if self.eat("LEFT") {
            JoinKind::Left
        } else if self.eat("RIGHT") {
            JoinKind::Right
        } else if self.eat("FULL") {
            JoinKind::Full
        } else {
            self.eat("INNER");
            JoinKind::Inner
        };
        self.eat("OUTER");
        self.expect("JOIN")?;
        let mut r = self.from_primary()?;
        if !self.is("ON") && !self.is("USING") {
            r = self.from_nested(r)?;
        }
        let cond = if self.eat("ON") {
            JoinCond::On(self.expr()?)
        } else {
            self.expect("USING")?;
            JoinCond::Using(self.ident_list()?)
        };
        Ok(From::Join { left: Box::new(l), right: Box::new(r), kind, cond })
    }
    fn from_primary(&mut self) -> Res<From> {
        let lateral = self.eat("LATERAL");
        if self.is("(") {
            if self.at_query() {
                let save = (self.pos, self.nparams);
                self.pos += 1;
                if let Ok(q) = self.query() {
                    if self.eat(")") {
                        let alias = self.alias()?;
                        let cols = if alias.is_some() && self.is("(") { self.ident_list()? } else { vec![] };
                        return Ok(From::Derived { query: Box::new(q), alias, cols, lateral });
                    }
                }
                (self.pos, self.nparams) = save;
                if !self.is_at(1, "(") {
                    self.pos += 1;
                    self.query()?;
                    return Err(self.unexpected());
                }
            }
            self.pos += 1;
            let f = self.from_item()?;
            self.expect(")")?;
            return Ok(f);
        }
        let mut name = self.ident()?;
        let mut pkg = None;
        if self.eat(".") {
            pkg = Some(name);
            name = self.ident()?;
        }
        let args = if self.eat("(") { Some(self.call_args()?) } else { None };
        let alias = self.alias()?;
        Ok(From::Table { pkg, name, args, alias })
    }
    pub fn order_items(&mut self) -> Res<Vec<OrderItem>> {
        let mut v = vec![];
        loop {
            let ex = self.expr()?;
            let desc = if self.eat("DESC") || self.eat("DESCENDING") {
                true
            } else {
                let _ = self.eat("ASC") || self.eat("ASCENDING");
                false
            };
            let nulls_first = if self.eat("NULLS") {
                if self.eat("FIRST") {
                    Some(true)
                } else {
                    self.expect("LAST")?;
                    Some(false)
                }
            } else {
                None
            };
            v.push(OrderItem { ex, desc, nulls_first });
            if !self.eat(",") {
                return Ok(v);
            }
        }
    }
    fn rows(&mut self) -> Res<(Option<Ex>, Option<(Ex, Ex)>)> {
        // ROWS m [TO n]
        let a = self.expr()?;
        if self.eat("TO") {
            return Ok((None, Some((a, self.expr()?))));
        }
        Ok((Some(a), None))
    }
    fn query_tail(&mut self, q: &mut Query) -> Res<()> {
        if self.eat("ORDER") {
            self.expect("BY")?;
            q.order = self.order_items()?;
        }
        if self.eat("ROWS") {
            (q.first, q.rows_to) = self.rows()?;
        } else {
            if self.eat("OFFSET") {
                q.skip = Some(self.first_arg()?);
                if !self.eat("ROW") {
                    self.expect("ROWS")?;
                }
            }
            if self.eat("FETCH") {
                if !self.eat("FIRST") {
                    self.expect("NEXT")?;
                }
                q.first = Some(if self.is("ROW") || self.is("ROWS") { Ex::Num("1".into()) } else { self.first_arg()? });
                if !self.eat("ROW") {
                    self.expect("ROWS")?;
                }
                self.expect("ONLY")?;
            }
        }
        loop {
            if self.is("FOR") && self.is_at(1, "UPDATE") {
                self.pos += 2;
                q.for_update = true;
                if self.eat("OF") {
                    loop {
                        self.ident()?;
                        if !self.eat(",") {
                            break;
                        }
                    }
                }
            } else if self.eat_all("WITH LOCK") {
                q.lock = true;
                q.skip_locked = self.eat_all("SKIP LOCKED");
            } else if self.eat_all("OPTIMIZE FOR") {
                if !self.eat("FIRST") {
                    self.expect("ALL")?;
                }
                self.expect("ROWS")?;
            } else {
                return Ok(());
            }
        }
    }

    // ---- DML ----
    fn returning(&mut self) -> Res<(Vec<Item>, Vec<Ex>)> {
        if !self.eat("RETURNING") {
            return Ok((vec![], vec![]));
        }
        let items = self.items()?;
        let into = self.into()?;
        Ok((items, into))
    }
    pub fn into(&mut self) -> Res<Vec<Ex>> {
        let mut v = vec![];
        if self.psql && self.eat("INTO") {
            v = self.targets()?;
        }
        Ok(v)
    }
    pub fn targets(&mut self) -> Res<Vec<Ex>> {
        let mut v = vec![];
        loop {
            v.push(self.target()?);
            if !self.eat(",") {
                return Ok(v);
            }
        }
    }
    /// Variável, `:variável` ou `NEW.coluna`.
    pub fn target(&mut self) -> Res<Ex> {
        self.eat(":");
        let n = match self.tok() {
            Tok::Id(s, q) if *q || !is_reserved(s) || s == "NEW" || s == "OLD" => s.clone(),
            _ => return Err(self.unexpected()),
        };
        self.pos += 1;
        if self.eat(".") {
            return Ok(Ex::Name(vec![n, self.ident()?]));
        }
        Ok(Ex::Var(n))
    }
    fn value_or_default(&mut self) -> Res<Option<Ex>> {
        if self.is("DEFAULT") && (self.is_at(1, ",") || self.is_at(1, ")") || self.is_at(1, "WHERE") || self.is_at(1, "RETURNING") || self.is_at(1, ";") || *self.tok_at(1) == Tok::Eof || self.is_at(1, "WHEN")) {
            self.pos += 1;
            return Ok(None);
        }
        Ok(Some(self.expr()?))
    }
    fn values(&mut self) -> Res<Vec<Option<Ex>>> {
        self.expect("(")?;
        let mut v = vec![self.value_or_default()?];
        while self.eat(",") {
            v.push(self.value_or_default()?);
        }
        self.expect(")")?;
        Ok(v)
    }
    fn insert(&mut self) -> Res<Insert> {
        self.expect("INTO")?;
        let table = self.ident()?;
        let mut i = Insert { table, cols: None, overriding_system: None, source: InsertSrc::Default, returning: vec![], into: vec![] };
        if self.eat("DEFAULT") {
            self.expect("VALUES")?;
        } else {
            if self.is("(") && !self.at_query() {
                i.cols = Some(self.ident_list()?);
            }
            if self.eat("OVERRIDING") {
                i.overriding_system = Some(self.eat("SYSTEM"));
                if i.overriding_system == Some(false) {
                    self.expect("USER")?;
                }
                self.expect("VALUE")?;
            }
            i.source = if self.eat("VALUES") { InsertSrc::Values(self.values()?) } else { InsertSrc::Query(self.query()?) };
        }
        (i.returning, i.into) = self.returning()?;
        Ok(i)
    }
    fn sets(&mut self) -> Res<Vec<(String, Option<Ex>)>> {
        let mut v = vec![];
        loop {
            let mut c = self.ident()?;
            if self.eat(".") {
                c = self.ident()?;
            }
            self.expect("=")?;
            v.push((c, self.value_or_default()?));
            if !self.eat(",") {
                return Ok(v);
            }
        }
    }
    fn update(&mut self, is_delete: bool) -> Res<Update> {
        let table = self.ident()?;
        let alias = if self.is("SET") { None } else { self.alias()? };
        let mut u = Update {
            table, alias, sets: vec![], filter: None, current_of: None, order: vec![], skip: None, first: None,
            rows_to: None, skip_locked: false, returning: vec![], into: vec![],
        };
        if !is_delete {
            self.expect("SET")?;
            u.sets = self.sets()?;
        }
        if self.eat("WHERE") {
            if self.eat_all("CURRENT OF") {
                u.current_of = Some(self.ident()?);
            } else {
                u.filter = Some(self.expr()?);
            }
        }
        if self.eat("PLAN") {
            self.plan()?;
        }
        if self.eat("ORDER") {
            self.expect("BY")?;
            u.order = self.order_items()?;
        }
        if self.eat("ROWS") {
            (u.first, u.rows_to) = self.rows()?;
        }
        u.skip_locked = self.eat_all("SKIP LOCKED");
        (u.returning, u.into) = self.returning()?;
        Ok(u)
    }
    fn update_or_insert(&mut self) -> Res<UpdateOrInsert> {
        let table = self.ident()?;
        let cols = if self.is("(") { Some(self.ident_list()?) } else { None };
        self.expect("VALUES")?;
        let values = self.values()?;
        let matching = if self.eat("MATCHING") { self.ident_list()? } else { vec![] };
        if self.eat("PLAN") {
            self.plan()?;
        }
        if self.eat("ORDER") {
            self.expect("BY")?;
            self.order_items()?;
        }
        if self.eat("ROWS") {
            self.rows()?;
        }
        let (returning, into) = self.returning()?;
        Ok(UpdateOrInsert { table, cols, values, matching, returning, into })
    }
    fn merge(&mut self) -> Res<Merge> {
        self.expect("INTO")?;
        let table = self.ident()?;
        let alias = if self.is("USING") { None } else { self.alias()? };
        self.expect("USING")?;
        let using = self.from_primary()?;
        self.expect("ON")?;
        let on = self.expr()?;
        let mut whens = vec![];
        while self.eat("WHEN") {
            let not = self.eat("NOT");
            self.expect("MATCHED")?;
            let mut kind = if not { MergeKind::NotMatched } else { MergeKind::Matched };
            if not && self.eat("BY") {
                if self.eat("SOURCE") {
                    kind = MergeKind::NotMatchedBySource;
                } else {
                    self.expect("TARGET")?;
                }
            }
            let cond = if self.eat("AND") { Some(self.expr()?) } else { None };
            self.expect("THEN")?;
            let action = if kind == MergeKind::NotMatched {
                self.expect("INSERT")?;
                let cols = if self.is("(") { Some(self.ident_list()?) } else { None };
                if self.eat("OVERRIDING") {
                    self.pos += 1;
                    self.expect("VALUE")?;
                }
                self.expect("VALUES")?;
                MergeAction::Insert(cols, self.values()?)
            } else if self.eat("DELETE") {
                MergeAction::Delete
            } else {
                self.expect("UPDATE SET")?;
                MergeAction::Update(self.sets()?)
            };
            whens.push(MergeWhen { kind, cond, action });
        }
        if whens.is_empty() {
            return Err(self.unexpected());
        }
        if self.eat("PLAN") {
            self.plan()?;
        }
        if self.eat("ORDER") {
            self.expect("BY")?;
            self.order_items()?;
        }
        let (returning, into) = self.returning()?;
        Ok(Merge { table, alias, using, on, whens, returning, into })
    }
    pub fn at_dml(&self) -> bool {
        ["INSERT", "UPDATE", "DELETE", "MERGE"].iter().any(|k| self.is(k))
    }
    pub fn dml(&mut self) -> Res<Stmt> {
        if self.eat("INSERT") {
            return Ok(Stmt::Insert(self.insert()?));
        }
        if self.eat_all("UPDATE OR INSERT") {
            self.expect("INTO")?;
            return Ok(Stmt::UpdateOrInsert(self.update_or_insert()?));
        }
        if self.eat("UPDATE") {
            return Ok(Stmt::Update(self.update(false)?));
        }
        if self.eat("DELETE") {
            self.expect("FROM")?;
            return Ok(Stmt::Delete(self.update(true)?));
        }
        self.expect("MERGE")?;
        Ok(Stmt::Merge(self.merge()?))
    }

    // ---- instrução de topo ----
    pub fn statement(&mut self) -> Res<Stmt> {
        if self.at_query() {
            return Ok(Stmt::Query(self.query()?));
        }
        if self.at_dml() {
            return self.dml();
        }
        let Tok::Id(w, false) = self.tok().clone() else { return Err(self.unexpected()) };
        self.pos += 1;
        Ok(match w.as_str() {
            "EXECUTE" => {
                if self.eat("BLOCK") {
                    let mut d = RoutineDef::default();
                    if self.is("(") {
                        d.ins = self.params(true)?;
                    }
                    if self.eat("RETURNS") {
                        d.outs = self.params(false)?;
                    }
                    self.expect("AS")?;
                    d.body = Some(self.routine_body()?);
                    return Ok(Stmt::ExecBlock(Box::new(d)));
                }
                self.expect("PROCEDURE")?;
                self.exec_procedure()?
            }
            "COMMIT" => {
                self.eat("WORK");
                let r = self.eat("RETAIN") || self.eat("RETAINING");
                self.eat("SNAPSHOT");
                Stmt::Commit(r)
            }
            "ROLLBACK" => {
                self.eat("WORK");
                if self.eat("TO") {
                    self.eat("SAVEPOINT");
                    return Ok(Stmt::RollbackTo(self.ident()?));
                }
                let r = self.eat("RETAIN") || self.eat("RETAINING");
                self.eat("SNAPSHOT");
                Stmt::Rollback(r)
            }
            "SAVEPOINT" => Stmt::Savepoint(self.ident()?),
            "RELEASE" => {
                self.expect("SAVEPOINT")?;
                let n = self.ident()?;
                Stmt::ReleaseSavepoint(n, self.eat("ONLY"))
            }
            "SET" => self.set_stmt()?,
            "ALTER" if self.eat_all("SESSION RESET") => Stmt::SetSession(Session::Reset),
            _ => {
                self.pos -= 1;
                Stmt::Ddl(self.ddl()?)
            }
        })
    }

    pub fn exec_procedure(&mut self) -> Res<Stmt> {
        let mut name = self.ident()?;
        let mut pkg = None;
        if self.eat(".") {
            pkg = Some(name);
            name = self.ident()?;
        }
        let mut args = vec![];
        if self.eat("(") {
            args = self.call_args()?;
        } else if !self.at_eof() && !self.is(";") && !self.is("RETURNING_VALUES") {
            args = self.exprs()?;
        }
        let mut into = vec![];
        if self.eat("RETURNING_VALUES") {
            let p = self.eat("(");
            into = self.targets()?;
            if p {
                self.expect(")")?;
            }
        }
        Ok(Stmt::ExecProc { pkg, name, args, into })
    }

    fn time_amount(&mut self) -> Res<i64> {
        let n = self.int()?;
        Ok(if self.eat("HOUR") {
            n * 3_600_000
        } else if self.eat("MINUTE") {
            n * 60_000
        } else if self.eat("MILLISECOND") {
            n
        } else {
            self.eat("SECOND");
            n * 1000
        })
    }

    fn set_stmt(&mut self) -> Res<Stmt> {
        if self.eat("TRANSACTION") {
            return Ok(Stmt::SetTransaction(self.tx_opts()?));
        }
        if self.eat("GENERATOR") {
            let n = self.ident()?;
            self.expect("TO")?;
            return Ok(Stmt::SetGenerator(n, self.expr()?));
        }
        if self.eat("STATISTICS") {
            self.expect("INDEX")?;
            return Ok(Stmt::Ddl(Ddl::SetStatistics(self.ident()?)));
        }
        let s = if self.eat("ROLE") {
            Session::Role(if self.eat("NONE") { None } else { Some(self.ident()?) })
        } else if self.eat("TRUSTED") {
            self.expect("ROLE")?;
            Session::TrustedRole
        } else if self.eat_all("TIME ZONE") {
            Session::TimeZone(if self.eat("LOCAL") { None } else { Some(self.string()?) })
        } else if self.eat_all("BIND OF") {
            let s = self.start();
            if self.eat_all("TIME ZONE") {
                self.expect("TO")?;
                let t = self.start();
                while !self.at_eof() && !self.is(";") {
                    self.pos += 1;
                }
                return Ok(Stmt::SetSession(Session::Bind("TIME ZONE".into(), self.src[t..self.prev_end()].to_uppercase())));
            }
            self.type_ref()?;
            let from = self.src[s..self.prev_end()].to_uppercase();
            self.expect("TO")?;
            let t = self.start();
            while !self.at_eof() && !self.is(";") {
                self.pos += 1;
            }
            Session::Bind(from, self.src[t..self.prev_end()].to_uppercase())
        } else if self.eat_all("STATEMENT TIMEOUT") {
            Session::StatementTimeout(self.time_amount()?)
        } else if self.eat_all("SESSION IDLE TIMEOUT") {
            Session::IdleTimeout(self.time_amount()?)
        } else if self.eat_all("DECFLOAT ROUND") {
            Session::DecfloatRound(match self.tok().clone() {
                Tok::Id(s, _) => {
                    self.pos += 1;
                    s
                }
                _ => return Err(self.unexpected()),
            })
        } else if self.eat_all("DECFLOAT TRAPS") {
            self.expect("TO")?;
            while !self.at_eof() && !self.is(";") {
                self.pos += 1;
            }
            Session::DecfloatTraps
        } else if self.eat("OPTIMIZE") {
            while !self.at_eof() && !self.is(";") {
                self.pos += 1;
            }
            Session::Optimize
        } else if self.eat_all("DEBUG OPTION") {
            while !self.at_eof() && !self.is(";") {
                self.pos += 1;
            }
            Session::Debug
        } else {
            return Err(self.unexpected());
        };
        Ok(Stmt::SetSession(s))
    }

    fn tx_opts(&mut self) -> Res<TxOpts> {
        let mut o = TxOpts::default();
        loop {
            if self.eat("NAME") {
                self.ident()?;
            } else if self.eat_all("READ ONLY") {
                o.read_only = true;
            } else if self.eat_all("READ WRITE") {
                o.read_only = false;
            } else if self.eat("WAIT") {
                o.wait = Some(true);
            } else if self.eat_all("NO WAIT") {
                o.wait = Some(false);
            } else if self.eat_all("LOCK TIMEOUT") {
                o.lock_timeout = Some(self.int()?.max(0) as u32);
            } else if self.eat_all("NO AUTO UNDO") {
                o.no_auto_undo = true;
            } else if self.eat_all("AUTO COMMIT") {
                o.auto_commit = true;
            } else if self.eat_all("IGNORE LIMBO") || self.eat_all("RESTART REQUESTS") || self.eat_all("ISOLATION LEVEL") {
            } else if self.eat("SNAPSHOT") {
                o.isolation = if self.eat("TABLE") {
                    self.eat("STABILITY");
                    Isolation::TableStability
                } else {
                    if self.eat("AT") {
                        self.expect("NUMBER")?;
                        self.int()?;
                    }
                    Isolation::Snapshot
                };
            } else if self.eat("READ") {
                if !self.eat("COMMITTED") {
                    self.expect("UNCOMMITTED")?;
                }
                let consistency = self.eat_all("READ CONSISTENCY");
                let mut rec_version = false;
                if self.eat("RECORD_VERSION") {
                    rec_version = true;
                } else if self.is("NO") && self.is_at(1, "RECORD_VERSION") {
                    self.pos += 2;
                }
                o.isolation = Isolation::ReadCommitted { rec_version, consistency };
            } else if self.eat("RESERVING") {
                loop {
                    self.ident()?;
                    while self.eat(",") {
                        self.ident()?;
                    }
                    if self.eat("FOR") {
                        let _ = self.eat("SHARED") || self.eat("PROTECTED");
                        if !self.eat("READ") {
                            self.expect("WRITE")?;
                        }
                    }
                    if !self.eat(",") {
                        break;
                    }
                }
            } else {
                return Ok(o);
            }
        }
    }
}
