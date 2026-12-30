//! Parser de PSQL e DDL.

use crate::ast::*;
use crate::error::*;
use crate::lexer::*;
use crate::parser::Parser;

/// Reanalisa uma rotina guardada nos metadados (texto a partir do nome).
pub fn parse_routine(text: &str, func: bool) -> Res<RoutineDef> {
    let mut p = Parser::new(text)?;
    p.routine(func, false)
}

/// Reanalisa o corpo de um gatilho (texto a partir de `AS`).
pub fn parse_trigger_body(text: &str) -> Res<Block> {
    let mut p = Parser::new(text)?;
    p.eat("AS");
    p.routine_body()
}

/// Reanalisa o corpo de um pacote (texto entre BEGIN e END).
pub fn parse_package_items(text: &str, body: bool) -> Res<Vec<RoutineDef>> {
    let mut p = Parser::new(text)?;
    p.package_items(body)
}

impl Parser<'_> {
    // ---- PSQL ----
    pub fn params(&mut self, bind: bool) -> Res<Vec<ParamDef>> {
        self.expect("(")?;
        let mut v = vec![];
        if self.eat(")") {
            return Ok(v);
        }
        loop {
            let name = self.ident()?;
            let mut ty = self.type_ref()?;
            let mut default = None;
            let mut b = None;
            loop {
                if self.eat_all("NOT NULL") {
                    ty.not_null = true;
                } else if self.eat("COLLATE") {
                    ty.collate = Some(self.ident()?);
                } else if self.is("=") || self.is("DEFAULT") {
                    self.pos += 1;
                    if bind && self.is("?") {
                        b = Some(self.expr()?);
                    } else {
                        default = Some(self.with_src(|p| p.expr())?);
                    }
                } else {
                    break;
                }
            }
            v.push(ParamDef { name, ty, default, bind: b });
            if !self.eat(",") {
                break;
            }
        }
        self.expect(")")?;
        Ok(v)
    }

    /// Cabeçalho e corpo; `decl` = declaração antecipada permitida (termina em `;`).
    pub fn routine(&mut self, func: bool, decl: bool) -> Res<RoutineDef> {
        let mut d = RoutineDef { name: self.ident()?, ..Default::default() };
        if self.is("(") {
            d.ins = self.params(false)?;
        }
        if func {
            self.expect("RETURNS")?;
            let mut t = self.type_ref()?;
            if self.eat("COLLATE") {
                t.collate = Some(self.ident()?);
            }
            if self.eat_all("NOT NULL") {
                t.not_null = true;
            }
            d.ret = Some(t);
            d.deterministic = self.eat("DETERMINISTIC");
        } else if self.eat("RETURNS") {
            d.outs = self.params(false)?;
        }
        if self.eat_all("SQL SECURITY") {
            d.definer = Some(self.eat("DEFINER"));
            if d.definer == Some(false) {
                self.expect("INVOKER")?;
            }
        }
        if self.eat("EXTERNAL") {
            return unsupported("EXTERNAL routines (UDR)");
        }
        if decl && (self.is(";") || self.at_eof()) {
            return Ok(d);
        }
        self.expect("AS")?;
        d.body_pos = self.start();
        d.body = Some(self.routine_body()?);
        Ok(d)
    }

    pub fn routine_body(&mut self) -> Res<Block> {
        let save = std::mem::replace(&mut self.psql, true);
        let r = self.routine_body_inner();
        self.psql = save;
        r
    }
    fn routine_body_inner(&mut self) -> Res<Block> {
        let mut decls = vec![];
        while self.eat("DECLARE") {
            if self.eat("PROCEDURE") {
                decls.push(Decl::Proc(self.routine(false, true)?));
                self.eat(";");
                continue;
            }
            if self.eat("FUNCTION") {
                decls.push(Decl::Func(self.routine(true, true)?));
                self.eat(";");
                continue;
            }
            if self.is("VARIABLE") && !self.is_at(2, ";") {
                self.pos += 1;
            }
            let name = self.ident()?;
            let scroll = self.is("SCROLL") || (self.is("NO") && self.is_at(1, "SCROLL"));
            if self.is("CURSOR") || scroll {
                let sc = !self.eat("NO") && scroll;
                if scroll {
                    self.pos += 1;
                }
                self.expect("CURSOR")?;
                self.expect("FOR")?;
                let p = self.eat("(");
                let query = self.query()?;
                if p {
                    self.expect(")")?;
                }
                decls.push(Decl::Cursor { name, scroll: sc, query });
            } else {
                let mut ty = self.type_ref()?;
                let mut default = None;
                loop {
                    if self.eat_all("NOT NULL") {
                        ty.not_null = true;
                    } else if self.eat("COLLATE") {
                        ty.collate = Some(self.ident()?);
                    } else if self.eat("=") || self.eat("DEFAULT") {
                        default = Some(self.with_src(|p| p.expr())?);
                    } else {
                        break;
                    }
                }
                decls.push(Decl::Var(ParamDef { name, ty, default, bind: None }));
            }
            self.expect(";")?;
        }
        let mut b = self.block()?;
        b.decls = decls;
        Ok(b)
    }
    fn block(&mut self) -> Res<Block> {
        self.expect("BEGIN")?;
        let mut b = Block::default();
        while !self.is("END") && !self.is("WHEN") {
            b.stmts.push(self.pstmt()?);
        }
        while self.eat("WHEN") {
            let mut c = vec![];
            loop {
                c.push(if self.eat("ANY") {
                    When::Any
                } else if self.eat("EXCEPTION") {
                    When::Exception(self.ident()?)
                } else if self.eat("GDSCODE") {
                    When::Gds(match self.tok().clone() {
                        Tok::Id(s, _) => {
                            self.pos += 1;
                            s.to_lowercase()
                        }
                        _ => return Err(self.unexpected()),
                    })
                } else if self.eat("SQLSTATE") {
                    When::SqlState(self.string()?)
                } else {
                    self.expect("SQLCODE")?;
                    When::SqlCode(self.int()? as i32)
                });
                if !self.eat(",") {
                    break;
                }
            }
            self.expect("DO")?;
            let s = self.pstmt()?;
            b.whens.push((c, s.node));
        }
        self.expect("END")?;
        Ok(b)
    }
    fn pstmt(&mut self) -> Res<PStmt> {
        self.enter()?;
        let (line, col) = line_col(self.src, self.start());
        let node = self.pnode();
        self.leave();
        Ok(PStmt { line: line as u32, col: col as u32, node: node? })
    }
    fn label(&mut self) -> Res<Option<String>> {
        if self.is(";") { Ok(None) } else { Ok(Some(self.ident()?)) }
    }
    fn exec_stmt(&mut self) -> Res<ExecStmt> {
        let mut x = ExecStmt::default();
        let mut parsed = false;
        if self.is("(") && !self.at_query() {
            let save = self.pos;
            self.pos += 1;
            let e = self.expr()?;
            if self.eat(")") && self.is("(") {
                x.sql = Some(Box::new(e));
                parsed = true;
                self.pos += 1;
                loop {
                    let excess = matches!(self.tok_at(1), Tok::Id(..)) && self.eat("EXCESS");
                    if matches!(self.tok(), Tok::Id(..)) && self.is_at(1, ":=") {
                        let n = self.ident()?;
                        self.pos += 1;
                        if excess {
                            x.excess.push(n.clone());
                        }
                        x.named.push((n, self.expr()?));
                    } else {
                        x.params.push(self.expr()?);
                    }
                    if !self.eat(",") {
                        break;
                    }
                }
                self.expect(")")?;
            } else {
                self.pos = save;
            }
        }
        if !parsed {
            x.sql = Some(Box::new(self.expr()?));
        }
        let (mut trans, mut privs) = (false, false);
        let once = |used: bool, what: &str| if used { Err(gds("sqlerr").n(-637).gds("dsql_duplicate_spec").s(what)) } else { Ok(()) };
        loop {
            if self.is("ON") {
                self.expect("ON EXTERNAL")?;
                once(x.external.is_some(), "EXTERNAL DATA SOURCE")?;
                self.eat("DATA");
                self.eat("SOURCE");
                x.external = Some(Box::new(self.expr()?));
            } else if self.eat_all("WITH AUTONOMOUS TRANSACTION") {
                once(std::mem::replace(&mut trans, true), "TRANSACTION")?;
                x.autonomous = true;
            } else if self.eat_all("WITH COMMON TRANSACTION") {
                once(std::mem::replace(&mut trans, true), "TRANSACTION")?;
            } else if self.eat_all("WITH CALLER PRIVILEGES") {
                once(std::mem::replace(&mut privs, true), "CALLER PRIVILEGES")?;
            } else if self.is("AS") && self.is_at(1, "USER") {
                self.pos += 2;
                once(x.user.is_some(), "USER")?;
                x.user = Some(Box::new(self.expr()?));
            } else if self.eat("PASSWORD") {
                once(x.password.is_some(), "PASSWORD")?;
                x.password = Some(Box::new(self.expr()?));
            } else if self.eat("ROLE") {
                once(x.role.is_some(), "ROLE")?;
                x.role = Some(Box::new(self.expr()?));
            } else {
                break;
            }
        }
        x.into = self.into()?;
        Ok(x)
    }

    fn pnode(&mut self) -> Res<PNode> {
        if self.eat(";") {
            return Ok(PNode::Empty);
        }
        if self.is("BEGIN") {
            return Ok(PNode::Block(Box::new(self.block()?)));
        }
        if matches!(self.tok(), Tok::Id(..)) && self.is_at(1, ":") && (self.is_at(2, "WHILE") || self.is_at(2, "FOR")) {
            let l = self.ident()?;
            self.pos += 1;
            return self.looping(Some(l));
        }
        if self.is("WHILE") || self.is("FOR") {
            return self.looping(None);
        }
        if self.eat("IF") {
            self.expect("(")?;
            let c = self.expr()?;
            self.expect(")")?;
            self.expect("THEN")?;
            let t = Box::new(self.pstmt()?);
            let e = if self.eat("ELSE") { Some(Box::new(self.pstmt()?)) } else { None };
            return Ok(PNode::If(c, t, e));
        }
        if self.is("IN") {
            self.expect("IN AUTONOMOUS TRANSACTION DO")?;
            return Ok(PNode::Autonomous(Box::new(self.pstmt()?)));
        }
        let n = self.simple()?;
        self.expect(";")?;
        Ok(n)
    }
    fn looping(&mut self, label: Option<String>) -> Res<PNode> {
        if self.eat("WHILE") {
            self.expect("(")?;
            let c = self.expr()?;
            self.expect(")")?;
            self.expect("DO")?;
            return Ok(PNode::While(label, c, Box::new(self.pstmt()?)));
        }
        self.expect("FOR")?;
        if self.eat_all("EXECUTE STATEMENT") {
            let exec = self.exec_stmt()?;
            self.expect("DO")?;
            return Ok(PNode::ForExec { label, exec, body: Box::new(self.pstmt()?) });
        }
        let query = self.query()?;
        let into = self.into()?;
        let cursor = if self.eat("AS") {
            self.expect("CURSOR")?;
            Some(self.ident()?)
        } else {
            None
        };
        self.expect("DO")?;
        Ok(PNode::ForSelect { label, query, into, cursor, body: Box::new(self.pstmt()?) })
    }
    fn simple(&mut self) -> Res<PNode> {
        if self.at_query() {
            let q = self.query()?;
            let into = self.into()?;
            if into.is_empty() {
                return Err(self.unexpected());
            }
            return Ok(PNode::SelectInto(q, into));
        }
        if self.at_dml() {
            return Ok(PNode::Sql(Box::new(self.dml()?)));
        }
        if self.is(":") || self.is_at(1, "=") || self.is_at(1, ":=") || self.is_at(1, ".") && self.is_at(3, "=") {
            let t = self.target()?;
            if !self.eat(":=") {
                self.expect("=")?;
            }
            return Ok(PNode::Assign(t, self.expr()?));
        }
        let Tok::Id(w, _) = self.tok().clone() else { return Err(self.unexpected()) };
        self.pos += 1;
        Ok(match w.as_str() {
            "SUSPEND" => PNode::Suspend,
            "EXIT" => PNode::Exit,
            "LEAVE" => PNode::Leave(self.label()?),
            "BREAK" => PNode::Leave(None),
            "CONTINUE" => PNode::Continue(self.label()?),
            "RETURN" => PNode::Return(self.expr()?),
            "EXECUTE" => {
                if self.eat("STATEMENT") {
                    return Ok(PNode::ExecStmt(self.exec_stmt()?));
                }
                self.expect("PROCEDURE")?;
                PNode::Sql(Box::new(self.exec_procedure()?))
            }
            "OPEN" => PNode::Open(self.ident()?),
            "CLOSE" => PNode::Close(self.ident()?),
            "FETCH" => {
                let dir = if self.eat("PRIOR") {
                    FetchDir::Prior
                } else if self.eat("FIRST") {
                    FetchDir::First
                } else if self.eat("LAST") {
                    FetchDir::Last
                } else if self.eat("ABSOLUTE") {
                    FetchDir::Absolute(self.expr()?)
                } else if self.eat("RELATIVE") {
                    FetchDir::Relative(self.expr()?)
                } else {
                    self.eat("NEXT");
                    FetchDir::Next
                };
                self.eat("FROM");
                let n = self.ident()?;
                PNode::Fetch(n, dir, self.into()?)
            }
            "EXCEPTION" => {
                if self.is(";") {
                    PNode::Raise
                } else {
                    let n = self.ident()?;
                    if self.eat("USING") {
                        self.expect("(")?;
                        let v = self.exprs()?;
                        self.expect(")")?;
                        PNode::Exception(n, None, v)
                    } else if self.is(";") {
                        PNode::Exception(n, None, vec![])
                    } else {
                        PNode::Exception(n, Some(self.expr()?), vec![])
                    }
                }
            }
            "POST_EVENT" => {
                let e = self.expr()?;
                PNode::PostEvent(e, if self.eat(",") { Some(self.expr()?) } else { None })
            }
            // Chamada de função/procedimento usada como instrução: PACOTE.FUNC(...)
            _ if self.is("(") || self.is(".") => {
                self.pos -= 1;
                PNode::Assign(Ex::Null, self.expr()?)
            }
            _ => {
                self.pos -= 1;
                return Err(self.unexpected());
            }
        })
    }

    // ---- DDL ----
    pub fn ddl(&mut self) -> Res<Ddl> {
        if self.eat("CREATE") {
            let mode = if self.eat_all("OR ALTER") { Mode::CreateOrAlter } else { Mode::Create };
            return self.create(mode);
        }
        if self.eat("RECREATE") {
            return self.create(Mode::Recreate);
        }
        if self.eat("ALTER") {
            return self.alter();
        }
        if self.eat("DROP") {
            return self.drop();
        }
        if self.eat("GRANT") {
            return Ok(Ddl::Grant(self.grant(true)?));
        }
        if self.eat("REVOKE") {
            if self.eat_all("ALL ON ALL FROM") {
                return Ok(Ddl::RevokeAll(self.grantees()?));
            }
            return Ok(Ddl::Revoke(self.grant(false)?));
        }
        if self.eat("COMMENT") {
            return self.comment();
        }
        if self.eat("DECLARE") {
            return unsupported("DECLARE EXTERNAL FUNCTION / FILTER (UDF)");
        }
        Err(self.unexpected())
    }

    fn create(&mut self, mode: Mode) -> Res<Ddl> {
        let mut gtt = GttKind::None;
        if self.is("GLOBAL") {
            if self.is_at(1, "MAPPING") && mode != Mode::Recreate {
                self.pos += 2;
                return self.mapping(mode, true);
            }
            self.pos += 1;
            self.expect(if mode == Mode::CreateOrAlter { "MAPPING" } else { "TEMPORARY" })?;
            gtt = GttKind::DeleteRows;
        }
        if mode != Mode::CreateOrAlter && self.eat("TABLE") {
            return self.create_table(mode, gtt);
        }
        if mode == Mode::Create && (self.eat("DATABASE") || self.eat("SCHEMA")) {
            // O cliente cria o arquivo e reenvia o comando para aplicar as opções restantes.
            self.string()?;
            let mut ops = vec![];
            while !self.at_eof() && !self.is(";") {
                if self.eat("PAGE_SIZE") || self.eat("PAGES") || self.eat("LENGTH") {
                    self.eat("=");
                    self.int()?;
                    let _ = self.eat("PAGES") || self.eat("PAGE");
                } else if self.eat("USER") || self.eat("PASSWORD") || self.eat("ROLE") || self.eat_all("SET NAMES") || self.eat_all("DIFFERENCE FILE") {
                    if self.string().is_err() {
                        self.ident()?;
                    }
                } else {
                    self.expect("DEFAULT")?;
                    self.expect("CHARACTER SET")?;
                    let cs = self.ident()?;
                    ops.push(DbOp::DefaultCharset(cs.clone()));
                    if self.eat("COLLATION") {
                        return Ok(Ddl::CharSetDefault(cs, self.ident()?));
                    }
                }
            }
            return Ok(Ddl::AlterDatabase(ops));
        }
        if self.eat("VIEW") {
            return self.view(mode);
        }
        let unique = self.eat("UNIQUE");
        let desc = self.eat("DESC") || self.eat("DESCENDING");
        if !desc {
            let _ = self.eat("ASC") || self.eat("ASCENDING");
        }
        if self.eat("INDEX") {
            let name = self.ident()?;
            self.expect("ON")?;
            let table = self.ident()?;
            let mut desc = desc;
            if self.eat("DESC") || self.eat("DESCENDING") {
                desc = true;
            } else {
                let _ = self.eat("ASC") || self.eat("ASCENDING");
            }
            let (mut cols, mut expr) = (vec![], None);
            if self.eat("COMPUTED") {
                self.eat("BY");
                self.expect("(")?;
                expr = Some(self.with_src(|p| p.expr())?);
                self.expect(")")?;
            } else {
                cols = self.ident_list()?;
            }
            let cond = if self.eat("WHERE") { Some(self.with_src(|p| p.expr())?) } else { None };
            return Ok(Ddl::Index { name, table, unique, desc, cols, expr, cond });
        }
        let Tok::Id(w, false) = self.tok().clone() else { return Err(self.unexpected()) };
        self.pos += 1;
        Ok(match w.as_str() {
            "DOMAIN" => {
                let name = self.ident()?;
                self.eat("AS");
                let mut ty = self.type_dims(true)?;
                let (mut default, mut check) = (None, None);
                loop {
                    if self.eat("DEFAULT") {
                        default = Some(self.with_src(|p| p.expr_nopred())?);
                    } else if self.eat_all("NOT NULL") {
                        ty.not_null = true;
                    } else if self.is("CHECK") {
                        self.pos += 1;
                        check = Some(self.paren_src()?);
                    } else if self.eat("COLLATE") {
                        ty.collate = Some(self.ident()?);
                    } else {
                        break;
                    }
                }
                Ddl::CreateDomain { name, ty, default, check }
            }
            "SEQUENCE" | "GENERATOR" => self.sequence(mode)?,
            "EXCEPTION" => {
                let name = self.ident()?;
                Ddl::Exception { mode, name, msg: self.string()? }
            }
            "PROCEDURE" => Ddl::Procedure { mode, def: self.with_src(|p| p.routine(false, false))? },
            "FUNCTION" => Ddl::Function { mode, def: self.with_src(|p| p.routine(true, false))? },
            "TRIGGER" => self.trigger(mode)?,
            "PACKAGE" => self.package(mode)?,
            "ROLE" => {
                let n = self.ident()?;
                if self.eat_all("SET SYSTEM PRIVILEGES TO") {
                    while !self.at_eof() && !self.is(";") {
                        self.pos += 1;
                    }
                }
                Ddl::Role(n)
            }
            "USER" => Ddl::User(mode, self.user()?),
            "COLLATION" => self.collation()?,
            "MAPPING" => self.mapping(mode, false)?,
            "SHADOW" => return unsupported("CREATE SHADOW"),
            _ => {
                self.pos -= 1;
                return Err(self.unexpected());
            }
        })
    }
    fn skip_rest(&mut self) {
        while !self.at_eof() && !self.is(";") {
            self.pos += 1;
        }
    }
    /// DEFAULT aceita só literal, variável de contexto ou NULL; não consome `NOT NULL`.
    fn expr_nopred(&mut self) -> Res<Ex> {
        let save = self.pos;
        let e = self.expr();
        match e {
            Ok(e) => Ok(e),
            Err(e) => {
                self.pos = save;
                Err(e)
            }
        }
    }
    fn paren_src(&mut self) -> Res<Src<Ex>> {
        self.expect("(")?;
        let save = std::mem::replace(&mut self.psql, true);
        let e = self.with_src(|p| p.expr());
        self.psql = save;
        let e = e?;
        self.expect(")")?;
        Ok(e)
    }

    fn sequence(&mut self, mode: Mode) -> Res<Ddl> {
        let name = self.ident()?;
        let (mut start, mut increment, mut restart) = (None, None, None);
        loop {
            if self.eat("START") {
                self.eat("WITH");
                start = Some(self.int()?);
            } else if self.eat("INCREMENT") {
                self.eat("BY");
                increment = Some(self.int()?);
            } else if self.eat("RESTART") {
                restart = Some(if self.eat("WITH") { Some(self.int()?) } else { None });
            } else {
                break;
            }
        }
        Ok(Ddl::Sequence { mode, name, start, increment, restart })
    }

    fn ref_action(&mut self) -> Res<RefAction> {
        Ok(if self.eat("CASCADE") {
            RefAction::Cascade
        } else if self.eat_all("SET NULL") {
            RefAction::SetNull
        } else if self.eat_all("SET DEFAULT") {
            RefAction::SetDefault
        } else {
            self.expect("NO ACTION")?;
            RefAction::NoAction
        })
    }
    /// Restrição; `col` = nome da coluna quando é restrição de coluna.
    fn constraint(&mut self, col: Option<&str>) -> Res<Option<ConDef>> {
        let name = if self.eat("CONSTRAINT") { Some(self.ident()?) } else { None };
        let own = |p: &mut Self| -> Res<Vec<String>> {
            match col {
                Some(c) => Ok(vec![c.to_string()]),
                None => p.ident_list(),
            }
        };
        let kind = if self.eat("PRIMARY") {
            self.expect("KEY")?;
            ConKind::Primary(own(self)?)
        } else if self.eat("UNIQUE") {
            ConKind::Unique(own(self)?)
        } else if self.eat("CHECK") {
            ConKind::Check(self.paren_src()?)
        } else if self.eat_all("NOT NULL") {
            ConKind::NotNull
        } else if self.is("REFERENCES") || self.is("FOREIGN") {
            let cols = if self.eat("FOREIGN") {
                self.expect("KEY")?;
                self.ident_list()?
            } else {
                own(self)?
            };
            self.expect("REFERENCES")?;
            let table = self.ident()?;
            let refs = if self.is("(") { self.ident_list()? } else { vec![] };
            let (mut on_update, mut on_delete) = (RefAction::NoAction, RefAction::NoAction);
            while self.eat("ON") {
                if self.eat("UPDATE") {
                    on_update = self.ref_action()?;
                } else {
                    self.expect("DELETE")?;
                    on_delete = self.ref_action()?;
                }
            }
            ConKind::Foreign { cols, table, refs, on_update, on_delete }
        } else if name.is_some() {
            return Err(self.unexpected());
        } else {
            return Ok(None);
        };
        let mut index = None;
        if self.eat("USING") {
            let desc = self.eat("DESC") || self.eat("DESCENDING");
            if !desc {
                let _ = self.eat("ASC") || self.eat("ASCENDING");
            }
            self.expect("INDEX")?;
            index = Some((self.ident()?, desc));
        }
        Ok(Some(ConDef { auto: false, name, kind, index }))
    }
    fn identity_opts(&mut self) -> Res<(i64, i64)> {
        let (mut s, mut i) = (1, 1);
        if self.eat("(") {
            while !self.eat(")") {
                if self.eat("START") {
                    self.eat("WITH");
                    s = self.int()?;
                } else {
                    self.expect("INCREMENT")?;
                    self.eat("BY");
                    i = self.int()?;
                }
                self.eat(",");
            }
        }
        Ok((s, i))
    }
    fn col_def(&mut self) -> Res<ColDef> {
        let name = self.ident()?;
        let mut c = ColDef { name, ty: None, default: None, computed: None, identity: None, constraints: vec![] };
        if !self.is("COMPUTED") && !self.is("GENERATED") {
            c.ty = Some(self.type_dims(true)?);
        }
        if self.eat("COMPUTED") {
            self.eat("BY");
            c.computed = Some(self.paren_src()?);
        } else if self.is("GENERATED") {
            self.pos += 1;
            let always = self.eat("ALWAYS");
            if !always {
                self.expect("BY DEFAULT")?;
            }
            self.expect("AS")?;
            if self.eat("IDENTITY") {
                let (s, i) = self.identity_opts()?;
                c.identity = Some((always, s, i));
            } else {
                c.computed = Some(self.paren_src()?);
            }
        }
        loop {
            if self.eat("DEFAULT") {
                c.default = Some(self.with_src(|p| p.expr_nopred())?);
            } else if self.eat("COLLATE") {
                let col = self.ident()?;
                if let Some(t) = &mut c.ty {
                    t.collate = Some(col);
                }
            } else {
                let n = c.name.clone();
                match self.constraint(Some(&n))? {
                    Some(x) => c.constraints.push(x),
                    None => return Ok(c),
                }
            }
        }
    }
    fn sql_security(&mut self) -> Res<Option<bool>> {
        if self.eat_all("SQL SECURITY") {
            let d = self.eat("DEFINER");
            if !d {
                self.expect("INVOKER")?;
            }
            return Ok(Some(d));
        }
        Ok(None)
    }
    fn create_table(&mut self, mode: Mode, mut gtt: GttKind) -> Res<Ddl> {
        let name = self.ident()?;
        let mut external = None;
        if matches!(gtt, GttKind::None) && self.eat("EXTERNAL") {
            self.eat("FILE");
            // Um nome vazio cria uma tabela comum, como no Firebird.
            external = Some(self.string()?).filter(|f| !f.trim().is_empty());
        }
        self.expect("(")?;
        let (mut cols, mut cons) = (vec![], vec![]);
        loop {
            match self.constraint(None)? {
                Some(c) => cons.push(c),
                None => cols.push(self.col_def()?),
            }
            if !self.eat(",") {
                break;
            }
        }
        self.expect(")")?;
        let mut definer = None;
        loop {
            if self.eat_all("ON COMMIT") {
                let del = self.eat("DELETE");
                if !del {
                    self.expect("PRESERVE")?;
                }
                self.expect("ROWS")?;
                gtt = if del { GttKind::DeleteRows } else { GttKind::PreserveRows };
            } else if self.is("SQL") {
                definer = self.sql_security()?;
            } else if self.eat_all("ENABLE PUBLICATION") || self.eat_all("DISABLE PUBLICATION") || self.eat(",") {
            } else {
                break;
            }
        }
        Ok(Ddl::CreateTable { name, recreate: mode == Mode::Recreate, gtt, external, cols, cons, definer })
    }
    fn view(&mut self, mode: Mode) -> Res<Ddl> {
        let name = self.ident()?;
        let cols = if self.is("(") { self.ident_list()? } else { vec![] };
        self.expect("AS")?;
        let query = self.with_src(|p| p.query())?;
        let check = self.eat_all("WITH CHECK OPTION");
        Ok(Ddl::View { mode, name, cols, query, check })
    }

    fn trig_events(&mut self) -> Res<Option<TrigEvents>> {
        if self.eat("ON") {
            return Ok(Some(if self.eat("CONNECT") {
                TrigEvents::Connect
            } else if self.eat("DISCONNECT") {
                TrigEvents::Disconnect
            } else {
                self.expect("TRANSACTION")?;
                if self.eat("START") {
                    TrigEvents::TxStart
                } else if self.eat("COMMIT") {
                    TrigEvents::TxCommit
                } else {
                    self.expect("ROLLBACK")?;
                    TrigEvents::TxRollback
                }
            }));
        }
        let before = self.eat("BEFORE");
        if !before && !self.eat("AFTER") {
            return Ok(None);
        }
        if self.eat("ANY") {
            self.expect("DDL STATEMENT")?;
            return Ok(Some(TrigEvents::Ddl(before, vec![])));
        }
        let (mut ev, mut ddl) = (vec![], vec![]);
        loop {
            let Tok::Id(a, _) = self.tok().clone() else { return Err(self.unexpected()) };
            match a.as_str() {
                "INSERT" => ev.push('I'),
                "UPDATE" => ev.push('U'),
                "DELETE" => ev.push('D'),
                "CREATE" | "ALTER" | "DROP" => {
                    self.pos += 1;
                    let Tok::Id(mut b, _) = self.tok().clone() else { return Err(self.unexpected()) };
                    if b == "PACKAGE" && self.is_at(1, "BODY") {
                        self.pos += 1;
                        b = "PACKAGE BODY".into();
                    }
                    ddl.push(format!("{a} {b}"));
                }
                _ => return Err(self.unexpected()),
            }
            self.pos += 1;
            if !self.eat("OR") {
                break;
            }
        }
        Ok(Some(if ddl.is_empty() { TrigEvents::Dml(before, ev) } else { TrigEvents::Ddl(before, ddl) }))
    }
    fn trigger(&mut self, mode: Mode) -> Res<Ddl> {
        let name = self.ident()?;
        let (mut table, mut events, mut active, mut pos, mut definer) = (None, None, None, None, None);
        if self.eat("FOR") {
            table = Some(self.ident()?);
        }
        loop {
            if self.eat("ACTIVE") {
                active = Some(true);
            } else if self.eat("INACTIVE") {
                active = Some(false);
            } else if self.eat("POSITION") {
                pos = Some(self.int()? as i32);
            } else if events.is_none() && self.is("ON") || self.is("BEFORE") || self.is("AFTER") {
                events = self.trig_events()?;
            } else if self.is("ON") {
                self.pos += 1;
                table = Some(self.ident()?);
            } else if self.is("SQL") {
                definer = self.sql_security()?;
            } else if self.eat_all("DROP SQL SECURITY") {
            } else {
                break;
            }
        }
        let body = if self.is("AS") {
            Some(self.with_src(|p| {
                p.pos += 1;
                p.routine_body()
            })?)
        } else if mode == Mode::Alter {
            None
        } else {
            return Err(self.unexpected());
        };
        Ok(Ddl::Trigger { mode, name, table, events, active, pos, definer, body })
    }
    pub fn package_items(&mut self, body: bool) -> Res<Vec<RoutineDef>> {
        self.expect("BEGIN")?;
        let mut v: Vec<RoutineDef> = vec![];
        while !self.eat("END") {
            let func = self.eat("FUNCTION");
            if !func {
                self.expect("PROCEDURE")?;
            }
            let start = self.start();
            let mut d = self.routine(func, true)?;
            d.start = start;
            d.text = self.src[start..self.prev_end()].to_string();
            d.body_pos = d.body_pos.saturating_sub(start);
            if !body && d.body.is_some() {
                return Err(self.unexpected());
            }
            self.eat(";");
            v.push(d);
        }
        Ok(v)
    }
    fn package(&mut self, mode: Mode) -> Res<Ddl> {
        let is_body = self.eat("BODY");
        let name = self.ident()?;
        let definer = self.sql_security()?;
        self.expect("AS")?;
        let s = self.with_src(|p| p.package_items(is_body))?;
        Ok(if is_body {
            Ddl::PackageBody { mode, name, items: s.node, src: s.text }
        } else {
            Ddl::Package { mode, name, definer, items: s.node, src: s.text }
        })
    }
    fn user(&mut self) -> Res<UserDef> {
        let mut u = UserDef { name: self.ident()?, password: None, first: None, middle: None, last: None, active: None, admin: None, tags: vec![] };
        self.eat("SET");
        loop {
            if self.eat("PASSWORD") {
                u.password = Some(self.string()?);
            } else if self.eat("FIRSTNAME") {
                u.first = Some(Some(self.string()?));
            } else if self.eat("MIDDLENAME") {
                u.middle = Some(Some(self.string()?));
            } else if self.eat("LASTNAME") {
                u.last = Some(Some(self.string()?));
            } else if self.eat("ACTIVE") {
                u.active = Some(true);
            } else if self.eat("INACTIVE") {
                u.active = Some(false);
            } else if self.eat_all("USING PLUGIN") {
                self.ident()?;
            } else if self.eat_all("GRANT ADMIN ROLE") {
                u.admin = Some(true);
            } else if self.eat_all("REVOKE ADMIN ROLE") {
                u.admin = Some(false);
            } else if self.eat("TAGS") {
                self.expect("(")?;
                while !self.eat(")") {
                    if self.eat("DROP") {
                        u.tags.push((self.ident()?, None));
                    } else {
                        let k = self.ident()?;
                        self.expect("=")?;
                        u.tags.push((k, Some(self.string()?)));
                    }
                    self.eat(",");
                }
            } else {
                return Ok(u);
            }
        }
    }
    fn collation(&mut self) -> Res<Ddl> {
        let name = self.ident()?;
        self.expect("FOR")?;
        let charset = self.ident()?;
        let (mut from, mut pad, mut ci, mut ai) = (None, None, false, false);
        loop {
            if self.eat("FROM") {
                if self.eat("EXTERNAL") {
                    self.expect("(")?;
                    from = Some(self.string()?);
                    self.expect(")")?;
                } else {
                    from = Some(self.ident()?);
                }
            } else if self.eat_all("NO PAD") {
                pad = Some(false);
            } else if self.eat_all("PAD SPACE") {
                pad = Some(true);
            } else if self.eat_all("CASE SENSITIVE") {
                ci = false;
            } else if self.eat_all("CASE INSENSITIVE") {
                ci = true;
            } else if self.eat_all("ACCENT SENSITIVE") {
                ai = false;
            } else if self.eat_all("ACCENT INSENSITIVE") {
                ai = true;
            } else if matches!(self.tok(), Tok::Str(..)) {
                self.pos += 1;
            } else {
                break;
            }
        }
        Ok(Ddl::Collation { name, charset, from, pad, ci, ai })
    }

    fn alter(&mut self) -> Res<Ddl> {
        let Tok::Id(w, false) = self.tok().clone() else { return Err(self.unexpected()) };
        self.pos += 1;
        Ok(match w.as_str() {
            "TABLE" => {
                let name = self.ident()?;
                let mut ops = vec![self.alter_op()?];
                while self.eat(",") {
                    ops.push(self.alter_op()?);
                }
                Ddl::AlterTable(name, ops)
            }
            "VIEW" => return self.view(Mode::Alter),
            "INDEX" => {
                let n = self.ident()?;
                let act = self.eat("ACTIVE");
                if !act {
                    self.expect("INACTIVE")?;
                }
                Ddl::AlterIndex(n, act)
            }
            "DOMAIN" => {
                let name = self.ident()?;
                let mut ops = vec![];
                loop {
                    if self.eat("SET") {
                        if self.eat("DEFAULT") {
                            ops.push(DomOp::Default(Some(self.with_src(|p| p.expr())?)));
                        } else {
                            self.expect("NOT NULL")?;
                            ops.push(DomOp::NotNull(true));
                        }
                    } else if self.eat("DROP") {
                        if self.eat("DEFAULT") {
                            ops.push(DomOp::Default(None));
                        } else if self.eat("CONSTRAINT") {
                            ops.push(DomOp::Check(None));
                        } else {
                            self.expect("NOT NULL")?;
                            ops.push(DomOp::NotNull(false));
                        }
                    } else if self.eat("ADD") {
                        self.eat("CONSTRAINT");
                        self.expect("CHECK")?;
                        ops.push(DomOp::Check(Some(self.paren_src()?)));
                    } else if self.eat("TO") {
                        ops.push(DomOp::Rename(self.ident()?));
                    } else if self.eat("TYPE") {
                        ops.push(DomOp::Type(self.type_dims(true)?));
                    } else if self.at_eof() || self.is(";") {
                        break;
                    } else {
                        return Err(self.unexpected());
                    }
                }
                Ddl::AlterDomain(name, ops)
            }
            "SEQUENCE" | "GENERATOR" => self.sequence(Mode::Alter)?,
            "EXCEPTION" => {
                let name = self.ident()?;
                Ddl::Exception { mode: Mode::Alter, name, msg: self.string()? }
            }
            "PROCEDURE" => Ddl::Procedure { mode: Mode::Alter, def: self.with_src(|p| p.routine(false, false))? },
            "FUNCTION" => Ddl::Function { mode: Mode::Alter, def: self.with_src(|p| p.routine(true, false))? },
            "TRIGGER" => self.trigger(Mode::Alter)?,
            "PACKAGE" => self.package(Mode::Alter)?,
            "ROLE" => {
                let n = self.ident()?;
                let set = self.is("SET");
                if (set || self.is("DROP")) && self.is_at(1, "AUTO") {
                    self.pos += 1;
                    self.expect("AUTO ADMIN MAPPING")?;
                    if n != "RDB$ADMIN" {
                        return Err(gds("alter_role"));
                    }
                    let name = crate::mapping::AUTO_ADMIN.to_string();
                    if set {
                        Ddl::Mapping { mode: Mode::CreateOrAlter, name, global: false, def: crate::mapping::Mapping::auto_admin() }
                    } else {
                        Ddl::Drop(ObjKind::Mapping, name)
                    }
                } else {
                    self.skip_rest();
                    Ddl::AlterRole(n)
                }
            }
            "USER" => Ddl::User(Mode::Alter, self.user()?),
            "CURRENT" => {
                self.expect("USER")?;
                self.pos -= 1;
                // Reaproveita o parser de usuário com o nome do usuário corrente.
                self.toks[self.pos].tok = Tok::Id("CURRENT_USER".into(), true);
                Ddl::User(Mode::Alter, self.user()?)
            }
            "CHARACTER" => {
                self.expect("SET")?;
                let cs = self.ident()?;
                self.expect("SET DEFAULT COLLATION")?;
                Ddl::CharSetDefault(cs, self.ident()?)
            }
            "DATABASE" | "SCHEMA" => {
                let mut ops = vec![];
                while !self.at_eof() && !self.is(";") {
                    if self.eat_all("SET DEFAULT CHARACTER SET") {
                        ops.push(DbOp::DefaultCharset(self.ident()?));
                    } else if self.eat_all("SET LINGER TO") {
                        ops.push(DbOp::Linger(self.int()? as i32));
                    } else if self.eat_all("DROP LINGER") {
                        ops.push(DbOp::Linger(0));
                    } else if self.eat_all("BEGIN BACKUP") {
                        ops.push(DbOp::BeginBackup);
                    } else if self.eat_all("END BACKUP") {
                        ops.push(DbOp::EndBackup);
                    } else {
                        self.skip_rest();
                        ops.push(DbOp::Other);
                    }
                }
                Ddl::AlterDatabase(ops)
            }
            "MAPPING" => self.mapping(Mode::Alter, false)?,
            "GLOBAL" => {
                self.expect("MAPPING")?;
                self.mapping(Mode::Alter, true)?
            }
            _ => {
                self.pos -= 1;
                return Err(self.unexpected());
            }
        })
    }
    fn alter_op(&mut self) -> Res<AlterOp> {
        if self.eat("ADD") {
            return Ok(match self.constraint(None)? {
                Some(c) => AlterOp::AddCon(c),
                None => {
                    self.eat("COLUMN");
                    AlterOp::Add(self.col_def()?)
                }
            });
        }
        if self.eat("DROP") {
            if self.eat("CONSTRAINT") {
                return Ok(AlterOp::DropCon(self.ident()?));
            }
            if self.eat_all("SQL SECURITY") {
                return Ok(AlterOp::SqlSecurity(None));
            }
            self.eat("COLUMN");
            return Ok(AlterOp::Drop(self.ident()?));
        }
        if self.is("ALTER") && self.is_at(1, "SQL") {
            self.pos += 1;
            return Ok(AlterOp::SqlSecurity(self.sql_security()?));
        }
        if self.eat_all("ENABLE PUBLICATION") || self.eat_all("DISABLE PUBLICATION") {
            return Ok(AlterOp::Publication);
        }
        self.expect("ALTER")?;
        self.eat("COLUMN");
        let c = self.ident()?;
        let op = if self.eat("TO") {
            AlterCol::Rename(self.ident()?)
        } else if self.eat("TYPE") {
            let t = self.type_ref()?;
            if self.eat("COMPUTED") || self.eat_all("GENERATED ALWAYS AS") {
                self.eat("BY");
                AlterCol::Computed(Some(t), self.paren_src()?)
            } else {
                AlterCol::Type(t)
            }
        } else if self.eat("POSITION") {
            AlterCol::Position(self.int()? as i32)
        } else if self.eat("COMPUTED") {
            self.eat("BY");
            AlterCol::Computed(None, self.paren_src()?)
        } else if self.eat("RESTART") {
            AlterCol::Restart(if self.eat("WITH") { Some(self.int()?) } else { None })
        } else if self.eat("DROP") {
            if self.eat("DEFAULT") {
                AlterCol::Default(None)
            } else if self.eat("IDENTITY") {
                AlterCol::DropIdentity
            } else {
                self.expect("NOT NULL")?;
                AlterCol::NotNull(false)
            }
        } else {
            self.expect("SET")?;
            if self.eat("DEFAULT") {
                AlterCol::Default(Some(self.with_src(|p| p.expr())?))
            } else if self.eat("INCREMENT") {
                self.eat("BY");
                AlterCol::Increment(self.int()?)
            } else if self.eat("GENERATED") {
                let a = self.eat("ALWAYS");
                if !a {
                    self.expect("BY DEFAULT")?;
                }
                AlterCol::IdentityKind(a)
            } else {
                self.expect("NOT NULL")?;
                AlterCol::NotNull(true)
            }
        };
        Ok(AlterOp::Alter(c, op))
    }

    fn obj_kind(&mut self) -> Option<ObjKind> {
        let k = match self.tok() {
            Tok::Id(s, false) => match s.as_str() {
                "TABLE" => ObjKind::Table,
                "VIEW" => ObjKind::View,
                "TRIGGER" => ObjKind::Trigger,
                "PROCEDURE" => ObjKind::Procedure,
                "FUNCTION" => ObjKind::Function,
                "PACKAGE" => ObjKind::Package,
                "SEQUENCE" | "GENERATOR" => ObjKind::Generator,
                "EXCEPTION" => ObjKind::Exception,
                "DOMAIN" => ObjKind::Domain,
                "ROLE" => ObjKind::Role,
                "USER" => ObjKind::User,
                "INDEX" => ObjKind::Index,
                "COLLATION" => ObjKind::Collation,
                "FILTER" => ObjKind::Filter,
                "DATABASE" | "SCHEMA" => ObjKind::Database,
                _ => return None,
            },
            _ => return None,
        };
        self.pos += 1;
        Some(k)
    }
    /// Tipo da origem: USER, GROUP e ROLE são palavras reservadas, mas qualquer nome serve.
    fn map_type(&mut self) -> Res<String> {
        for w in ["USER", "GROUP", "ROLE"] {
            if self.eat(w) {
                return Ok(w.into());
            }
        }
        self.ident()
    }
    /// O que vem depois de `[GLOBAL] MAPPING`.
    fn mapping(&mut self, mode: Mode, global: bool) -> Res<Ddl> {
        if mode == Mode::Recreate {
            self.pos -= 1;
            return Err(self.unexpected());
        }
        let name = self.ident()?;
        self.expect("USING")?;
        let (mut using, mut plugin, mut db) = ('P', None, None);
        if self.eat("PLUGIN") {
            plugin = Some(self.ident()?);
        } else if self.eat("ANY") {
            self.expect("PLUGIN")?;
            if self.eat("SERVERWIDE") {
                using = 'S';
            }
        } else if self.eat("MAPPING") {
            using = 'M';
        } else {
            self.expect("*")?;
            using = '*';
        }
        if using != 'S' && self.eat("IN") {
            db = Some(self.ident()?);
        }
        self.expect("FROM")?;
        let (from_type, from) = if self.eat("ANY") {
            (self.map_type()?, "*".to_string())
        } else {
            let t = self.map_type()?;
            (t, if matches!(self.tok(), Tok::Str(..)) { self.string()? } else { self.ident()? })
        };
        self.expect("TO")?;
        let to_role = self.eat("ROLE");
        if !to_role {
            self.expect("USER")?;
        }
        let to = if matches!(self.tok(), Tok::Id(..)) { Some(self.ident()?) } else { None };
        Ok(Ddl::Mapping { mode, name, global, def: crate::mapping::Mapping { using, plugin, db, from_type, from, to_role, to, comment: None } })
    }
    fn drop(&mut self) -> Res<Ddl> {
        if self.eat_all("PACKAGE BODY") {
            return Ok(Ddl::DropPackageBody(self.ident()?));
        }
        if self.eat("MAPPING") {
            return Ok(Ddl::Drop(ObjKind::Mapping, self.ident()?));
        }
        if self.eat("GLOBAL") {
            self.expect("MAPPING")?;
            return Ok(Ddl::Drop(ObjKind::GlobalMapping, self.ident()?));
        }
        if self.is("SHADOW") {
            return unsupported("DROP SHADOW");
        }
        if self.is("EXTERNAL") {
            return unsupported("DROP EXTERNAL FUNCTION");
        }
        let k = self.obj_kind().ok_or_else(|| self.unexpected())?;
        let n = self.ident()?;
        if k == ObjKind::User && self.eat_all("USING PLUGIN") {
            self.ident()?;
        }
        Ok(Ddl::Drop(k, n))
    }

    fn grantees(&mut self) -> Res<Vec<(ObjKind, String)>> {
        let mut v = vec![];
        loop {
            let k = if self.is("USER") || matches!(self.tok_at(1), Tok::Id(..)) && !self.is_at(1, "WITH") && !self.is_at(1, "GRANTED") && !self.is_at(1, "AS") {
                self.obj_kind().unwrap_or(ObjKind::PublicOrUser)
            } else {
                ObjKind::PublicOrUser
            };
            v.push((k, self.ident()?));
            if !self.eat(",") {
                return Ok(v);
            }
        }
    }
    fn grant(&mut self, granting: bool) -> Res<GrantDef> {
        let mut g = GrantDef { privs: vec![], kind: ObjKind::Table, object: String::new(), grantees: vec![], option: false, grantor: None };
        if !granting && (self.is_at(1, "OPTION")) && (self.is("GRANT") || self.is("ADMIN")) {
            self.pos += 2;
            self.expect("FOR")?;
            g.option = true;
        }
        let is_ddl = |p: &Self| ["CREATE", "ALTER", "DROP"].iter().any(|k| p.is(k)) || p.is("ALL") && (p.is_at(1, "TABLE") || p.is_at(1, "VIEW") || p.is_at(1, "PROCEDURE"));
        if is_ddl(self) {
            loop {
                let c = match self.tok() {
                    Tok::Id(s, _) if s == "CREATE" => 'C',
                    Tok::Id(s, _) if s == "ALTER" => 'L',
                    Tok::Id(s, _) if s == "DROP" => 'O',
                    _ => 'A',
                };
                self.pos += 1;
                self.eat("ANY");
                g.privs.push((c, vec![]));
                if !self.eat(",") {
                    break;
                }
            }
            g.kind = self.obj_kind().ok_or_else(|| self.unexpected())?;
        } else {
            let save = self.pos;
            loop {
                let Tok::Id(w, _) = self.tok().clone() else { return Err(self.unexpected()) };
                self.pos += 1;
                let c = match w.as_str() {
                    "SELECT" => 'S',
                    "INSERT" => 'I',
                    "UPDATE" => 'U',
                    "DELETE" => 'D',
                    "REFERENCES" => 'R',
                    "EXECUTE" => 'X',
                    "USAGE" => 'G',
                    "ALL" => {
                        self.eat("PRIVILEGES");
                        'A'
                    }
                    _ => '?',
                };
                if c == '?' {
                    break;
                }
                let cols = if self.is("(") { self.ident_list()? } else { vec![] };
                if c == 'A' {
                    g.privs.extend("SIUDR".chars().map(|c| (c, vec![])));
                } else {
                    g.privs.push((c, cols));
                }
                if !self.eat(",") {
                    break;
                }
            }
            if g.privs.is_empty() {
                // Concessão de papéis.
                self.pos = save;
                loop {
                    let dflt = self.eat("DEFAULT");
                    let mut v = vec![self.ident()?];
                    if dflt {
                        v.push("D".into());
                    }
                    g.privs.push(('M', v));
                    if !self.eat(",") {
                        break;
                    }
                }
                g.kind = ObjKind::Role;
            } else {
                self.expect("ON")?;
                if let Some(k) = self.obj_kind() {
                    g.kind = k;
                }
                g.object = self.ident()?;
            }
        }
        self.expect(if granting { "TO" } else { "FROM" })?;
        g.grantees = self.grantees()?;
        loop {
            if self.eat("WITH") {
                if !self.eat("GRANT") {
                    self.expect("ADMIN")?;
                }
                self.expect("OPTION")?;
                g.option = true;
            } else if self.eat_all("GRANTED BY") || self.is("AS") {
                self.eat("AS");
                self.eat("USER");
                g.grantor = Some(self.ident()?);
            } else {
                return Ok(g);
            }
        }
    }
    fn comment(&mut self) -> Res<Ddl> {
        self.expect("ON")?;
        let (kind, mut name, mut sub);
        sub = None;
        if self.eat("COLUMN") || self.eat("PARAMETER") {
            kind = ObjKind::Table;
            name = self.ident()?;
            self.expect(".")?;
            sub = Some(self.ident()?);
        } else if self.eat_all("CHARACTER SET") {
            kind = ObjKind::CharSet;
            name = self.ident()?;
        } else if self.is("MAPPING") || self.is("GLOBAL") {
            kind = if self.eat("GLOBAL") { ObjKind::GlobalMapping } else { ObjKind::Mapping };
            self.expect("MAPPING")?;
            name = self.ident()?;
        } else {
            if (self.is("PROCEDURE") || self.is("FUNCTION")) && self.is_at(1, "PARAMETER") {
                kind = if self.is("PROCEDURE") { ObjKind::Procedure } else { ObjKind::Function };
                self.pos += 2;
                name = self.ident()?;
                self.expect(".")?;
                let mut last = self.ident()?;
                if self.eat(".") {
                    name = format!("{name}.{}", std::mem::replace(&mut last, self.ident()?));
                }
                sub = Some(last);
            } else {
                self.eat("EXTERNAL");
                kind = self.obj_kind().ok_or_else(|| self.unexpected())?;
                name = if kind == ObjKind::Database { String::new() } else { self.ident()? };
                if self.eat(".") {
                    name = format!("{name}.{}", self.ident()?);
                }
            }
        }
        self.expect("IS")?;
        let text = if self.eat("NULL") { None } else { Some(self.string()?).filter(|s| !s.is_empty()) };
        Ok(Ddl::Comment { kind, name, sub, text })
    }
}
