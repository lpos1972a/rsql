//! Corpo de procedures, funções e gatilhos em BLR.

use super::*;

const DEFAULT_CODE: u8 = 4;

impl Slot {
    fn index(self) -> usize {
        match self {
            Slot::Var(n) | Slot::Msg(_, n) => n,
        }
    }
}

impl<'a> Gen<'a> {
    pub fn routine(mut self, r: &'a Routine) -> Res<Routine5> {
        let def = crate::parser_ddl::parse_routine(&r.text, r.func)?;
        let Some(body) = &def.body else { return Err(no("routine without a body")) };
        self.c.grantee = r.package.as_ref().map(|p| (ObjKind::Package, p.clone()));
        let sig = Sig { ins: r.ins.clone(), outs: r.outs.clone(), ret: r.ret.clone() };
        self.scopes = vec![Scope::default()];
        self.unit(&sig, body, r.func, None)?;
        self.finish((r.line, r.col))
    }
    pub fn trigger(mut self, t: &'a Trigger, rel: Option<&Relation>) -> Res<Routine5> {
        let body = crate::parser_ddl::parse_trigger_body(&t.text)?;
        self.c.grantee = Some((ObjKind::Trigger, t.name.clone()));
        self.scopes = vec![Scope::default()];
        if let Some(rel) = rel {
            for (c, n) in [(0, "OLD"), (1, "NEW")] {
                let mut i = Self::table_item(rel, c, n)?;
                i.qualified = true;
                self.push_item(i);
            }
            self.ctx = 2;
        }
        self.p.o = vec![VERSION5, BEGIN];
        self.body_of(&body)?;
        self.p.o.push(EOC);
        self.finish((t.line, t.col))
    }
    /// Junta ao código as posições das instruções e os nomes das variáveis.
    fn finish(self, base: (u32, u32)) -> Res<Routine5> {
        let p = self.p;
        let mut d = vec![1, 2];
        let mut vars: Vec<_> = p.vars.iter().collect();
        vars.sort_by_key(|v| v.1 .0.index());
        for (n, (s, _)) in &vars {
            if let Slot::Msg(m, i) = s {
                d.extend([4, *m]);
                d.extend(w(i / 2)?);
                put_name(&mut d, n)?;
            }
        }
        for (i, n) in &p.names {
            d.push(3);
            d.extend(w(*i)?);
            put_name(&mut d, n)?;
        }
        for (l, c, at) in &p.lines {
            let c = if *l == 1 { c + base.1.max(1) - 1 } else { *c };
            d.push(2);
            d.extend((l + base.0.max(1) - 1).to_le_bytes());
            d.extend(c.to_le_bytes());
            d.extend(u32::try_from(*at).map_err(|_| no("object too large for compiled code"))?.to_le_bytes());
        }
        d.push(END);
        Ok(Routine5 { blr: p.o, debug: d })
    }

    fn emit(&mut self, b: impl AsRef<[u8]>) {
        self.p.o.extend(b.as_ref());
    }

    /// Código completo de uma procedure ou função, em `self.p.o`.
    fn unit(&mut self, sig: &Sig, body: &Block, func: bool, outer: Option<HashMap<String, (Slot, Desc)>>) -> Res<()> {
        let outs: Vec<Param> = if func { sig.ret.iter().map(|r| Param { name: String::new(), ..r.clone() }).collect() } else { sig.outs.clone() };
        self.p = Psql { outer: outer.unwrap_or_default(), func, outs: outs.len(), o: vec![VERSION5, BEGIN], ..Default::default() };
        if !sig.ins.is_empty() {
            self.emit([MESSAGE, 0]);
            self.emit(w(2 * sig.ins.len())?);
            for (i, p) in sig.ins.iter().enumerate() {
                let t = self.param_ty(p)?;
                self.emit(t);
                self.emit([T_SHORT, 0]);
                self.p.vars.insert(p.name.clone(), (Slot::Msg(0, 2 * i), p.desc.null_if(true)));
            }
        }
        self.emit([MESSAGE, 1]);
        self.emit(w(2 * outs.len() + 1)?);
        for p in &outs {
            let t = self.param_ty(p)?;
            self.emit(t);
            self.emit([T_SHORT, 0]);
        }
        self.emit([T_SHORT, 0]);
        if !sig.ins.is_empty() {
            self.emit([RECEIVE, 0]);
        }
        self.emit([BEGIN]);
        // Só a leitura do parâmetro já verifica o domínio.
        for (i, p) in sig.ins.iter().enumerate() {
            if p.not_null || (p.domain.is_some() && p.like == Like::None) {
                let v = Slot::Msg(0, 2 * i).bytes()?;
                self.emit(assign(&v, &[NULL]));
            }
        }
        for p in &outs {
            self.declare(p)?;
        }
        self.body_of(body)?;
        self.send(0)?;
        self.emit([END, EOC]);
        Ok(())
    }
    /// Declarações e o bloco principal, com o mapa da rotina externa no meio.
    fn body_of(&mut self, body: &Block) -> Res<()> {
        for d in &body.decls {
            if let Decl::Proc(r) | Decl::Func(r) = d {
                if r.body.is_none() {
                    return Err(no("forward declaration"));
                }
                let sig = sig_of(&self.c, r)?;
                self.c.locals.insert(r.name.clone(), (matches!(d, Decl::Func(_)), sig));
            }
        }
        for d in &body.decls {
            match d {
                Decl::Var(p) => {
                    let p = param_of(&self.c, p)?;
                    self.declare(&p)?;
                }
                Decl::Cursor { name, scroll, query } => self.cursor(name, *scroll, query)?,
                Decl::Proc(r) => self.subroutine(r, false)?,
                Decl::Func(r) => self.subroutine(r, true)?,
            }
        }
        let at = self.p.o.len();
        let routine = self.p.o.get(2) == Some(&MESSAGE);
        if routine {
            self.emit([STALL]);
        }
        self.emit([LABEL, 0]);
        self.block(body, true)?;
        self.emit([END]);
        if !self.p.map.is_empty() {
            let map = [vec![OUTER_MAP], std::mem::take(&mut self.p.map), vec![END]].concat();
            self.p.lines.iter_mut().for_each(|l| l.2 += map.len());
            self.p.o.splice(at..at, map);
        }
        Ok(())
    }

    fn declare(&mut self, p: &Param) -> Res<()> {
        let n = self.p.nvars;
        self.p.nvars += 1;
        let at = w(n)?;
        let t = self.param_ty(p)?;
        self.emit([DECLARE]);
        self.emit(at);
        self.emit(t);
        // O valor inicial não enxerga a própria variável.
        if let Some(d) = &p.default {
            let e = crate::parser::parse_expr(d)?;
            let v = self.val(&e)?;
            self.emit(assign(&v, &Slot::Var(n).bytes()?));
        } else if p.not_null || (p.domain.is_some() && p.like == Like::None) {
            self.emit([INIT_VARIABLE]);
            self.emit(at);
        } else {
            self.emit(assign(&[NULL], &Slot::Var(n).bytes()?));
        }
        self.p.vars.insert(p.name.clone(), (Slot::Var(n), p.desc.null_if(true)));
        if !p.name.is_empty() {
            self.p.names.push((n, p.name.clone()));
        }
        Ok(())
    }
    fn named(&mut self, name: &str, q: &Query) -> Res<Sel> {
        self.prefix.push(name.into());
        let r = self.query(q);
        self.prefix.pop();
        r
    }
    /// O cursor nomeado expõe suas colunas ao resto da rotina.
    fn expose(&mut self, num: Option<usize>, name: &str, scroll: bool, s: &Sel) -> Res<()> {
        let mut cols = s.cols.clone();
        for c in &mut cols {
            let head = [&[DERIVED_EXPR, b1(s.ctxs.len())?], &s.ctxs[..]].concat();
            c.val.splice(0..0, head);
            c.hidden = false;
        }
        let item = SItem { alias: name.into(), ctx: None, cols, qualified: true };
        if let Some(f) = self.scopes.first_mut() {
            f.items.retain(|i| i.alias != name);
            f.items.push(item);
        }
        let mut plain = SItem { alias: name.into(), ctx: None, cols: s.cols.clone(), qualified: true };
        for c in &mut plain.cols {
            c.val = derived(std::mem::take(&mut c.val), &s.ctxs)?;
        }
        self.p.cursors.insert(name.into(), Cursor { num, scroll, item: plain, target: s.target.clone() });
        Ok(())
    }
    fn cursor(&mut self, name: &str, scroll: bool, q: &Query) -> Res<()> {
        let s = self.named(name, q)?;
        let n = self.p.ncursors;
        self.p.ncursors += 1;
        self.emit([DCL_CURSOR]);
        self.emit(w(n)?);
        if scroll {
            self.emit([SCROLLABLE]);
        }
        self.emit(&s.rse);
        self.emit(w(s.cols.len())?);
        self.expose(Some(n), name, scroll, &s)?;
        let v: Vec<Bytes> = self.scopes[0].items.iter().filter(|i| i.alias == name).flat_map(|i| i.cols.iter().map(|c| c.val.clone())).collect();
        self.emit(v.concat());
        Ok(())
    }
    fn subroutine(&mut self, r: &RoutineDef, func: bool) -> Res<()> {
        let sig = self.c.locals[&r.name].1.clone();
        let body = r.body.as_ref().ok_or_else(|| no("forward declaration"))?;
        let mut head = vec![if func { SUBFUNC_DECL } else { SUBPROC_DECL }];
        put_name(&mut head, &r.name)?;
        head.extend([0, if func { r.deterministic } else { suspends(&body.stmts) || body.whens.iter().any(|w| node_suspends(&w.1)) } as u8]);
        head.extend(w(sig.ins.len())?);
        for p in &sig.ins {
            put_name(&mut head, &p.name)?;
            match &p.default {
                Some(d) => {
                    let e = crate::parser::parse_expr(d)?;
                    head.push(1);
                    head.extend(self.val(&e)?);
                }
                None => head.push(0),
            }
        }
        if func {
            head.extend([1, 0, 0, 0]);
        } else {
            head.extend(w(sig.outs.len())?);
            for p in &sig.outs {
                put_name(&mut head, &p.name)?;
                head.push(0);
            }
        }
        // O estado da rotina externa volta depois.
        let mut seen = self.p.outer.clone();
        // O que vem de dois níveis acima precisaria passar pelo meio.
        seen.clear();
        seen.extend(self.p.vars.iter().filter(|(n, _)| !n.is_empty()).map(|(n, v)| (n.clone(), *v)));
        let locals = self.c.locals.clone();
        let scopes = std::mem::replace(&mut self.scopes, vec![Scope::default()]);
        let ctx = std::mem::take(&mut self.ctx);
        let me = std::mem::take(&mut self.p);
        let r = self.unit(&sig, body, func, Some(seen));
        let inner = std::mem::replace(&mut self.p, me);
        self.ctx = ctx;
        self.scopes = scopes;
        self.c.locals = locals;
        r?;
        head.extend(u32::try_from(inner.o.len()).map_err(|_| no("object too large for compiled code"))?.to_le_bytes());
        self.emit(head);
        self.emit(inner.o);
        Ok(())
    }

    /// Entrega as saídas; `more` é 1 em SUSPEND e 0 no fim.
    fn send(&mut self, more: u8) -> Res<()> {
        self.emit([SEND, 1, BEGIN]);
        for i in 0..self.p.outs {
            let v = assign(&Slot::Var(i).bytes()?, &Slot::Msg(1, 2 * i).bytes()?);
            self.emit(v);
        }
        if !self.p.func {
            let at = w(2 * self.p.outs)?;
            self.emit([ASSIGNMENT, LITERAL, T_SHORT, 0, more, 0, PARAMETER, 1]);
            self.emit(at);
        }
        self.emit([END]);
        Ok(())
    }

    fn block(&mut self, b: &Block, outer: bool) -> Res<()> {
        if !outer && !b.decls.is_empty() {
            return Err(no("nested declarations"));
        }
        if b.whens.is_empty() && b.stmts.is_empty() {
            self.emit([BEGIN, END]);
            return Ok(());
        }
        if !b.whens.is_empty() {
            self.p.guards += 1;
        }
        self.emit(if self.p.guards > 0 { [BLOCK, BEGIN] } else { [BEGIN, BEGIN] });
        for s in &b.stmts {
            self.stmt(s)?;
        }
        self.emit([END]);
        for (whens, s) in &b.whens {
            self.emit([ERROR_HANDLER]);
            self.emit(w(whens.len())?);
            for x in whens {
                let mut o = vec![];
                match x {
                    When::Any => o.push(DEFAULT_CODE),
                    When::Exception(n) => {
                        if !self.cat.exceptions.contains_key(n) {
                            return Err(no(format!("exception {n}")));
                        }
                        o.push(2);
                        put_name(&mut o, n)?;
                    }
                    When::Gds(n) => {
                        o.push(0);
                        put_name(&mut o, &n.to_uppercase())?;
                    }
                    When::SqlCode(n) => {
                        o.push(1);
                        o.extend(i16::try_from(*n).map_err(|_| no("SQLCODE"))?.to_le_bytes());
                    }
                    When::SqlState(s) => {
                        o.push(8);
                        put_name(&mut o, s)?;
                    }
                }
                self.emit(o);
            }
            self.node(s)?;
        }
        if !b.whens.is_empty() {
            self.p.guards -= 1;
        }
        self.emit([END]);
        Ok(())
    }

    fn dest(&mut self, e: &Ex) -> Res<Bytes> {
        match e {
            Ex::Var(n) => Ok(self.var(n)?.0),
            Ex::Name(n) => match n.as_slice() {
                [v] => Ok(self.var(v)?.0),
                [t, c] if t == "NEW" && self.scopes.first().is_some_and(|s| s.items.iter().any(|i| i.alias == "NEW" && i.ctx == Some(1))) => field(1, c),
                _ => Err(no("assignment target")),
            },
            _ => Err(no("assignment target")),
        }
    }
    /// Atribui as colunas aos destinos.
    fn into(&mut self, cols: &[SCol], to: &[Ex]) -> Res<Bytes> {
        if cols.len() != to.len() {
            return Err(no("INTO"));
        }
        let mut o = vec![];
        for (c, t) in cols.iter().zip(to) {
            o.extend(assign(&c.val, &self.dest(t)?));
        }
        Ok(o)
    }
    fn dests(&mut self, v: &[Ex]) -> Res<Bytes> {
        let mut o = vec![];
        for e in v {
            o.extend(self.dest(e)?);
        }
        Ok(o)
    }

    fn stmt(&mut self, s: &PStmt) -> Res<()> {
        if s.line > 0 {
            let at = self.p.o.len();
            self.p.lines.push((s.line, s.col, at));
        }
        self.node(&s.node)
    }
    fn enter(&mut self, l: &Option<String>) -> Res<u8> {
        self.p.labels.push(l.clone());
        let n = b1(self.p.labels.len())?;
        self.emit([LABEL, n]);
        Ok(n)
    }
    fn target_loop(&self, l: &Option<String>) -> Res<u8> {
        let i = match l {
            Some(_) => self.p.labels.iter().rposition(|x| x == l),
            None => self.p.labels.len().checked_sub(1),
        };
        b1(i.ok_or_else(|| no("loop label"))? + 1)
    }
    /// Dentro de um bloco com WHEN, o que falha desfaz só a própria instrução.
    fn guarded(&mut self, b: Bytes) {
        if self.p.guards == 0 {
            self.emit(b);
        } else {
            self.emit([BEGIN, START_SAVEPOINT]);
            self.emit(b);
            self.emit([END_SAVEPOINT, END]);
        }
    }

    fn node(&mut self, n: &PNode) -> Res<()> {
        match n {
            PNode::Empty => self.emit([BEGIN, END]),
            PNode::Block(b) => self.block(b, false)?,
            PNode::Assign(t, e) => {
                let v = self.val(e)?;
                let t = if *t == Ex::Null { vec![NULL] } else { self.dest(t)? };
                self.emit(assign(&v, &t));
            }
            PNode::If(c, a, b) => {
                let c = self.pred(c, false)?;
                self.emit([IF]);
                self.emit(c);
                self.stmt(a)?;
                match b {
                    Some(b) => self.stmt(b)?,
                    None => self.emit([END]),
                }
            }
            PNode::While(l, c, b) => {
                let n = self.enter(l)?;
                let c = self.pred(c, false)?;
                self.emit([LOOP, BEGIN, IF]);
                self.emit(c);
                self.stmt(b)?;
                self.emit([LEAVE, n, END]);
                self.p.labels.pop();
            }
            PNode::ForSelect { label, query, into, cursor, body } => {
                self.enter(label)?;
                let mut s = match cursor {
                    Some(c) => self.named(c, query)?,
                    None => self.query(query)?,
                };
                self.emit([FOR]);
                self.emit(&s.rse);
                self.emit([BEGIN]);
                if let Some(c) = cursor {
                    self.expose(None, c, false, &s)?;
                    s.cols.clone_from(&self.scopes[0].items.last().ok_or_else(|| no("cursor"))?.cols);
                }
                if !into.is_empty() {
                    let v = self.into(&s.cols, into)?;
                    self.emit(v);
                } else if cursor.is_none() {
                    return Err(no("INTO"));
                }
                self.stmt(body)?;
                self.emit([END]);
                self.p.labels.pop();
            }
            PNode::ForExec { label, exec, body } => {
                self.enter(label)?;
                self.dynamic(exec, Some(body))?;
                self.p.labels.pop();
            }
            PNode::Leave(l) => {
                let n = self.target_loop(l)?;
                self.emit([LEAVE, n]);
            }
            PNode::Continue(l) => {
                let n = self.target_loop(l)?;
                self.emit([CONTINUE_LOOP, n]);
            }
            PNode::Exit => self.emit([LEAVE, 0]),
            PNode::Suspend => {
                self.emit([BEGIN]);
                self.send(1)?;
                self.emit([STALL, END]);
            }
            PNode::Return(e) => {
                if !self.p.func {
                    return Err(no("RETURN"));
                }
                let v = self.val(e)?;
                self.emit([BEGIN]);
                self.emit(assign(&v, &Slot::Var(0).bytes()?));
                self.send(0)?;
                self.emit([LEAVE, 0, END]);
            }
            PNode::SelectInto(q, into) => {
                let s = self.query(q)?;
                let v = self.into(&s.cols, into)?;
                self.emit([FOR, SINGULAR]);
                self.emit(&s.rse);
                self.emit([BEGIN]);
                self.emit(v);
                self.emit([END]);
            }
            PNode::Sql(s) => self.sql(s)?,
            PNode::ExecStmt(x) => self.dynamic(x, None)?,
            PNode::Open(n) => self.cursor_op(n, 0)?,
            PNode::Close(n) => self.cursor_op(n, 1)?,
            PNode::Fetch(n, dir, into) => {
                let c = self.p.cursors.get(n).cloned().ok_or_else(|| no(format!("cursor {n}")))?;
                self.cursor_op(n, if c.scroll { 3 } else { 2 })?;
                if c.scroll {
                    let (k, e) = match dir {
                        FetchDir::Next => (0, None),
                        FetchDir::Prior => (1, None),
                        FetchDir::First => (2, None),
                        FetchDir::Last => (3, None),
                        FetchDir::Absolute(e) => (4, Some(e)),
                        FetchDir::Relative(e) => (5, Some(e)),
                    };
                    let v = match e {
                        Some(e) => self.val(e)?,
                        None => vec![NULL],
                    };
                    self.emit([k]);
                    self.emit(v);
                } else if *dir != FetchDir::Next {
                    return Err(no("FETCH"));
                }
                let v = if into.is_empty() { vec![] } else { self.into(&c.item.cols, into)? };
                self.emit([BEGIN]);
                self.emit(v);
                self.emit([END]);
            }
            PNode::Raise => self.guarded(vec![ABORT, 5]),
            PNode::Exception(n, msg, using) => {
                if !self.cat.exceptions.contains_key(n) {
                    return Err(no(format!("exception {n}")));
                }
                let mut o = vec![ABORT, 2];
                put_name(&mut o, n)?;
                if let Some(m) = msg {
                    o[1] = 6;
                    o.extend(self.val(m)?);
                } else if !using.is_empty() {
                    o[1] = 7;
                    o.extend(w(using.len())?);
                    o.extend(self.vals(using)?);
                }
                self.guarded(o);
            }
            PNode::PostEvent(e, arg) => {
                let v = self.val(e)?;
                self.emit([if arg.is_some() { POST_ARG } else { POST }]);
                self.emit(v);
                if let Some(a) = arg {
                    let v = self.val(a)?;
                    self.emit(v);
                }
            }
            PNode::Autonomous(s) => {
                self.emit([AUTO_TRANS, 0]);
                self.stmt(s)?;
            }
        }
        Ok(())
    }
    fn cursor_op(&mut self, n: &str, op: u8) -> Res<()> {
        let k = self.p.cursors.get(n).and_then(|c| c.num).ok_or_else(|| no(format!("cursor {n}")))?;
        self.emit([CURSOR_STMT, op]);
        self.emit(w(k)?);
        Ok(())
    }

    /// EXECUTE STATEMENT, só ou em FOR.
    fn dynamic(&mut self, x: &ExecStmt, body: Option<&PStmt>) -> Res<()> {
        let sql = self.val(x.sql.as_ref().ok_or_else(|| no("EXECUTE STATEMENT"))?)?;
        let into = self.dests(&x.into)?;
        let bare = x.named.is_empty() && x.params.is_empty() && !x.autonomous && !x.common && !x.caller && [&x.external, &x.user, &x.password, &x.role].iter().all(|e| e.is_none());
        let n = w(x.into.len())?;
        if bare {
            match body {
                Some(b) => {
                    self.emit([EXEC_INTO]);
                    self.emit(n);
                    self.emit(sql);
                    self.emit([0]);
                    self.stmt(b)?;
                    self.emit(into);
                }
                None if x.into.is_empty() => self.guarded([vec![EXEC_SQL], sql].concat()),
                None => self.guarded([&[EXEC_INTO][..], &n, &sql, &[1], &into].concat()),
            }
            return Ok(());
        }
        let (named, params) = (x.named.len(), x.params.len());
        let mut o = vec![EXEC_STMT];
        if named + params > 0 {
            o.push(1);
            o.extend(w(named + params)?);
        }
        if !x.into.is_empty() {
            o.push(2);
            o.extend(n);
        }
        o.push(3);
        o.extend(sql);
        let mut tail = vec![];
        for (k, e) in [(5, &x.external), (6, &x.user), (7, &x.password), (14, &x.role)] {
            if let Some(e) = e {
                tail.push(k);
                tail.extend(self.val(e)?);
            }
        }
        if x.autonomous || x.common {
            tail.extend([9, if x.autonomous { 1 } else { 2 }]);
        }
        if x.caller {
            tail.push(10);
        }
        if named > 0 {
            tail.push(12);
            for (n, e) in &x.named {
                put_name(&mut tail, n)?;
                tail.extend(self.val(e)?);
            }
        } else if params > 0 {
            tail.push(11);
            tail.extend(self.vals(&x.params)?);
        }
        if !x.excess.is_empty() {
            tail.push(15);
            tail.extend(w(x.excess.len())?);
            for n in &x.excess {
                tail.extend(w(x.named.iter().position(|p| p.0 == *n).ok_or_else(|| no("EXCESS"))?)?);
            }
        }
        if !x.into.is_empty() {
            tail.push(13);
            tail.extend(into);
        }
        tail.push(END);
        match body {
            Some(b) => {
                self.emit(o);
                self.emit([4]);
                self.stmt(b)?;
                self.emit(tail);
            }
            None => self.guarded([o, tail].concat()),
        }
        Ok(())
    }

    // ------------------------------------------------------------ DML

    fn sql(&mut self, s: &Stmt) -> Res<()> {
        self.scopes.push(Scope::default());
        let r = match s {
            Stmt::Insert(i) => self.insert(i),
            Stmt::Update(u) => self.change(u, false),
            Stmt::Delete(u) => self.change(u, true),
            Stmt::UpdateOrInsert(u) => self.upsert(u),
            Stmt::Merge(m) => self.merge(m),
            Stmt::ExecProc { pkg, name, args, into } => self.exec_proc(pkg.as_deref(), name, args, into),
            _ => Err(no("statement")),
        };
        self.scopes.pop();
        let v = r?;
        if matches!(s, Stmt::ExecProc { .. }) { self.emit(v) } else { self.guarded(v) }
        Ok(())
    }
    fn exec_proc(&mut self, pkg: Option<&str>, name: &str, args: &[Ex], into: &[Ex]) -> Res<Bytes> {
        let mut o = vec![];
        if pkg.is_none() && self.c.locals.get(name).is_some_and(|l| !l.0) {
            o.push(EXEC_SUBPROC);
        } else {
            match self.owner(pkg, name, false) {
                Some(p) => {
                    o.push(EXEC_PROC2);
                    put_name(&mut o, &p)?;
                }
                None => o.push(EXEC_PROC),
            }
        }
        put_name(&mut o, name)?;
        o.extend(w(args.len())?);
        o.extend(self.vals(args)?);
        o.extend(w(into.len())?);
        o.extend(self.dests(into)?);
        Ok(o)
    }
    fn dml_table(&self, n: &str) -> Res<Arc<Relation>> {
        self.c.relation(n).ok_or_else(|| no(format!("table {n}")))
    }
    fn columns(rel: &Relation, cols: Option<&Vec<String>>, n: usize) -> Res<Vec<String>> {
        let v: Vec<String> = match cols {
            Some(c) => c.clone(),
            None if rel.is_view() => return Err(no("INSERT into a view without a column list")),
            None => rel.fields.iter().filter(|f| f.computed.is_none()).map(|f| f.name.clone()).collect(),
        };
        if v.len() != n {
            return Err(no("number of columns"));
        }
        Ok(v)
    }
    fn values(&mut self, table: &str, v: &[Option<Ex>]) -> Res<Vec<Bytes>> {
        let mut o = vec![];
        for e in v {
            o.push(match e {
                Some(e) => self.val(e)?,
                None => vec![],
            });
        }
        let _ = table;
        Ok(o)
    }
    /// Atribuições às colunas do contexto `ctx`. Um valor vazio é o padrão da coluna.
    fn sets(table: &str, cols: &[String], vals: &[Bytes], ctx: u8) -> Res<Bytes> {
        let mut o = vec![BEGIN];
        for (c, v) in cols.iter().zip(vals) {
            let mut d = vec![DEFAULT];
            if v.is_empty() {
                put_name(&mut d, table)?;
                put_name(&mut d, c)?;
            }
            o.extend(assign(if v.is_empty() { &d } else { v }, &field(ctx, c)?));
        }
        o.push(END);
        Ok(o)
    }
    /// RETURNING: `cur` é o registro visto sem qualificador; `old` e `new`, os qualificados.
    /// O contexto 255 é um registro que não existe.
    #[allow(clippy::too_many_arguments)]
    fn returning(&mut self, rel: &Relation, alias: &str, items: &[Item], into: &[Ex], cur: u8, old: Option<u8>, new: Option<u8>, extra: &[SItem]) -> Res<Bytes> {
        if items.is_empty() {
            return Ok(vec![]);
        }
        let mut v = vec![Self::table_item(rel, cur, alias)?];
        for (c, n) in [(old, "OLD"), (new, "NEW")] {
            if let Some(c) = c {
                let mut i = Self::table_item(rel, c, n)?;
                i.qualified = true;
                if c == 255 {
                    i.ctx = None;
                    i.cols.iter_mut().for_each(|c| c.val = vec![NULL]);
                }
                v.push(i);
            }
        }
        for i in extra {
            v.push(SItem { qualified: true, ..i.clone() });
        }
        self.scopes.push(Scope { items: v, ..Default::default() });
        let r = self.items(items);
        self.scopes.pop();
        let r = self.into(&r?, into)?;
        Ok([vec![BEGIN], r, vec![END]].concat())
    }

    fn insert(&mut self, i: &Insert) -> Res<Bytes> {
        let rel = self.dml_table(&i.table)?;
        let mut o = vec![];
        let (cols, vals) = match &i.source {
            InsertSrc::Default => (vec![], vec![]),
            InsertSrc::Values(v) => (Self::columns(&rel, i.cols.as_ref(), v.len())?, self.values(&i.table, v)?),
            InsertSrc::Query(q) => {
                let s = self.query(q)?;
                o.extend([FOR, MARKS, 1, 4]);
                if !i.returning.is_empty() {
                    o.push(SINGULAR);
                }
                o.extend(&s.rse);
                (Self::columns(&rel, i.cols.as_ref(), s.cols.len())?, s.cols.into_iter().map(|c| c.val).collect())
            }
        };
        let ctx = self.new_ctx()?;
        let ret = self.returning(&rel, &i.table, &i.returning, &i.into, ctx, None, Some(ctx), &[])?;
        match (i.overriding_system, ret.is_empty()) {
            (Some(s), _) => o.extend([STORE3, if s { 2 } else { 1 }]),
            (None, true) => o.push(STORE),
            (None, false) => o.push(STORE2),
        }
        o.extend(relation(&i.table, ctx)?);
        o.extend(Self::sets(&i.table, &cols, &vals, ctx)?);
        if i.overriding_system.is_some() && ret.is_empty() {
            o.push(NULL);
        }
        o.extend(ret);
        Ok(o)
    }

    /// Altera ou apaga o registro do contexto `old`. `marks` é 1 com cursor e 2 em MERGE.
    #[allow(clippy::too_many_arguments)]
    fn act(&mut self, rel: &Relation, alias: &str, old: u8, sets: Option<&[(String, Option<Ex>)]>, marks: Option<u8>, items: &[Item], into: &[Ex], extra: &[SItem]) -> Res<Bytes> {
        let marks = marks.map_or(vec![], |m| vec![MARKS, 1, m]);
        let Some(sets) = sets else {
            let merge = marks.last() == Some(&2);
            let ret = self.returning(rel, alias, items, into, old, merge.then_some(old), merge.then_some(255), extra)?;
            let del = [vec![ERASE, old], marks].concat();
            return Ok(if ret.is_empty() { del } else { [vec![BEGIN], ret, del, vec![END]].concat() });
        };
        let cols: Vec<String> = sets.iter().map(|s| s.0.clone()).collect();
        let vals: Vec<Option<Ex>> = sets.iter().map(|s| s.1.clone()).collect();
        let vals = self.values(&rel.name, &vals)?;
        let new = self.new_ctx()?;
        let ret = self.returning(rel, alias, items, into, new, Some(old), Some(new), extra)?;
        Ok([vec![if ret.is_empty() { MODIFY } else { MODIFY2 }, old, new], marks, Self::sets(&rel.name, &cols, &vals, new)?, ret].concat())
    }

    fn change(&mut self, u: &Update, delete: bool) -> Res<Bytes> {
        let rel = self.dml_table(&u.table)?;
        let alias = u.alias.as_deref().unwrap_or(&u.table);
        let sets = (!delete).then_some(u.sets.as_slice());
        if let Some(c) = &u.current_of {
            let t = self.p.cursors.get(c).and_then(|c| c.target.clone());
            let ctx = t.filter(|t| t.1 == u.table).ok_or_else(|| no(format!("cursor {c}")))?.0;
            let i = Self::table_item(&rel, ctx, alias)?;
            self.push_item(i);
            return self.act(&rel, alias, ctx, sets, Some(1), &u.returning, &u.into, &[]);
        }
        let (r, ctx) = self.table(&rel, u.alias.as_deref())?;
        let mut o = vec![FOR, MARKS, 1, 4];
        if !u.returning.is_empty() {
            o.push(SINGULAR);
        }
        o.extend([RSE, 1]);
        o.extend(r);
        o.extend(self.limit(u.skip.as_ref(), u.first.as_ref(), u.rows_to.as_ref())?);
        if u.skip_locked {
            o.push(SKIP_LOCKED);
        }
        if let Some(e) = &u.filter {
            o.push(BOOLEAN);
            o.extend(self.pred(e, false)?);
        }
        o.extend(self.order(&u.order, None)?);
        o.push(END);
        o.extend(self.act(&rel, alias, ctx, sets, None, &u.returning, &u.into, &[])?);
        Ok(o)
    }

    fn upsert(&mut self, u: &UpdateOrInsert) -> Res<Bytes> {
        let rel = self.dml_table(&u.table)?;
        let cols = Self::columns(&rel, u.cols.as_ref(), u.values.len())?;
        let vals = self.values(&u.table, &u.values)?;
        let (keys, op) = if u.matching.is_empty() {
            let pk = rel.primary().and_then(|i| self.cat.indexes.get(i)).ok_or_else(|| no("primary key"))?;
            (pk.cols.clone(), EQL)
        } else {
            (u.matching.clone(), EQUIV)
        };
        let (ins, new, old) = (self.new_ctx()?, self.new_ctx()?, self.new_ctx()?);
        let mut cond = vec![];
        for k in keys {
            let v = cols.iter().position(|c| *c == k).map(|i| &vals[i]).filter(|v| !v.is_empty()).ok_or_else(|| no("MATCHING"))?;
            cond.push([&[op][..], &field(old, &k)?, v].concat());
        }
        let upd = self.returning(&rel, &u.table, &u.returning, &u.into, new, Some(old), Some(new), &[])?;
        let add = self.returning(&rel, &u.table, &u.returning, &u.into, ins, Some(255), Some(ins), &[])?;
        let mut o = vec![BEGIN, FOR, MARKS, 1, 4];
        if !upd.is_empty() {
            o.push(SINGULAR);
        }
        o.extend([RSE, 1]);
        o.extend(relation(&u.table, old)?);
        o.push(BOOLEAN);
        o.extend(chain(AND, cond));
        o.extend([END, if upd.is_empty() { MODIFY } else { MODIFY2 }, old, new]);
        o.extend(Self::sets(&u.table, &cols, &vals, new)?);
        o.extend(upd);
        o.push(IF);
        o.extend(info_is(5, 0));
        o.push(if add.is_empty() { STORE } else { STORE2 });
        o.extend(relation(&u.table, ins)?);
        o.extend(Self::sets(&u.table, &cols, &vals, ins)?);
        o.extend(add);
        o.extend([END, END]);
        Ok(o)
    }

    fn merge(&mut self, m: &Merge) -> Res<Bytes> {
        let rel = self.dml_table(&m.table)?;
        let alias = m.alias.as_deref().unwrap_or(&m.table);
        let (src, ctxs) = self.from(&m.using)?;
        let (dst, tgt) = self.table(&rel, m.alias.as_deref())?;
        let on = self.pred(&m.on, false)?;
        let has = |k: MergeKind| m.whens.iter().any(|w| w.kind == k);
        let (add, lone) = (has(MergeKind::NotMatched), has(MergeKind::NotMatchedBySource));
        let join = match (add, lone) {
            (true, true) => vec![JOIN_TYPE, 3],
            (true, false) => vec![JOIN_TYPE, 1],
            (false, true) => vec![JOIN_TYPE, 2],
            _ => vec![],
        };
        let no_target = vec![MISSING, DBKEY, tgt];
        let no_source = [&[MISSING, DERIVED_EXPR, b1(ctxs.len())?][..], &ctxs, &[LITERAL, T_BOOL, 1]].concat();
        let not = |v: &Bytes| [&[NOT][..], v].concat();
        let all = std::mem::take(&mut self.scopes.last_mut().ok_or_else(|| no("MERGE"))?.items);
        let source = &all[..all.len() - 1];
        let mut any = vec![];
        let mut parts = HashMap::new();
        for kind in [MergeKind::Matched, MergeKind::NotMatched, MergeKind::NotMatchedBySource] {
            if !has(kind) {
                continue;
            }
            // Em NOT MATCHED só a origem é visível; em NOT MATCHED BY SOURCE, só o destino.
            let items = match kind {
                MergeKind::Matched => all.clone(),
                MergeKind::NotMatched => source.to_vec(),
                MergeKind::NotMatchedBySource => all[all.len() - 1..].to_vec(),
            };
            self.scopes.last_mut().ok_or_else(|| no("MERGE"))?.items = items;
            let mut conds = Some(vec![]);
            let mut acts = vec![];
            for x in m.whens.iter().filter(|x| x.kind == kind) {
                let c = match &x.cond {
                    Some(c) => Some(self.pred(c, false)?),
                    None => None,
                };
                let a = match &x.action {
                    MergeAction::Delete => self.act(&rel, alias, tgt, None, Some(2), &m.returning, &m.into, source)?,
                    MergeAction::Update(s) => self.act(&rel, alias, tgt, Some(s), Some(2), &m.returning, &m.into, source)?,
                    MergeAction::Insert(c, v) => {
                        let cols = Self::columns(&rel, c.as_ref(), v.len())?;
                        let vals = self.values(&m.table, v)?;
                        let ctx = self.new_ctx()?;
                        let ret = self.returning(&rel, alias, &m.returning, &m.into, ctx, Some(255), Some(ctx), source)?;
                        [vec![if ret.is_empty() { STORE } else { STORE2 }], relation(&m.table, ctx)?, Self::sets(&m.table, &cols, &vals, ctx)?, ret].concat()
                    }
                };
                match (&c, &mut conds) {
                    (Some(c), Some(v)) => v.push(c.clone()),
                    _ => conds = None,
                }
                let last = c.is_none();
                acts.push((c, a));
                if last {
                    break;
                }
            }
            let mask = match kind {
                MergeKind::Matched if lone => [vec![AND], not(&no_target), not(&no_source)].concat(),
                MergeKind::Matched => not(&no_target),
                MergeKind::NotMatched => no_target.clone(),
                MergeKind::NotMatchedBySource => no_source.clone(),
            };
            any.push(match conds {
                Some(v) => [vec![AND], mask, chain(OR, v)].concat(),
                None => mask,
            });
            // Cadeia de condições: o que não couber em nenhuma não faz nada.
            let mut o = vec![];
            for (c, a) in acts.into_iter().rev() {
                o = match c {
                    Some(c) => [vec![IF], c, a, if o.is_empty() { vec![END] } else { o }].concat(),
                    None => a,
                };
            }
            parts.insert(kind as u8, o);
        }
        self.scopes.last_mut().ok_or_else(|| no("MERGE"))?.items = all;
        let mut o = vec![FOR, MARKS, 1, 6];
        if !m.returning.is_empty() {
            o.push(SINGULAR);
        }
        o.extend([RSE, 1, RS_STREAM, 2]);
        o.extend([src, dst, join, vec![BOOLEAN], on, vec![END]].concat());
        let free = !add && !lone && any == [not(&no_target)];
        if !free {
            o.push(BOOLEAN);
            o.extend(chain(OR, any));
        }
        o.push(END);
        let mut rest = parts.remove(&(MergeKind::Matched as u8)).unwrap_or_default();
        if !rest.is_empty() && !add {
            rest = [vec![IF], not(&no_target), rest, vec![END]].concat();
        }
        for (k, mask) in [(MergeKind::NotMatched, &no_target), (MergeKind::NotMatchedBySource, &no_source)] {
            if let Some(a) = parts.remove(&(k as u8)) {
                rest = [vec![IF], mask.clone(), a, if rest.is_empty() { vec![END] } else { rest }].concat();
            }
        }
        o.extend(rest);
        Ok(o)
    }
}

fn suspends(v: &[PStmt]) -> bool {
    v.iter().any(|s| node_suspends(&s.node))
}
fn node_suspends(n: &PNode) -> bool {
    let one = |s: &PStmt| node_suspends(&s.node);
    match n {
        PNode::Suspend => true,
        PNode::Block(b) => suspends(&b.stmts) || b.whens.iter().any(|w| node_suspends(&w.1)),
        PNode::If(_, a, b) => one(a) || b.as_ref().is_some_and(|b| one(b)),
        PNode::While(_, _, b) | PNode::ForSelect { body: b, .. } | PNode::ForExec { body: b, .. } | PNode::Autonomous(b) => one(b),
        _ => false,
    }
}
