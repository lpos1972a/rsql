//! Execução de DDL sobre o catálogo da transação.

use crate::ast::*;
use crate::catalog::*;
use crate::charset;
use crate::compile::*;
use crate::error::*;
use crate::exec::*;
use crate::plan::*;
use crate::psql;
use crate::store::DdlEffect;
use crate::sys;
use crate::value::*;
use std::collections::BTreeMap;
use std::sync::Arc;

/// Um arquivo externo não guarda blobs nem arrays.
fn storable(rel: &Relation, col: &str, d: &Desc) -> Res<()> {
    if rel.kind != RelKind::External || !(d.is_blob() || d.is_array()) {
        return Ok(());
    }
    Err(gds("sqlerr").n(-607).gds("dsql_command_err").gds("dsql_type_not_supp_ext_tab").s(if d.is_array() { "ARRAY" } else { "BLOB" }).s(&rel.name).s(col))
}

/// (evento, tipo de objeto, nome, mensagem de falha)
fn describe(d: &Ddl) -> (String, &'static str, String, &'static str) {
    let m = |mode: &Mode, k: &'static str, n: &str, f: [&'static str; 4]| {
        let (v, f) = match mode {
            Mode::Create => ("CREATE", f[0]),
            Mode::Alter => ("ALTER", f[1]),
            Mode::CreateOrAlter => ("CREATE", f[2]),
            Mode::Recreate => ("CREATE", f[3]),
        };
        (format!("{v} {k}"), k, n.to_string(), f)
    };
    let x = |e: &str, k: &'static str, n: &str, f| (e.to_string(), k, n.to_string(), f);
    match d {
        Ddl::CreateTable { name, recreate, .. } => x("CREATE TABLE", "TABLE", name, if *recreate { "dsql_recreate_table_failed" } else { "dsql_create_table_failed" }),
        Ddl::AlterTable(n, _) => x("ALTER TABLE", "TABLE", n, "dsql_alter_table_failed"),
        Ddl::View { mode, name, .. } => m(mode, "VIEW", name, ["dsql_create_view_failed", "dsql_alter_view_failed", "dsql_create_alter_view_failed", "dsql_recreate_view_failed"]),
        Ddl::Index { name, .. } => x("CREATE INDEX", "INDEX", name, "dsql_create_index_failed"),
        Ddl::AlterIndex(n, _) | Ddl::SetStatistics(n) => x("ALTER INDEX", "INDEX", n, "dsql_alter_index_failed"),
        Ddl::CreateDomain { name, .. } => x("CREATE DOMAIN", "DOMAIN", name, "dsql_create_domain_failed"),
        Ddl::AlterDomain(n, _) => x("ALTER DOMAIN", "DOMAIN", n, "dsql_alter_domain_failed"),
        Ddl::Sequence { mode, name, .. } => m(mode, "SEQUENCE", name, ["dsql_create_sequence_failed", "dsql_alter_sequence_failed", "dsql_create_sequence_failed", "dsql_recreate_sequence_failed"]),
        Ddl::Exception { mode, name, .. } => m(mode, "EXCEPTION", name, ["dsql_create_except_failed", "dsql_alter_except_failed", "dsql_create_alter_except_failed", "dsql_recreate_except_failed"]),
        Ddl::Procedure { mode, def } => m(mode, "PROCEDURE", &def.node.name, ["dsql_create_proc_failed", "dsql_alter_proc_failed", "dsql_create_alter_proc_failed", "dsql_recreate_proc_failed"]),
        Ddl::Function { mode, def } => m(mode, "FUNCTION", &def.node.name, ["dsql_create_func_failed", "dsql_alter_func_failed", "dsql_create_alter_func_failed", "dsql_recreate_func_failed"]),
        Ddl::Trigger { mode, name, .. } => m(mode, "TRIGGER", name, ["dsql_create_trigger_failed", "dsql_alter_trigger_failed", "dsql_create_alter_trigger_failed", "dsql_recreate_trigger_failed"]),
        Ddl::Package { mode, name, .. } => m(mode, "PACKAGE", name, ["dsql_create_pack_failed", "dsql_alter_pack_failed", "dsql_create_alter_pack_failed", "dsql_recreate_pack_failed"]),
        Ddl::PackageBody { mode, name, .. } => {
            m(mode, "PACKAGE BODY", name, ["dsql_create_pack_body_failed", "dsql_create_pack_body_failed", "dsql_create_pack_body_failed", "dsql_recreate_pack_body_failed"])
        }
        Ddl::DropPackageBody(n) => x("DROP PACKAGE BODY", "PACKAGE BODY", n, "dsql_drop_pack_body_failed"),
        Ddl::Role(n) => x("CREATE ROLE", "ROLE", n, "dsql_create_role_failed"),
        Ddl::AlterRole(n) => x("ALTER ROLE", "ROLE", n, "dsql_alter_role_failed"),
        Ddl::User(mode, u) => m(mode, "USER", &u.name, ["dsql_create_user_failed", "dsql_alter_user_failed", "dsql_create_user_failed", "dsql_recreate_user_failed"]),
        Ddl::Drop(ObjKind::GlobalMapping, n) => x("", "MAPPING", n, "dsql_mapping_failed"),
        Ddl::Drop(ObjKind::Mapping, n) => x("DROP MAPPING", "MAPPING", n, "dsql_mapping_failed"),
        Ddl::Drop(k, n) => {
            let (k, f) = match k {
                ObjKind::Table => ("TABLE", "dsql_drop_table_failed"),
                ObjKind::View => ("VIEW", "dsql_drop_view_failed"),
                ObjKind::Trigger => ("TRIGGER", "dsql_drop_trigger_failed"),
                ObjKind::Procedure => ("PROCEDURE", "dsql_drop_proc_failed"),
                ObjKind::Function => ("FUNCTION", "dsql_drop_func_failed"),
                ObjKind::Package => ("PACKAGE", "dsql_drop_pack_failed"),
                ObjKind::Generator => ("SEQUENCE", "dsql_drop_sequence_failed"),
                ObjKind::Exception => ("EXCEPTION", "dsql_drop_except_failed"),
                ObjKind::Domain => ("DOMAIN", "dsql_drop_domain_failed"),
                ObjKind::Role => ("ROLE", "dsql_drop_role_failed"),
                ObjKind::User => ("USER", "dsql_drop_user_failed"),
                ObjKind::Index => ("INDEX", "dsql_drop_index_failed"),
                ObjKind::Collation => ("COLLATION", "dsql_drop_collation_failed"),
                _ => ("FILTER", "dsql_drop_filter_failed"),
            };
            x(&format!("DROP {k}"), k, n, f)
        }
        Ddl::Grant(_) => x("", "", "", "dsql_grant_failed"),
        Ddl::Revoke(_) | Ddl::RevokeAll(_) => x("", "", "", "dsql_revoke_failed"),
        Ddl::Comment { kind: ObjKind::Mapping | ObjKind::GlobalMapping, name, .. } => x("", "MAPPING", name, "dsql_mapping_failed"),
        Ddl::Comment { name, sub: Some(p), .. } => x("", "", &format!("{name}.{p}"), "dsql_comment_on_failed"),
        Ddl::Comment { name, .. } => x("", "", name, "dsql_comment_on_failed"),
        Ddl::Collation { name, .. } => x("CREATE COLLATION", "COLLATION", name, "dsql_create_collation_failed"),
        Ddl::AlterDatabase(_) => x("", "", "", "dsql_alter_database_failed"),
        Ddl::CharSetDefault(n, _) => x("ALTER CHARACTER SET", "CHARACTER SET", n, "dsql_alter_charset_failed"),
        Ddl::Mapping { name, global: true, .. } => x("", "MAPPING", name, "dsql_mapping_failed"),
        Ddl::Mapping { mode, name, .. } => m(mode, "MAPPING", name, ["dsql_mapping_failed"; 4]),
    }
}

pub(crate) struct D<'a> {
    pub sql: &'a str,
    pub a: &'a Att,
    pub c: &'a Ctx,
}

impl Att {
    pub fn ddl(&self, d: &Ddl, c: &Ctx, sql: &str) -> Res<()> {
        if c.tx.mode.read_only {
            return Err(gds("read_only_trans"));
        }
        let (mut event, kind, name, failed) = describe(d);
        if matches!(d, Ddl::Mapping { mode: Mode::CreateOrAlter, global: false, .. }) && self.catalog().mappings.contains_key(&name) {
            event = "ALTER MAPPING".into();
        }
        let x = D { sql, a: self, c };
        // Um gatilho não dispara pelo comando que o cria.
        let known = self.catalog();
        let trig = |before: bool| -> Res<()> {
            if event.is_empty() || self.no_triggers.get() {
                return Ok(());
            }
            let v = known.event_triggers(|e| matches!(e, TrigEvents::Ddl(b, ev) if *b == before && (ev.is_empty() || ev.contains(&event))));
            if v.is_empty() {
                return Ok(());
            }
            let mut m = BTreeMap::new();
            m.insert("EVENT_TYPE".to_string(), event.split(' ').next().unwrap_or("").to_string());
            m.insert("OBJECT_TYPE".into(), kind.into());
            m.insert("DDL_EVENT".into(), event.clone());
            m.insert("OBJECT_NAME".into(), name.clone());
            m.insert("SQL_TEXT".into(), sql.into());
            self.ctx_tx.borrow_mut().insert(u64::MAX, m);
            let r = v.iter().try_for_each(|t| psql::fire_trigger(self, c, t, ' ', None, &mut None));
            self.ctx_tx.borrow_mut().remove(&u64::MAX);
            r
        };
        trig(true)?;
        x.run(d).map_err(|e| {
            // Dependências são conferidas à parte, sem citar o comando.
            if e.first() == code_of("no_delete").unwrap_or(0) && e.is("dependency") || e.is("cannot_make_not_null") || e.is("extfile_uns_op") || e.is("del_last_field") {
                return gds("no_meta_update").chain(&e);
            }
            // Falhas do gerente de usuários chegam sem o cabeçalho de metadados.
            if kind == "USER" {
                return e;
            }
            let mut e = e;
            if e.is("dyn_no_priv") {
                let verb = event.split(' ').next().filter(|v| *v == "DROP").unwrap_or("ALTER");
                e = gds("no_priv").s(verb).s(kind).s(&name).gds("effective_user").s(&self.user);
            }
            if e.sqlcode() == -607 && e.0.args.first() == Some(&Arg::Gds(code_of("dsql_error").unwrap_or(0))) {
                e.0.args.remove(0);
            }
            let mut o = gds("no_meta_update").gds(failed);
            if !name.is_empty() {
                o = o.s(&name);
            }
            if kind == "MAPPING" {
                let (verb, global) = match d {
                    Ddl::Mapping { mode, global, .. } => (match mode { Mode::Create => "CREATE", Mode::Alter => "ALTER", _ => "CREATE OR ALTER" }, *global),
                    Ddl::Comment { kind, .. } => ("COMMENT ON", *kind == ObjKind::GlobalMapping),
                    Ddl::Drop(k, _) => ("DROP", *k == ObjKind::GlobalMapping),
                    _ => ("", false),
                };
                o = o.s(verb);
                if global && (self.is_admin() || !e.is("miss_prvlg")) {
                    o = o.gds(failed).s(&name).s(verb);
                }
            }
            o.chain(&e)
        })?;
        self.enter(&c.tx);
        trig(false)
    }
}

impl D<'_> {
    pub fn alter<T>(&self, f: impl FnOnce(&mut Catalog) -> Res<T>) -> Res<T> {
        let r = self.c.tx.alter(f)?;
        self.a.enter(&self.c.tx);
        Ok(r)
    }
    pub fn cat(&self) -> Arc<Catalog> {
        self.a.catalog()
    }
    /// Linha e coluna de um trecho no comando.
    fn place(&self, at: usize) -> (u32, u32) {
        let (l, c) = crate::lexer::line_col(self.sql, at.min(self.sql.len()));
        (l as u32, c as u32)
    }
    fn comp<'x>(&'x self, src: &'x str) -> Compiler<'x> {
        Compiler::new(self.a, self.cat(), if src.is_empty() { self.sql } else { src }).stored()
    }
    fn can_create(&self, kind: ObjKind, name: &str) -> Res<()> {
        let cat = self.cat();
        if self.a.is_admin() || cat.owner == self.a.user {
            return Ok(());
        }
        let roles = self.a.active_roles(&cat);
        let ok = cat.grants.iter().any(|g| g.object.is_empty() && matches!(g.privilege, 'C' | 'A') && g.kind == kind && (g.grantee == self.a.user || g.grantee == "PUBLIC" || roles.contains(&g.grantee)));
        if ok { Ok(()) } else { Err(gds("dyn_no_create_priv").s(name)) }
    }
    /// Altera os mapeamentos do banco ou os do servidor. Estes, como os usuários, valem na hora.
    fn mappings(&self, global: bool, f: impl FnOnce(&mut crate::mapping::Mappings) -> Res<()>) -> Res<()> {
        let ok = if global { self.a.is_server_admin() } else { self.a.is_admin() || self.cat().owner == self.a.user };
        if !ok {
            return Err(gds("adm_task_denied").gds("miss_prvlg").s("CHANGE_MAPPING_RULES"));
        }
        if global { self.a.sec.change_mappings(f) } else { self.alter(|c| f(&mut c.mappings)) }
    }
    fn no_user_admin(&self, what: &str, priv_: &str) -> Error {
        gds("random").s(format!("{what} record error")).gds("no_priv").s(priv_).s("TABLE").s("PLG$SRP_VIEW").gds("effective_user").s(&self.a.server_user)
    }
    fn can_alter(&self, owner: &str, kind: ObjKind) -> Res<()> {
        let cat = self.cat();
        if self.a.is_admin() || cat.owner == self.a.user || owner == self.a.user {
            return Ok(());
        }
        let ok = cat.grants.iter().any(|g| g.object.is_empty() && matches!(g.privilege, 'L' | 'O' | 'A') && g.kind == kind && g.grantee == self.a.user);
        if ok { Ok(()) } else { Err(gds("dyn_no_priv")) }
    }
    /// Falha se outro objeto depende de `name` (ou de uma coluna sua).
    fn no_deps(&self, name: &str, what: &str, col: Option<&str>, skip: &[&str]) -> Res<()> {
        let all: Vec<_> = sys::dependencies(&self.cat())
            .into_iter()
            .filter(|d| d.2 == name && d.0 != name && !skip.contains(&d.0.as_str()) && (col.is_none() || d.4.as_deref() == col))
            .collect();
        let v: std::collections::BTreeSet<&String> = all.iter().map(|d| &d.0).collect();
        let Some(first) = all.first() else { return Ok(()) };
        if let Some(c) = col {
            let kind = if self.cat().relations.get(&first.0).is_some_and(|r| r.view.is_some()) { "view " } else { "" };
            return Err(gds("dyn_dependency_exists").s(c).s(name).s(format!("{kind}{}", first.0)));
        }
        let e = gds("no_delete");
        let e = match all.iter().find_map(|d| d.4.as_ref()) {
            Some(c) => e.gds("field_name").s(format!("{name}.{c}")),
            None => e.gds(what).s(name),
        };
        Err(e.gds("dependency").n(v.len() as i32))
    }

    fn run(&self, d: &Ddl) -> Res<()> {
        let a = self.a;
        match d {
            Ddl::CreateTable { name, recreate, gtt, external, cols, cons, definer } => {
                self.can_create(ObjKind::Table, "TABLE")?;
                if *recreate && self.cat().relations.contains_key(name) {
                    self.drop_rel(name, false)?;
                }
                self.create_table(name, *gtt, external.as_deref(), cols, cons, *definer)
            }
            Ddl::AlterTable(n, ops) => {
                let r = self.cat().relations.get(n).cloned().filter(|r| !r.is_view()).ok_or_else(|| dsql(-607).gds("dsql_command_err").gds("dsql_table_not_found").s(n))?;
                self.can_alter(&r.owner, ObjKind::Table)?;
                ops.iter().try_for_each(|o| self.alter_table(n, o))
            }
            Ddl::View { mode, name, cols, query, check } => self.view(*mode, name, cols, query, *check),
            Ddl::Index { name, table, unique, desc, cols, expr, cond } => {
                let cat = self.cat();
                let r = cat.relations.get(table).filter(|r| !r.is_view()).ok_or_else(|| dsql(-607).gds("dsql_command_err").gds("dsql_table_not_found").s(table))?;
                self.can_alter(&r.owner, ObjKind::Table)?;
                if cat.indexes.contains_key(name) {
                    return Err(gds("dyn_dup_index").s(name));
                }
                for c in cols {
                    let f = r.field(c).ok_or_else(|| gds("idx_create_err").s(name).gds("dyn_column_does_not_exist").s(c).s(table))?;
                    if f.desc.is_array() {
                        return Err(gds("array_idx_err").s(name));
                    }
                    if f.desc.is_blob() {
                        return Err(gds("blob_idx_err").s(c));
                    }
                    if f.computed.is_some() {
                        return Err(gds("idx_create_err").s(name).gds("key_field_err").s(name));
                    }
                }
                self.create_index(Index {
                    id: 0, name: name.clone(), table: table.clone(), cols: cols.clone(), expr: expr.as_ref().map(|e| e.text.clone()), cond: cond.as_ref().map(|e| e.text.clone()),
                    unique: *unique, desc: *desc, active: true, comment: None,
                })
            }
            Ddl::AlterIndex(n, active) => {
                let i = self.index(n)?;
                if !active && self.cat().constraint_of_index(n).is_some() {
                    return Err(gds("integ_index_deactivate"));
                }
                self.unbuild(&i)?;
                self.alter(|c| {
                    c.indexes.insert(n.clone(), Arc::new(Index { active: *active, ..(*i).clone() }));
                    Ok(())
                })?;
                if *active { self.build(&self.index(n)?) } else { Ok(()) }
            }
            Ddl::SetStatistics(n) => {
                let i = self.index(n)?;
                if let Some(r) = self.cat().relations.get(&i.table) {
                    a.table(r, &self.c.tx)?.update_stats(i.id)?;
                }
                Ok(())
            }
            Ddl::CreateDomain { name, ty, default, check } => {
                self.can_create(ObjKind::Domain, "DOMAIN")?;
                if self.cat().domains.contains_key(name) {
                    return Err(dup("RDB$INDEX_2", "RDB$FIELDS", &[("RDB$FIELD_NAME", name)]));
                }
                let mut c = self.comp("");
                let (desc, _, not_null) = c.type_desc(ty)?;
                if let Some(d) = default {
                    if desc.is_array() {
                        return Err(gds("random").s(format!("Default value is not allowed for array type in domain {name}")));
                    }
                    c.to(&d.node, &desc)?;
                }
                let owner = a.user.clone();
                self.alter(|c| {
                    c.domains.insert(name.clone(), Arc::new(Domain {
                        name: name.clone(), desc, not_null, default: default.as_ref().map(|d| d.text.clone()), check: check.as_ref().map(|d| d.text.clone()), owner,
                        comment: None, collate: ty.collate.clone(),
                    }));
                    Ok(())
                })?;
                self.comp("").domain_check(name).map(|_| ())
            }
            Ddl::AlterDomain(n, ops) => ops.iter().try_for_each(|o| self.alter_domain(n, o)),
            Ddl::Sequence { mode, name, start, increment, restart } => {
                let old = self.cat().generators.get(name).cloned();
                if *increment == Some(0) {
                    return Err(gds("dyn_cant_use_zero_increment").s(name));
                }
                match (mode, &old) {
                    (Mode::Create, Some(_)) => return Err(gds("dyn_dup_generator").s(name)),
                    (Mode::Alter, None) => return Err(gds("dyn_gen_not_found").s(name)),
                    (Mode::Recreate, Some(_)) => self.drop(ObjKind::Generator, name)?,
                    (Mode::Alter | Mode::CreateOrAlter, Some(g)) => {
                        self.can_alter(&g.owner, ObjKind::Generator)?;
                        let inc = increment.unwrap_or(g.increment);
                        let mut ng = (**g).clone();
                        ng.increment = inc;
                        if let Some(s) = start {
                            ng.initial = *s;
                        }
                        let to = restart.or(start.map(Some));
                        if let Some(r) = to {
                            a.db.gen_set(g.id, r.unwrap_or(ng.initial) - inc);
                        }
                        return self.alter(|c| {
                            c.generators.insert(name.clone(), Arc::new(ng));
                            Ok(())
                        });
                    }
                    _ => {}
                }
                self.can_create(ObjKind::Generator, "GENERATOR")?;
                self.new_gen(name, start.unwrap_or(1), increment.unwrap_or(1), false)
            }
            Ddl::Exception { mode, name, msg } => {
                let old = self.cat().exceptions.get(name).cloned();
                match (mode, &old) {
                    (Mode::Create, Some(_)) => return Err(gds("dyn_dup_exception").s(name)),
                    (Mode::Alter, None) => return Err(gds("dyn_exc_not_exist").s(name)),
                    (_, Some(x)) => self.can_alter(&x.owner, ObjKind::Exception)?,
                    _ => self.can_create(ObjKind::Exception, "EXCEPTION")?,
                }
                self.alter(|c| {
                    let x = match old {
                        Some(o) => Exception { msg: msg.clone(), ..(*o).clone() },
                        None => {
                            let id = c.exceptions.values().map(|e| e.id).max().unwrap_or(0) + 1;
                            Exception { id, name: name.clone(), msg: msg.clone(), owner: a.user.clone(), comment: None }
                        }
                    };
                    c.exceptions.insert(name.clone(), Arc::new(x));
                    Ok(())
                })
            }
            Ddl::Procedure { mode, def } => self.routine(*mode, def, false),
            Ddl::Function { mode, def } => self.routine(*mode, def, true),
            Ddl::Trigger { mode, name, table, events, active, pos, definer, body } => {
                let cat = self.cat();
                let old = cat.triggers.get(name).cloned();
                match (mode, &old) {
                    (Mode::Create, Some(_)) => return Err(dup("RDB$INDEX_8", "RDB$TRIGGERS", &[("RDB$TRIGGER_NAME", name)])),
                    (Mode::Alter, None) => return Err(gds("dyn_trig_not_found").s(name)),
                    _ => {}
                }
                let old = old.filter(|_| *mode != Mode::Recreate);
                let table = table.clone().or(old.as_ref().and_then(|o| o.table.clone()));
                if let Some(t) = &table {
                    let r = cat.relations.get(t).ok_or_else(|| gds("dyn_table_not_found").s(t))?;
                    self.can_alter(&r.owner, ObjKind::Table)?;
                } else if !a.is_admin() && cat.owner != a.user {
                    return Err(gds("adm_task_denied"));
                }
                let events = events.clone().or(old.as_ref().map(|o| o.events.clone())).ok_or_else(|| dsql(-104).gds("command_end_err"))?;
                if table.is_some() != matches!(events, TrigEvents::Dml(..)) {
                    return Err(gds("dsql_incompatible_trigger_type"));
                }
                let t = Trigger {
                    name: name.clone(),
                    table,
                    events,
                    active: active.or(old.as_ref().map(|o| o.active)).unwrap_or(true),
                    pos: pos.or(old.as_ref().map(|o| o.pos)).unwrap_or(0),
                    text: body.as_ref().map(|b| b.text.clone()).or(old.as_ref().map(|o| o.text.clone())).unwrap_or_default(),
                    line: body.as_ref().map_or(1, |b| self.place(b.start).0),
                    col: body.as_ref().map_or(1, |b| self.place(b.start).1),
                    owner: a.user.clone(),
                    definer: definer.or(old.as_ref().and_then(|o| o.definer)),
                    comment: old.and_then(|o| o.comment.clone()),
                };
                self.alter(|c| {
                    c.triggers.insert(name.clone(), Arc::new(t));
                    Ok(())
                })?;
                a.compile_stored(ObjKind::Trigger, name).map(|_| ())
            }
            Ddl::Package { mode, name, definer, items, src } => self.package(*mode, name, *definer, items, src),
            Ddl::PackageBody { mode, name, items, src } => self.package_body(*mode, name, items, src, true),
            Ddl::DropPackageBody(n) => {
                let p = self.cat().packages.get(n).cloned().filter(|p| p.body.is_some()).ok_or_else(|| gds("dyn_package_not_found").s(n))?;
                self.can_alter(&p.owner, ObjKind::Package)?;
                let items = crate::parser_ddl::parse_package_items(&p.header, false)?;
                self.package(Mode::Alter, n, p.definer, &items, &p.header)
            }
            Ddl::Role(n) => {
                self.can_create(ObjKind::Role, "ROLE")?;
                if self.cat().roles.contains_key(n) {
                    return Err(gds("dyn_dup_sql_role").s(n));
                }
                if a.sec.get(n).is_some() {
                    return Err(gds("dyn_inv_sql_role_name").s(n));
                }
                self.alter(|c| {
                    c.roles.insert(n.clone(), Role { owner: a.user.clone(), comment: None });
                    Ok(())
                })
            }
            Ddl::AlterRole(_) => Ok(()),
            Ddl::Mapping { mode, name, global, def } => self.mappings(*global, |m| crate::mapping::put(m, *mode, name, def)),
            Ddl::Drop(k @ (ObjKind::Mapping | ObjKind::GlobalMapping), n) => self.mappings(*k == ObjKind::GlobalMapping, |m| crate::mapping::remove(m, n)),
            Ddl::Comment { kind: k @ (ObjKind::Mapping | ObjKind::GlobalMapping), name, text, .. } => {
                self.mappings(*k == ObjKind::GlobalMapping, |m| crate::mapping::comment(m, name, text.clone()))
            }
            Ddl::User(mode, u) => {
                let own = u.name == a.server_user && *mode == Mode::Alter && u.admin.is_none() && u.active.is_none();
                if !a.is_server_admin() && !own {
                    if *mode == Mode::Alter {
                        return Err(gds("random").s(format!("record not found for user: {}", u.name)));
                    }
                    return Err(self.no_user_admin("add", "INSERT"));
                }
                a.sec.apply(*mode, u)
            }
            Ddl::Drop(k, n) => self.drop(*k, n),
            Ddl::Grant(g) => self.grant(g),
            Ddl::Revoke(g) => self.revoke(g),
            Ddl::RevokeAll(v) => {
                if !a.is_admin() {
                    return Err(gds("adm_task_denied"));
                }
                self.alter(|c| {
                    c.grants.retain(|g| !v.iter().any(|(_, n)| *n == g.grantee));
                    Ok(())
                })
            }
            Ddl::Comment { kind, name, sub, text } => self.comment(*kind, name, sub.as_deref(), text.clone()),
            Ddl::Collation { name, charset: cs, from, ci, ai, .. } => {
                let id = charset::by_name(cs).ok_or_else(|| gds("charset_not_found").s(cs))?;
                let base = match from {
                    Some(f) => self.comp("").collation(id, f)?,
                    None => charset::coll_by_name(id, name).ok_or_else(|| gds("collation_not_installed").s(name).s(cs))?,
                };
                self.alter(|c| {
                    if c.collations.contains_key(name) {
                        return Err(dup("RDB$INDEX_20", "RDB$COLLATIONS", &[("RDB$COLLATION_NAME", name)]));
                    }
                    let k = c.collations.values().map(|c| c.coll.id).max().unwrap_or(255).max(255) + 1;
                    let coll = charset::Coll { id: k, ci: *ci || base.ci, ai: *ai || base.ai, ling: base.ling };
                    c.collations.insert(name.clone(), Collation { name: name.clone(), cs: id, base: from.clone(), coll });
                    Ok(())
                })
            }
            Ddl::AlterDatabase(ops) => {
                if !a.is_admin() && self.cat().owner != a.user {
                    return Err(gds("adm_task_denied"));
                }
                for o in ops {
                    match o {
                        DbOp::DefaultCharset(n) => {
                            let id = charset::by_name(n).ok_or_else(|| gds("charset_not_found").s(n))?;
                            self.alter(|c| {
                                c.charset = id;
                                Ok(())
                            })?;
                        }
                        DbOp::Linger(n) => self.alter(|c| {
                            c.linger = *n;
                            Ok(())
                        })?,
                        DbOp::BeginBackup | DbOp::EndBackup => return unsupported("ALTER DATABASE BEGIN/END BACKUP"),
                        DbOp::Other => return unsupported("this ALTER DATABASE clause"),
                    }
                }
                Ok(())
            }
            Ddl::CharSetDefault(cs, coll) => {
                let id = charset::by_name(cs).ok_or_else(|| gds("charset_not_found").s(cs))?;
                self.comp("").collation(id, coll)?;
                self.alter(|c| {
                    c.default_colls.insert(id, coll.clone());
                    Ok(())
                })
            }
        }
    }

    // ------------------------------------------------------------ tabelas

    fn index(&self, n: &str) -> Res<Arc<Index>> {
        self.cat().indexes.get(n).cloned().ok_or_else(|| gds("dyn_index_not_found"))
    }
    fn new_gen(&self, name: &str, start: i64, inc: i64, system: bool) -> Res<()> {
        let id = self.alter(|c| {
            let id = c.new_id();
            let g = Generator { id, name: name.into(), initial: start, increment: inc, owner: self.a.user.clone(), system, comment: None };
            c.generators.insert(name.into(), Arc::new(g));
            Ok(id)
        })?;
        self.c.tx.effect(DdlEffect::CreatedGen(id));
        self.a.db.gen_set(id, start.wrapping_sub(inc));
        Ok(())
    }
    pub fn create_index(&self, mut i: Index) -> Res<()> {
        let name = i.name.clone();
        self.alter(|c| {
            i.id = c.new_id();
            c.indexes.insert(i.name.clone(), Arc::new(i));
            Ok(())
        })?;
        self.build(&self.index(&name)?)
    }
    /// Constrói os dados do índice.
    fn build(&self, i: &Arc<Index>) -> Res<()> {
        let cat = self.cat();
        let Some(r) = cat.relations.get(&i.table) else { return Ok(()) };
        let key = make_key(&cat, i)?;
        let t = self.a.table(r, &self.c.tx)?;
        self.a.write(self.c, &t, || t.add_index(&self.a.db, self.c.tx.id, i.id, i.unique, key.clone()))?;
        self.c.tx.effect(DdlEffect::CreatedIndex(t, i.id));
        Ok(())
    }
    fn unbuild(&self, i: &Arc<Index>) -> Res<()> {
        if let Some(r) = self.cat().relations.get(&i.table) {
            self.c.tx.effect(DdlEffect::DroppedIndex(self.a.table(r, &self.c.tx)?, i.id));
        }
        Ok(())
    }
    /// Troca a identidade de índices cuja codificação mudou e os reconstrói.
    fn rebuild(&self, table: &str, col: &str) -> Res<()> {
        let v: Vec<Arc<Index>> = self.cat().table_indexes(table).filter(|i| i.cols.iter().any(|c| c == col) || i.expr.is_some() || i.cond.is_some()).cloned().collect();
        for i in v {
            self.unbuild(&i)?;
            self.create_index((*i).clone())?;
        }
        Ok(())
    }
    pub fn update_rel(&self, n: &str, f: impl FnOnce(&mut Relation) -> Res<()>) -> Res<()> {
        self.alter(|c| {
            let r = c.relations.get_mut(n).ok_or_else(|| gds("dyn_table_not_found").s(n))?;
            f(Arc::make_mut(r))
        })
    }
    /// Nome automático ainda livre.
    fn auto(&self, kind: &str, prefix: &str) -> Res<String> {
        self.alter(|c| {
            loop {
                let n = format!("{prefix}{}", c.count(kind));
                let used = c.indexes.contains_key(&n) || c.generators.contains_key(&n) || c.relations.values().any(|r| r.constraints.iter().any(|k| k.name == n));
                if !used {
                    return Ok(n);
                }
            }
        })
    }

    fn create_table(&self, name: &str, gtt: GttKind, file: Option<&str>, cols: &[ColDef], cons: &[ConDef], definer: Option<bool>) -> Res<()> {
        let cat = self.cat();
        if cat.relations.contains_key(name) || cat.procedures.contains_key(name) || system_relations().contains_key(name) {
            return Err(gds("dyn_dup_table").s(name));
        }
        let kind = match gtt {
            GttKind::None if file.is_some() => RelKind::External,
            GttKind::None => RelKind::Table,
            GttKind::DeleteRows => RelKind::GttDelete,
            GttKind::PreserveRows => RelKind::GttPreserve,
        };
        let id = self.alter(|c| {
            let id = c.new_id();
            let r = Relation {
                id, name: name.into(), kind, fields: vec![], next_field: 0, constraints: vec![], view: None, owner: self.a.user.clone(), definer, file: file.map(str::to_string), comment: None,
            };
            c.relations.insert(name.into(), Arc::new(r));
            Ok(id)
        })?;
        if kind == RelKind::Table {
            self.a.db.create_table(id);
            self.c.tx.effect(DdlEffect::CreatedTable(id));
        }
        // Nomes automáticos seguem a ordem declarada, embora a criação siga a das dependências.
        let mut cols = cols.to_vec();
        let mut cons = cons.to_vec();
        for c in &mut cols {
            let nn = |k: &ConDef| matches!(k.kind, ConKind::NotNull);
            if !c.constraints.iter().any(nn) && c.constraints.iter().any(|k| matches!(k.kind, ConKind::Primary(_))) {
                c.constraints.insert(0, ConDef { auto: false, name: None, kind: ConKind::NotNull, index: None });
            }
            // NOT NULL recebe o nome antes das demais restrições da coluna.
            c.constraints.sort_by_key(|k| !nn(k));
        }
        for c in cols.iter_mut().flat_map(|c| c.constraints.iter_mut()).chain(cons.iter_mut()).filter(|c| c.name.is_none()) {
            c.name = Some(self.auto("INTEG_", "INTEG_")?);
            c.auto = true;
        }
        for c in cols.iter().filter(|c| c.computed.is_none()) {
            self.add_col(name, c, false)?;
        }
        for c in cols.iter().filter(|c| c.computed.is_some()) {
            self.add_col(name, c, false)?;
        }
        // Colunas calculadas voltam à posição declarada.
        self.update_rel(name, |r| {
            r.fields.sort_by_key(|f| cols.iter().position(|c| c.name == f.name));
            r.fields.iter_mut().enumerate().for_each(|(i, f)| f.id = i);
            Ok(())
        })?;
        let all: Vec<ConDef> = cols.iter().flat_map(|c| c.constraints.iter().cloned()).chain(cons.iter().cloned()).collect();
        let rank = |k: &ConKind| match k {
            ConKind::Primary(_) | ConKind::Unique(_) => 0,
            ConKind::Foreign { .. } => 1,
            _ => 2,
        };
        for k in 0..3 {
            for c in all.iter().filter(|c| rank(&c.kind) == k && !matches!(c.kind, ConKind::NotNull)) {
                self.add_con(name, c)?;
            }
        }
        self.a.rel_c(name).map(|_| ())
    }

    fn add_col(&self, table: &str, c: &ColDef, existing: bool) -> Res<()> {
        let cat = self.cat();
        let rel = cat.relations.get(table).cloned().ok_or_else(|| gds("dyn_table_not_found").s(table))?;
        if rel.field(&c.name).is_some() {
            return Err(dup("RDB$INDEX_15", "RDB$RELATION_FIELDS", &[("RDB$FIELD_NAME", &c.name), ("RDB$RELATION_NAME", table)]));
        }
        let mut f = Field {
            name: c.name.clone(), id: rel.next_field, desc: Desc::new(Ty::Long), domain: None, not_null: false, default: None, computed: None, identity: None, retyped: false,
            comment: None, collate: None,
        };
        let mut comp = self.comp("");
        if let Some(t) = &c.ty {
            let (d, dom, nn) = comp.type_desc(t)?;
            (f.desc, f.domain, f.not_null) = (d, dom, nn);
            f.collate = t.collate.clone();
            storable(&rel, &c.name, &f.desc)?;
        }
        if let Some(e) = &c.computed {
            let slot = comp.slot();
            let mut item = Compiler::table_item(&rel, slot, table);
            comp.computed(&rel, &mut item)?;
            let (_, d) = comp.with_items(vec![item], |c| c.scalar(&e.node))?;
            if c.ty.is_none() {
                f.desc = d.null_if(true);
            }
            f.computed = Some(e.text.clone());
        }
        f.not_null |= c.constraints.iter().any(|k| matches!(k.kind, ConKind::NotNull | ConKind::Primary(_)));
        f.desc.nullable = true;
        if let Some(d) = &c.default {
            f.default = Some(d.text.clone());
            comp.to(&d.node, &f.desc)?;
        }
        if let Some((always, start, inc)) = c.identity {
            if inc == 0 {
                return Err(gds("dyn_cant_use_zero_inc_ident").s(&c.name).s(table));
            }
            let g = self.auto("IDENTITY", "RDB$")?;
            self.new_gen(&g, start, inc, true)?;
            f.identity = Some(Identity { always, generator: g });
            f.not_null = true;
        }
        let nn_name = c.constraints.iter().find_map(|k| match (&k.kind, &k.name) {
            (ConKind::NotNull, Some(n)) => Some(n.clone()),
            _ => None,
        });
        let nn = f.not_null && f.domain.as_ref().and_then(|d| cat.domains.get(d)).is_none_or(|d| !d.not_null);
        let nn_name = if nn { Some(nn_name.map_or_else(|| self.auto("INTEG_", "INTEG_"), Ok)?) } else { None };
        let (id, computed, not_null) = (f.id, f.computed.is_some(), f.not_null);
        let name = c.name.clone();
        self.update_rel(table, |r| {
            r.next_field = r.next_field.max(f.id + 1);
            r.fields.push(f);
            if let Some(n) = nn_name {
                r.constraints.push(Constraint { name: n, kind: ConType::NotNull { col: name } });
            }
            Ok(())
        })?;
        if existing && !computed {
            // Registros antigos recebem o padrão apenas quando a coluna não admite nulos.
            let rel = self.cat().relations[table].clone();
            let rc = self.a.rel_c(table)?;
            let has_rows = self.a.table_len(&rel) > 0;
            if has_rows && not_null {
                self.a.rewrite(self.c, &rel, |mut v| {
                    v.resize(rel.next_field, Value::Null);
                    v[id] = self.a.default_of(&rc, id, self.c)?;
                    Ok(v)
                })?;
            }
        }
        Ok(())
    }

    fn add_con(&self, table: &str, c: &ConDef) -> Res<()> {
        let cat = self.cat();
        let rel = cat.relations.get(table).cloned().ok_or_else(|| gds("dyn_table_not_found").s(table))?;
        let name = match &c.name {
            Some(n) => n.clone(),
            None => self.auto("INTEG_", "INTEG_")?,
        };
        if cat.relations.values().any(|r| r.constraints.iter().any(|k| k.name == name)) {
            return Err(dup("RDB$INDEX_12", "RDB$RELATION_CONSTRAINTS", &[("RDB$CONSTRAINT_NAME", &name)]));
        }
        let col = |n: &String| rel.field(n).cloned().ok_or_else(|| gds("dyn_column_does_not_exist").s(n).s(table));
        let index = |cols: &[String], unique: bool, auto: &str| -> Res<String> {
            for n in cols {
                let f = col(n)?;
                if f.desc.is_blob() {
                    return Err(gds("blob_idx_err").s(n));
                }
            }
            let (n, desc) = match &c.index {
                Some((n, d)) => (n.clone(), *d),
                None => (c.name.clone().filter(|_| !c.auto).map_or_else(|| self.auto("INDEX", auto), Ok)?, false),
            };
            if self.cat().indexes.contains_key(&n) {
                return Err(gds("dyn_dup_index").s(&n));
            }
            for f in cols {
                if col(f)?.desc.is_array() {
                    return Err(gds("array_idx_err").s(&n));
                }
            }
            self.create_index(Index { id: 0, name: n.clone(), table: table.into(), cols: cols.to_vec(), expr: None, cond: None, unique, desc, active: true, comment: None })?;
            Ok(n)
        };
        let kind = match &c.kind {
            ConKind::NotNull => return Ok(()),
            ConKind::Check(s) => {
                let mut comp = self.comp("");
                let slot = comp.slot();
                comp.isolated(&rel, slot, |c| c.cond(&s.node))?;
                ConType::Check { text: s.text.clone(), trig: self.alter(|c| Ok((c.count("CHECK_"), c.count("CHECK_")).0))? }
            }
            ConKind::Primary(v) => {
                if rel.primary().is_some() {
                    return Err(gds("primary_key_exists"));
                }
                for n in v {
                    col(n)?;
                }
                self.set_not_null(table, v)?;
                ConType::Primary { index: index(v, true, "RDB$PRIMARY")? }
            }
            ConKind::Unique(v) => ConType::Unique { index: index(v, true, "RDB$")? },
            ConKind::Foreign { cols, table: pt, refs, on_update, on_delete } => {
                let no_key = || dsql(-607).gds("dsql_command_err").gds("reftable_requires_pk");
                let p = self.cat().relations.get(pt).cloned().ok_or_else(no_key)?;
                if rel.kind == RelKind::External {
                    if refs.is_empty() && p.primary().is_none() {
                        return Err(no_key());
                    }
                    return Err(gds("dyn_cant_use_in_foreignkey").s(format!("external table \"{table}\"")));
                }
                if (p.kind == RelKind::Table) != (rel.kind == RelKind::Table) {
                    return Err(gds("dyn_wrong_gtt_scope").s(table).s(pt));
                }
                self.a.check_access(&cat, None, 'R', ObjKind::Table, pt, &p.owner, None)?;
                let nf = || gds("random").s(format!("could not find UNIQUE or PRIMARY KEY constraint in table {pt} with specified columns"));
                // Índice referenciado: a chave primária ou uma UNIQUE com as mesmas colunas.
                let key = p.constraints.iter().find_map(|k| match &k.kind {
                    ConType::Primary { index } if refs.is_empty() => self.cat().indexes.get(index).cloned(),
                    ConType::Primary { index } | ConType::Unique { index } if !refs.is_empty() => {
                        self.cat().indexes.get(index).filter(|i| i.cols.len() == refs.len() && refs.iter().all(|r| i.cols.contains(r))).cloned()
                    }
                    _ => None,
                });
                let key = match key {
                    Some(k) => k,
                    None if refs.is_empty() => return Err(dsql(-607).gds("dsql_command_err").gds("reftable_requires_pk")),
                    None => return Err(nf()),
                };
                if key.cols.len() != cols.len() {
                    return Err(gds("key_field_count_err"));
                }
                // Colunas locais na ordem do índice referenciado.
                let mut mine = vec![];
                for (i, k) in key.cols.iter().enumerate() {
                    let j = if refs.is_empty() { i } else { refs.iter().position(|r| r == k).ok_or_else(nf)? };
                    let f = col(&cols[j])?;
                    let d = p.field(k).ok_or_else(nf)?.desc;
                    if KeyClass::of(&f.desc) != KeyClass::of(&d) || f.desc.is_dt() && f.desc.ty != d.ty {
                        return Err(gds("partner_idx_incompat_type").n(i as i32 + 1));
                    }
                    mine.push(cols[j].clone());
                }
                let ix = index(&mine, false, "RDB$FOREIGN")?;
                let n = [on_update, on_delete].iter().filter(|a| !matches!(a, RefAction::NoAction)).count();
                let trig = self.alter(|c| Ok((0..n).map(|_| c.count("CHECK_")).min().unwrap_or(0)))?;
                ConType::Foreign { trig, index: ix, table: pt.clone(), ref_index: key.name.clone(), on_update: *on_update, on_delete: *on_delete }
            }
        };
        let k = Constraint { name, kind };
        self.update_rel(table, |r| {
            r.constraints.push(k.clone());
            Ok(())
        })?;
        // Confere os registros existentes.
        let rel = self.cat().relations[table].clone();
        if self.a.table_len(&rel) > 0 && matches!(k.kind, ConType::Foreign { .. }) {
            self.a.check_existing(self.c, &rel)?;
        }
        Ok(())
    }

    fn set_not_null(&self, table: &str, cols: &[String]) -> Res<()> {
        let rel = self.cat().relations[table].clone();
        for n in cols {
            let Some(f) = rel.field(n).filter(|f| !f.not_null) else { continue };
            let id = f.id;
            if self.a.table_len(&rel) > 0 {
                self.a.rewrite(self.c, &rel, |v| {
                    if v.get(id).is_none_or(Value::is_null) { Err(gds("cannot_make_not_null").s(n).s(table)) } else { Ok(v) }
                })?;
            }
            self.update_rel(table, |r| {
                r.fields.iter_mut().filter(|f| f.name == *n).for_each(|f| f.not_null = true);
                Ok(())
            })?;
        }
        Ok(())
    }

    fn drop_con(&self, table: &str, name: &str) -> Res<()> {
        let cat = self.cat();
        let rel = cat.relations.get(table).cloned().ok_or_else(|| gds("dyn_table_not_found").s(table))?;
        let k = rel.constraints.iter().find(|k| k.name == name).cloned().ok_or_else(|| gds("random").s(format!("CONSTRAINT {name} does not exist.")))?;
        if let ConType::Primary { index } | ConType::Unique { index } = &k.kind {
            let used = cat.relations.values().any(|r| r.name != table && r.constraints.iter().any(|c| matches!(&c.kind, ConType::Foreign { ref_index, .. } if ref_index == index)));
            if used {
                return Err(gds("integ_fail").n(1).gds("primary_key_ref"));
            }
        }
        if let ConType::Primary { index } | ConType::Unique { index } | ConType::Foreign { index, .. } = &k.kind {
            if let Some(i) = cat.indexes.get(index) {
                self.unbuild(i)?;
            }
        }
        self.alter(|c| {
            if let ConType::Primary { index } | ConType::Unique { index } | ConType::Foreign { index, .. } = &k.kind {
                c.indexes.remove(index);
            }
            if let Some(r) = c.relations.get_mut(table) {
                let r = Arc::make_mut(r);
                r.constraints.retain(|x| x.name != name);
                if let ConType::NotNull { col } = &k.kind {
                    r.fields.iter_mut().filter(|f| f.name == *col).for_each(|f| f.not_null = false);
                }
            }
            Ok(())
        })
    }

    fn alter_table(&self, table: &str, op: &AlterOp) -> Res<()> {
        let rel = self.cat().relations[table].clone();
        match op {
            AlterOp::Add(c) => {
                self.add_col(table, c, true)?;
                for k in c.constraints.iter().filter(|k| !matches!(k.kind, ConKind::NotNull)) {
                    self.add_con(table, k)?;
                }
                Ok(())
            }
            AlterOp::AddCon(c) => {
                // Em uma tabela que já existe, a chave primária não muda a nulidade das colunas.
                if let ConKind::Primary(v) = &c.kind {
                    let cat = self.cat();
                    let no_null = |f: &Field| f.not_null || f.domain.as_ref().and_then(|d| cat.domains.get(d)).is_some_and(|d| d.not_null);
                    if let Some(f) = v.iter().filter_map(|n| cat.relations[table].field(n)).find(|f| !no_null(f)) {
                        return Err(gds("random").s(format!("Column: {} not defined as NOT NULL - cannot be used in PRIMARY KEY constraint definition", f.name)));
                    }
                }
                self.add_con(table, c)
            }
            AlterOp::DropCon(n) => self.drop_con(table, n),
            AlterOp::Drop(n) => {
                let f = rel.field(n).ok_or_else(|| gds("dyn_column_does_not_exist").s(n).s(table))?;
                if rel.fields.len() == 1 {
                    return Err(gds("del_last_field"));
                }
                let own = sys::implicit(rel.id, f.id);
                self.no_deps(table, "table_name", Some(n), &[&own])?;
                let cat = self.cat();
                for i in cat.table_indexes(table) {
                    if !i.cols.contains(n) {
                        continue;
                    }
                    match cat.constraint_of_index(&i.name) {
                        Some((_, k)) if i.cols.len() == 1 => self.drop_con(table, &k.name)?,
                        Some(_) => return Err(gds("cnstrnt_fld_del")),
                        None if i.cols.len() > 1 => return Err(gds("no_delete").gds("index_name").s(&i.name)),
                        None => self.drop(ObjKind::Index, &i.name)?,
                    }
                }
                if let Some(i) = &f.identity {
                    self.drop_gen(&i.generator)?;
                }
                let id = f.id;
                self.update_rel(table, |r| {
                    r.fields.retain(|f| f.name != *n);
                    r.constraints.retain(|k| !matches!(&k.kind, ConType::NotNull { col } if col == n));
                    Ok(())
                })?;
                if f.computed.is_none() && self.a.table_len(&rel) > 0 {
                    // Libera o espaço do valor; a posição não é reutilizada.
                    self.a.rewrite(self.c, &rel, |mut v| {
                        if let Some(x) = v.get_mut(id) {
                            *x = Value::Null;
                        }
                        Ok(v)
                    })?;
                }
                Ok(())
            }
            AlterOp::SqlSecurity(d) => self.update_rel(table, |r| {
                r.definer = *d;
                Ok(())
            }),
            AlterOp::Publication => Ok(()),
            AlterOp::Alter(n, x) => self.alter_col(table, &rel, n, x),
        }
    }

    fn alter_col(&self, table: &str, rel: &Relation, n: &str, x: &AlterCol) -> Res<()> {
        let f = rel.field(n).ok_or_else(|| gds("dyn_column_does_not_exist").s(n).s(table))?.clone();
        let set = |g: &dyn Fn(&mut Field)| {
            self.update_rel(table, |r| {
                r.fields.iter_mut().filter(|f| f.name == n).for_each(g);
                Ok(())
            })
        };
        match x {
            AlterCol::Type(t) => {
                if f.computed.is_some() {
                    return Err(gds("dyn_cannot_addrem_computed").s(n));
                }
                let (d, dom, _) = self.comp("").type_desc(t)?;
                storable(&rel, n, &d)?;
                can_convert(n, &f.desc, &d)?;
                set(&|f| {
                    f.desc = d;
                    f.domain = dom.clone();
                    f.collate = t.collate.clone();
                })?;
                self.convert(table, f.id, &f.desc, &d)?;
                self.rebuild(table, n)
            }
            AlterCol::Default(d) => {
                if let Some(d) = d {
                    self.comp("").to(&d.node, &f.desc)?;
                }
                set(&|f| f.default = d.as_ref().map(|d| d.text.clone()))
            }
            AlterCol::NotNull(true) => self.set_not_null(table, &[n.to_string()]),
            AlterCol::NotNull(false) => {
                if let Some(i) = rel.primary().and_then(|p| self.cat().indexes.get(p).cloned()) {
                    if i.cols.iter().any(|c| c == n) {
                        return Err(gds("primary_key_notnull"));
                    }
                }
                self.update_rel(table, |r| {
                    r.constraints.retain(|k| !matches!(&k.kind, ConType::NotNull { col } if col == n));
                    r.fields.iter_mut().filter(|f| f.name == n).for_each(|f| f.not_null = false);
                    Ok(())
                })
            }
            AlterCol::Rename(to) => {
                if rel.field(to).is_some() {
                    return Err(gds("dyn_field_name_exists").s(n).s(to).s(table));
                }
                let deps: Vec<_> = sys::dependencies(&self.cat()).into_iter().filter(|d| d.2 == table && d.4.as_deref() == Some(n)).collect();
                if let Some(d) = deps.first() {
                    return Err(gds("dyn_dependency_exists").s(n).s(table).s(&d.0));
                }
                if rel.constraints.iter().any(|k| matches!(&k.kind, ConType::Check { text, .. } if text.to_uppercase().contains(n))) {
                    return Err(gds("cnstrnt_fld_rename"));
                }
                self.alter(|c| {
                    if let Some(r) = c.relations.get_mut(table) {
                        let r = Arc::make_mut(r);
                        r.fields.iter_mut().filter(|f| f.name == n).for_each(|f| f.name = to.clone());
                        for k in &mut r.constraints {
                            if let ConType::NotNull { col } = &mut k.kind {
                                if col == n {
                                    *col = to.clone();
                                }
                            }
                        }
                    }
                    for i in c.indexes.values_mut().filter(|i| i.table == table) {
                        Arc::make_mut(i).cols.iter_mut().filter(|c| *c == n).for_each(|c| *c = to.clone());
                    }
                    Ok(())
                })
            }
            AlterCol::Position(p) => self.update_rel(table, |r| {
                if let Some(i) = r.fields.iter().position(|f| f.name == n) {
                    let f = r.fields.remove(i);
                    let k = (*p).max(1) as usize - 1;
                    r.fields.insert(k.min(r.fields.len()), f);
                }
                Ok(())
            }),
            AlterCol::Computed(t, e) => {
                if f.computed.is_none() {
                    return Err(gds("dyn_cannot_addrem_computed").s(n));
                }
                let mut comp = self.comp("");
                let mut other = rel.clone();
                other.fields.retain(|f| f.name != n);
                let slot = comp.slot();
                let (_, d) = comp.isolated(&Arc::new(other), slot, |c| c.scalar(&e.node))?;
                let d = match t {
                    Some(t) => self.comp("").type_desc(t)?.0,
                    None => d.null_if(true),
                };
                set(&|f| {
                    f.computed = Some(e.text.clone());
                    f.desc = d;
                })
            }
            AlterCol::Restart(_) | AlterCol::Increment(_) | AlterCol::IdentityKind(_) | AlterCol::DropIdentity => {
                let i = f.identity.clone().ok_or_else(|| gds("dyn_column_does_not_exist").s(n).s(table))?;
                let g = self.cat().generators.get(&i.generator).cloned().ok_or_else(|| gds("gennotdef").s(&i.generator))?;
                match x {
                    AlterCol::Restart(v) => {
                        self.a.db.gen_set(g.id, v.unwrap_or(g.initial) - g.increment);
                        Ok(())
                    }
                    AlterCol::Increment(k) => self.alter(|c| {
                        if let Some(g) = c.generators.get_mut(&i.generator) {
                            Arc::make_mut(g).increment = *k;
                        }
                        Ok(())
                    }),
                    AlterCol::IdentityKind(a) => set(&|f| {
                        if let Some(i) = &mut f.identity {
                            i.always = *a;
                        }
                    }),
                    _ => {
                        set(&|f| f.identity = None)?;
                        self.drop_gen(&i.generator)
                    }
                }
            }
        }
    }
    /// Converte os valores gravados de uma coluna.
    fn convert(&self, table: &str, id: usize, from: &Desc, to: &Desc) -> Res<()> {
        let rel = self.cat().relations[table].clone();
        if self.a.table_len(&rel) == 0 || from == to {
            return Ok(());
        }
        let s = self.a.sess();
        self.a.rewrite(self.c, &rel, |mut v| {
            if let Some(x) = v.get_mut(id) {
                let y = std::mem::take(x);
                let y = if from.is_text() && to.is_text() && from.cs != to.cs { recode(y, from.cs, to.cs)? } else { y };
                *x = cast(&y, to, &s)?;
            }
            Ok(v)
        })
    }

    fn alter_domain(&self, n: &str, op: &DomOp) -> Res<()> {
        let d = self.cat().domains.get(n).cloned().ok_or_else(|| gds("dyn_domain_not_found"))?;
        self.can_alter(&d.owner, ObjKind::Domain)?;
        let set = |f: &dyn Fn(&mut Domain)| {
            self.alter(|c| {
                if let Some(d) = c.domains.get_mut(n) {
                    f(Arc::make_mut(d));
                }
                Ok(())
            })
        };
        let users: Vec<(String, usize, String)> = self.cat().relations.values().flat_map(|r| r.fields.iter().filter(|f| f.domain.as_deref() == Some(n)).map(|f| (r.name.clone(), f.id, f.name.clone()))).collect();
        match op {
            DomOp::Type(t) => {
                let (to, _, _) = self.comp("").type_desc(t)?;
                can_convert(n, &d.desc, &to)?;
                set(&|d| d.desc = to)?;
                for (t, id, f) in users {
                    self.update_rel(&t, |r| {
                        r.fields.iter_mut().filter(|x| x.id == id).for_each(|x| x.desc = to);
                        Ok(())
                    })?;
                    if !self.cat().relations[&t].is_view() {
                        self.convert(&t, id, &d.desc, &to)?;
                        self.rebuild(&t, &f)?;
                    }
                }
                Ok(())
            }
            DomOp::Default(e) => set(&|d| d.default = e.as_ref().map(|e| e.text.clone())),
            DomOp::Check(e) => {
                set(&|d| d.check = e.as_ref().map(|e| e.text.clone()))?;
                self.comp("").domain_check(n).map(|_| ())
            }
            DomOp::NotNull(b) => {
                if *b {
                    for (t, id, f) in &users {
                        let rel = self.cat().relations[t].clone();
                        if !rel.is_view() && self.a.table_len(&rel) > 0 {
                            self.a.rewrite(self.c, &rel, |v| if v.get(*id).is_none_or(Value::is_null) { Err(gds("cannot_make_not_null").s(f).s(t)) } else { Ok(v) })?;
                        }
                    }
                }
                for (t, id, _) in users {
                    self.update_rel(&t, |r| {
                        r.fields.iter_mut().filter(|x| x.id == id).for_each(|x| x.not_null = *b);
                        Ok(())
                    })?;
                }
                set(&|d| d.not_null = *b)
            }
            DomOp::Rename(to) => {
                if self.cat().domains.contains_key(to) {
                    return Err(gds("dyn_domain_name_exists").s(n).s(to));
                }
                self.alter(|c| {
                    if let Some(d) = c.domains.remove(n) {
                        let mut d = (*d).clone();
                        d.name = to.clone();
                        c.domains.insert(to.clone(), Arc::new(d));
                    }
                    for r in c.relations.values_mut() {
                        if r.fields.iter().any(|f| f.domain.as_deref() == Some(n)) {
                            Arc::make_mut(r).fields.iter_mut().filter(|f| f.domain.as_deref() == Some(n)).for_each(|f| f.domain = Some(to.clone()));
                        }
                    }
                    Ok(())
                })
            }
        }
    }

    // ------------------------------------------------------------ visões, rotinas, pacotes

    fn view(&self, mode: Mode, name: &str, names: &[String], q: &Src<Query>, check: bool) -> Res<()> {
        let old = self.cat().relations.get(name).cloned();
        match (mode, &old) {
            (Mode::Create, Some(_)) => return Err(gds("dyn_dup_table").s(name)),
            (Mode::Alter, None) => return Err(gds("dyn_view_not_found").s(name)),
            (_, Some(o)) => {
                if !o.is_view() {
                    return Err(gds("dyn_view_not_found").s(name));
                }
                self.can_alter(&o.owner, ObjKind::View)?;
                if mode == Mode::Recreate {
                    self.drop_rel(name, true)?;
                }
            }
            _ => self.can_create(ObjKind::View, "VIEW")?,
        }
        let mut c = self.comp(&q.text);
        let s = c.query(&q.node)?;
        if !names.is_empty() && names.len() != s.cols.len() {
            return Err(dsql(-607).gds("dsql_command_err").gds("num_field_err"));
        }
        if check && s.target.is_none() {
            return Err(dsql(-607).gds("dsql_command_err").gds("subquery_err"));
        }
        let mut fields: Vec<Field> = vec![];
        for (i, o) in s.cols.iter().enumerate() {
            let n = names.get(i).unwrap_or(&o.alias).clone();
            if n.is_empty() || names.is_empty() && o.alias == o.name && o.relation.is_empty() && !matches!(s.outs[i], Expr::Field(..)) {
                return Err(dsql(-607).gds("dsql_command_err").gds("specify_field_err"));
            }
            if fields.iter().any(|f| f.name == n) {
                return Err(dup("RDB$INDEX_15", "RDB$RELATION_FIELDS", &[("RDB$FIELD_NAME", &n), ("RDB$RELATION_NAME", name)]));
            }
            let base = self.cat().relations.get(&o.relation).and_then(|r| r.field(&o.name)).cloned();
            fields.push(Field {
                name: n, id: i, desc: o.desc.null_if(true), domain: base.and_then(|b| b.domain), not_null: false, default: None, computed: None, identity: None, retyped: false,
                comment: None, collate: None,
            });
        }
        let next_field = fields.len();
        self.alter(|c| {
            let old = old.filter(|_| mode != Mode::Recreate);
            let id = old.as_ref().map_or_else(|| c.new_id(), |o| o.id);
            let trig = if check { (c.count("CHECK_"), c.count("CHECK_")).0 } else { 0 };
            let r = Relation {
                id, name: name.into(), kind: RelKind::View, fields, next_field, constraints: vec![], view: Some(ViewDef { text: q.text.clone(), check, trig, cols: names.to_vec() }),
                owner: old.as_ref().map_or(self.a.user.clone(), |o| o.owner.clone()), definer: None, file: None, comment: old.and_then(|o| o.comment.clone()),
            };
            c.relations.insert(name.into(), Arc::new(r));
            Ok(())
        })
    }

    fn routine(&self, mode: Mode, def: &Src<RoutineDef>, func: bool) -> Res<()> {
        let d = &def.node;
        let cat = self.cat();
        let m = if func { &cat.functions } else { &cat.procedures };
        let kind = if func { ObjKind::Function } else { ObjKind::Procedure };
        let old = m.get(&d.name).cloned();
        match (mode, &old) {
            (Mode::Create, Some(_)) => return Err(gds(if func { "dyn_dup_function" } else { "dyn_dup_procedure" }).s(&d.name)),
            (Mode::Alter, None) => return Err(gds(if func { "dyn_func_not_found" } else { "dyn_proc_not_found" }).s(&d.name)),
            (Mode::Recreate, Some(_)) => self.drop(kind, &d.name)?,
            (_, Some(o)) => self.can_alter(&o.owner, kind)?,
            _ => self.can_create(kind, if func { "FUNCTION" } else { "PROCEDURE" })?,
        }
        if !func && cat.relations.contains_key(&d.name) {
            return Err(gds("dyn_dup_table").s(&d.name));
        }
        let old = old.filter(|_| mode != Mode::Recreate);
        let r = Routine { id: old.as_ref().map_or(0, |o| o.id), comment: old.as_ref().and_then(|o| o.comment.clone()), ..self.stored_routine(def, func, old.as_ref().map(|o| o.owner.clone()))? };
        self.put_routine(d.name.clone(), r)?;
        let u = self.a.compile_stored(kind, &d.name)?;
        if !func && u.suspends {
            self.alter(|c| {
                if let Some(r) = c.procedures.get_mut(&d.name) {
                    Arc::make_mut(r).selectable = true;
                }
                Ok(())
            })?;
        }
        Ok(())
    }
    /// Descrição de uma rotina, ainda sem compilar o corpo.
    pub fn stored_routine(&self, def: &Src<RoutineDef>, func: bool, owner: Option<String>) -> Res<Routine> {
        let d = &def.node;
        let c = self.comp(&def.text);
        let sig = psql::sig_of(&c, d)?;
        // body_pos é relativo ao comando inteiro; o texto guardado começa no nome.
        let body_pos = body_offset(&def.text);
        let (line, col) = self.place(def.start);
        Ok(Routine {
            id: 0, name: d.name.clone(), package: None, func, text: def.text.clone(), body_pos, line, col, ins: sig.ins, outs: sig.outs, ret: sig.ret,
            deterministic: d.deterministic, definer: d.definer, owner: owner.unwrap_or_else(|| self.a.user.clone()), selectable: false, private: false, comment: None,
        })
    }
    pub fn put_routine(&self, key: String, mut r: Routine) -> Res<()> {
        self.alter(|c| {
            if r.id == 0 {
                r.id = c.new_id();
            }
            let m = if r.func { &mut c.functions } else { &mut c.procedures };
            m.insert(key, Arc::new(r));
            Ok(())
        })
    }

    pub fn package(&self, mode: Mode, name: &str, definer: Option<bool>, items: &[RoutineDef], src: &str) -> Res<()> {
        let old = self.cat().packages.get(name).cloned();
        match (mode, &old) {
            (Mode::Create, Some(_)) => return Err(dup("RDB$INDEX_47", "RDB$PACKAGES", &[("RDB$PACKAGE_NAME", name)])),
            (Mode::Alter, None) => return Err(gds("dyn_package_not_found").s(name)),
            (_, Some(o)) => self.can_alter(&o.owner, ObjKind::Package)?,
            _ => self.can_create(ObjKind::Package, "PACKAGE")?,
        }
        self.clear_package(name)?;
        let owner = old.as_ref().map_or(self.a.user.clone(), |o| o.owner.clone());
        self.alter(|c| {
            c.packages.insert(name.into(), Arc::new(Package { name: name.into(), header: src.into(), body: None, owner: owner.clone(), definer, comment: old.and_then(|o| o.comment.clone()) }));
            Ok(())
        })?;
        for d in items {
            let func = d.ret.is_some();
            let key = format!("{name}.{}", d.name);
            let cat = self.cat();
            if if func { cat.functions.contains_key(&key) } else { cat.procedures.contains_key(&key) } {
                return Err(gds("dyn_duplicate_package_item").s(if func { "FUNCTION" } else { "PROCEDURE" }).s(&d.name));
            }
            let sig = psql::sig_of(&self.comp(src), d)?;
            self.put_routine(key, self.item(name, d, sig, &owner, definer, false))?;
        }
        Ok(())
    }
    fn item(&self, pkg: &str, d: &RoutineDef, sig: Sig, owner: &str, definer: Option<bool>, private: bool) -> Routine {
        // Posição do item no comando que cria o pacote.
        let (line, col) = self.sql.find(&d.text).map_or((1, 1), |p| self.place(p));
        Routine {
            id: 0, name: d.name.clone(), package: Some(pkg.into()), func: d.ret.is_some(), text: d.text.clone(), body_pos: d.body_pos, line, col, ins: sig.ins, outs: sig.outs,
            ret: sig.ret, deterministic: d.deterministic, definer, owner: owner.into(), selectable: false, private, comment: None,
        }
    }
    fn clear_package(&self, name: &str) -> Res<()> {
        self.alter(|c| {
            c.procedures.retain(|_, r| r.package.as_deref() != Some(name));
            c.functions.retain(|_, r| r.package.as_deref() != Some(name));
            Ok(())
        })
    }
    /// Sem `check`, os corpos não são compilados: na restauração, podem citar o que ainda não existe.
    pub fn package_body(&self, mode: Mode, name: &str, items: &[RoutineDef], src: &str, check: bool) -> Res<()> {
        let p = self.cat().packages.get(name).cloned().ok_or_else(|| gds("dyn_package_not_found").s(name))?;
        self.can_alter(&p.owner, ObjKind::Package)?;
        if mode == Mode::Create && p.body.is_some() {
            return Err(gds("dyn_package_body_exists").s(name));
        }
        // Volta à declaração do cabeçalho e aplica o corpo sobre ela.
        let head = crate::parser_ddl::parse_package_items(&p.header, false)?;
        self.package(Mode::Alter, name, p.definer, &head, &p.header)?;
        let mut keys = vec![];
        for d in items {
            let func = d.ret.is_some();
            let key = format!("{name}.{}", d.name);
            let cat = self.cat();
            let decl = if func { cat.functions.get(&key) } else { cat.procedures.get(&key) }.cloned();
            let mut sig = psql::sig_of(&self.comp(src), d)?;
            if let Some(h) = &decl {
                let same = |a: &[Param], b: &[Param]| a.len() == b.len() && a.iter().zip(b).all(|(x, y)| x.name == y.name && x.desc == y.desc);
                if !same(&h.ins, &sig.ins) || !same(&h.outs, &sig.outs) {
                    return Err(gds(if func { "dyn_funcsignat_package" } else { "dyn_procsignat_package" }).s(&d.name).s(name));
                }
                for (a, b) in sig.ins.iter_mut().zip(&h.ins) {
                    a.default = b.default.clone();
                }
            }
            let mut r = self.item(name, d, sig, &p.owner, p.definer, decl.as_ref().is_none_or(|h| h.private));
            r.id = decl.map_or(0, |h| h.id);
            // Só uma implementação conta; a declaração antecipada apenas reserva o nome.
            self.put_routine(key.clone(), r)?;
            if d.body.is_some() {
                keys.push((key, func));
            }
        }
        for h in &head {
            let func = h.ret.is_some();
            if !keys.contains(&(format!("{name}.{}", h.name), func)) {
                return Err(gds(if func { "dyn_funcnotdef_package" } else { "dyn_procnotdef_package" }).s(&h.name).s(name));
            }
        }
        for (k, func) in keys.into_iter().filter(|_| check) {
            let u = self.a.compile_stored(if func { ObjKind::Function } else { ObjKind::Procedure }, &k)?;
            if u.suspends {
                self.alter(|c| {
                    if let Some(r) = c.procedures.get_mut(&k) {
                        Arc::make_mut(r).selectable = true;
                    }
                    Ok(())
                })?;
            }
        }
        self.alter(|c| {
            if let Some(p) = c.packages.get_mut(name) {
                Arc::make_mut(p).body = Some(src.into());
            }
            Ok(())
        })
    }

    // ------------------------------------------------------------ exclusão

    fn drop_gen(&self, n: &str) -> Res<()> {
        let id = self.alter(|c| Ok(c.generators.remove(n).map(|g| g.id)))?;
        if let Some(id) = id {
            self.c.tx.effect(DdlEffect::DroppedGen(id));
        }
        Ok(())
    }
    fn drop_rel(&self, n: &str, view: bool) -> Res<()> {
        let cat = self.cat();
        let r = cat.relations.get(n).cloned().filter(|r| r.is_view() == view).ok_or_else(|| {
            dsql(-607).gds("dsql_command_err").gds(if view { "dsql_view_not_found" } else { "dsql_table_not_found" }).s(n)
        })?;
        self.can_alter(&r.owner, if view { ObjKind::View } else { ObjKind::Table })?;
        let trigs: Vec<String> = cat.triggers.values().filter(|t| t.table.as_deref() == Some(n)).map(|t| t.name.clone()).collect();
        let mut skip: Vec<&str> = trigs.iter().map(|t| t.as_str()).collect();
        let own: Vec<String> = r.fields.iter().map(|f| sys::implicit(r.id, f.id)).collect();
        skip.extend(own.iter().map(|s| s.as_str()));
        self.no_deps(n, if view { "view_name" } else { "table_name" }, None, &skip)?;
        if cat.referencing(n).iter().any(|(c, _)| c.name != n) {
            return Err(gds("integ_fail").n(1).gds("primary_key_ref"));
        }
        for f in &r.fields {
            if let Some(i) = &f.identity {
                self.drop_gen(&i.generator)?;
            }
        }
        self.alter(|c| {
            c.relations.remove(n);
            c.indexes.retain(|_, i| i.table != n);
            c.triggers.retain(|_, t| t.table.as_deref() != Some(n));
            c.grants.retain(|g| !(g.object == n && matches!(g.kind, ObjKind::Table | ObjKind::View)));
            Ok(())
        })?;
        if r.kind == RelKind::Table {
            self.c.tx.effect(DdlEffect::DroppedTable(r.id));
        }
        self.a.gtt.borrow_mut().retain(|k, _| k.1 != r.id);
        Ok(())
    }
    fn drop(&self, k: ObjKind, n: &str) -> Res<()> {
        let cat = self.cat();
        let a = self.a;
        match k {
            ObjKind::Table => self.drop_rel(n, false),
            ObjKind::View => self.drop_rel(n, true),
            ObjKind::Trigger => {
                let t = cat.triggers.get(n).ok_or_else(|| gds("dyn_trig_not_found").s(n))?;
                self.can_alter(&t.owner, ObjKind::Table)?;
                self.alter(|c| {
                    c.triggers.remove(n);
                    Ok(())
                })
            }
            ObjKind::Procedure | ObjKind::Function => {
                let func = k == ObjKind::Function;
                let r = if func { cat.functions.get(n) } else { cat.procedures.get(n) };
                let r = r.ok_or_else(|| gds(if func { "dyn_func_not_found" } else { "dyn_proc_not_found" }).s(n))?;
                self.can_alter(&r.owner, k)?;
                self.no_deps(n, if func { "udf_name" } else { "proc_name" }, None, &[])?;
                self.alter(|c| {
                    if func { c.functions.remove(n) } else { c.procedures.remove(n) };
                    c.grants.retain(|g| !(g.object == n && g.kind == k));
                    Ok(())
                })
            }
            ObjKind::Package => {
                let p = cat.packages.get(n).ok_or_else(|| gds("dyn_package_not_found").s(n))?;
                self.can_alter(&p.owner, k)?;
                self.no_deps(n, "package_name", None, &[])?;
                self.clear_package(n)?;
                self.alter(|c| {
                    c.packages.remove(n);
                    c.grants.retain(|g| !(g.object == n && g.kind == k));
                    Ok(())
                })
            }
            ObjKind::Generator => {
                let g = cat.generators.get(n).ok_or_else(|| gds("gennotdef").s(n))?;
                self.can_alter(&g.owner, k)?;
                if g.system {
                    return Err(gds("dyn_cant_modify_sysobj").s("generator").s(n));
                }
                self.no_deps(n, "generator_name", None, &[])?;
                self.drop_gen(n)
            }
            ObjKind::Exception => {
                let x = cat.exceptions.get(n).ok_or_else(|| gds("dyn_exception_not_found"))?;
                self.can_alter(&x.owner, k)?;
                self.no_deps(n, "exception_name", None, &[])?;
                self.alter(|c| {
                    c.exceptions.remove(n);
                    Ok(())
                })
            }
            ObjKind::Domain => {
                let d = cat.domains.get(n).ok_or_else(|| gds("dyn_domain_not_found"))?;
                self.can_alter(&d.owner, k)?;
                let uses = |p: &Param| p.domain.as_deref() == Some(n) || matches!(&p.like, Like::Domain(d) if d == n);
                for r in cat.relations.values() {
                    if let Some(f) = r.fields.iter().find(|f| f.domain.as_deref() == Some(n)) {
                        return Err(gds("random").s(format!("Domain {n} is used in table {} (local name {}) and cannot be dropped", r.name, f.name)));
                    }
                }
                for (what, r) in cat.procedures.values().map(|r| ("procedure", r)).chain(cat.functions.values().map(|r| ("function", r))) {
                    if let Some(p) = r.ins.iter().chain(&r.outs).chain(&r.ret).find(|p| uses(p)) {
                        return Err(gds("random").s(format!("Domain {n} is used in {what} {} (parameter name {}) and cannot be dropped", r.name, p.name)));
                    }
                }
                self.alter(|c| {
                    c.domains.remove(n);
                    Ok(())
                })
            }
            ObjKind::Role => {
                let r = cat.roles.get(n).ok_or_else(|| gds("dyn_role_not_found").s(n))?;
                if n == "RDB$ADMIN" {
                    return Err(gds("dyn_cant_modify_sysobj").s("role").s(n));
                }
                self.can_alter(&r.owner, k)?;
                self.alter(|c| {
                    c.roles.remove(n);
                    c.grants.retain(|g| !(g.object == n && g.privilege == 'M' || g.grantee == n && g.grantee_kind == ObjKind::Role));
                    Ok(())
                })
            }
            ObjKind::User => {
                if !a.is_server_admin() {
                    return Err(self.no_user_admin("delete", "DELETE"));
                }
                a.sec.remove(n)
            }
            ObjKind::Index => {
                let i = self.index(n)?;
                if let Some(r) = cat.relations.get(&i.table) {
                    self.can_alter(&r.owner, ObjKind::Table)?;
                }
                if cat.constraint_of_index(n).is_some() {
                    return Err(gds("integ_fail").n(1).gds("integ_index_del"));
                }
                self.unbuild(&i)?;
                self.alter(|c| {
                    c.indexes.remove(n);
                    Ok(())
                })
            }
            ObjKind::Collation => {
                let c = cat.collations.get(n).ok_or_else(|| gds("dyn_collation_not_found").s(n))?;
                for r in cat.relations.values() {
                    if let Some(f) = r.fields.iter().find(|f| f.desc.coll.id == c.coll.id && f.desc.cs == c.cs) {
                        return Err(gds("dyn_coll_used_table").s(n).s(&r.name).s(&f.name));
                    }
                }
                self.alter(|c| {
                    c.collations.remove(n);
                    Ok(())
                })
            }
            _ => Err(gds("dyn_filter_not_found").s(n)),
        }
    }

    // ------------------------------------------------------------ privilégios e comentários

    fn owner_of(&self, k: ObjKind, n: &str) -> Res<String> {
        let c = self.cat();
        match k {
            ObjKind::Table | ObjKind::View => c.relations.get(n).map(|r| r.owner.clone()).ok_or_else(|| gds("dyn_rel_not_exist").s(n)),
            ObjKind::Procedure => c.procedures.get(n).map(|r| r.owner.clone()).ok_or_else(|| gds("dyn_proc_not_exist").s(n)),
            ObjKind::Function => c.functions.get(n).map(|r| r.owner.clone()).ok_or_else(|| gds("dyn_func_not_exist").s(n)),
            ObjKind::Package => c.packages.get(n).map(|r| r.owner.clone()).ok_or_else(|| gds("dyn_pack_not_exist").s(n)),
            ObjKind::Generator => c.generators.get(n).map(|r| r.owner.clone()).ok_or_else(|| gds("dyn_gen_not_exist").s(n)),
            ObjKind::Exception => c.exceptions.get(n).map(|r| r.owner.clone()).ok_or_else(|| gds("dyn_exc_not_exist").s(n)),
            _ => Ok(c.owner.clone()),
        }
    }
    /// Expande a instrução em privilégios individuais.
    fn grants(&self, g: &GrantDef) -> Res<Vec<Grant>> {
        let a = self.a;
        let cat = self.cat();
        let grantor = g.grantor.clone().unwrap_or_else(|| a.user.clone());
        if g.grantor.is_some() && !a.is_admin() {
            return Err(gds("dyn_locksmith_use_granted").s("SYSDBA"));
        }
        let mut out = vec![];
        for (k, who) in &g.grantees {
            let gk = match k {
                ObjKind::PublicOrUser if who != "PUBLIC" && cat.roles.contains_key(who) => ObjKind::Role,
                ObjKind::PublicOrUser => ObjKind::User,
                k => *k,
            };
            for (p, cols) in &g.privs {
                let base = Grant { grantee: who.clone(), grantee_kind: gk, privilege: *p, object: g.object.clone(), kind: g.kind, field: None, option: g.option, grantor: grantor.clone() };
                if *p == 'M' {
                    let role = cols[0].clone();
                    let r = cat.roles.get(&role).ok_or_else(|| gds("dyn_role_does_not_exist").s(&role))?;
                    let admin = cat.grants.iter().any(|x| x.privilege == 'M' && x.object == role && x.grantee == a.user && x.option);
                    if !a.is_admin() && r.owner != a.user && !admin {
                        return Err(gds("dyn_no_grant_admin_opt").s(&a.user).s(&role));
                    }
                    if gk == ObjKind::Role && *who == role {
                        return Err(gds("dyn_cyclic_role").s(&role).s(who));
                    }
                    out.push(Grant { object: role, kind: ObjKind::Role, field: cols.get(1).cloned(), ..base });
                    continue;
                }
                if !g.object.is_empty() {
                    let owner = self.owner_of(g.kind, &g.object)?;
                    let opt = cat.grants.iter().any(|x| x.privilege == *p && x.object == g.object && x.grantee == a.user && x.option);
                    if !a.is_admin() && owner != a.user && cat.owner != a.user && !opt {
                        let (w, on) = (priv_name(*p), if matches!(g.kind, ObjKind::Table | ObjKind::View) { "table/view" } else { "object" });
                        return Err(gds("random").s(format!("no {w} privilege with grant option on {on} {}", g.object)));
                    }
                } else if !a.is_admin() && cat.owner != a.user {
                    return Err(gds("adm_task_denied"));
                }
                if cols.is_empty() {
                    out.push(base);
                } else {
                    for c in cols {
                        if cat.relations.get(&g.object).is_some_and(|r| r.field(c).is_none()) {
                            return Err(gds("dyn_column_does_not_exist").s(c).s(&g.object));
                        }
                        out.push(Grant { field: Some(c.clone()), ..base.clone() });
                    }
                }
            }
        }
        Ok(out)
    }
    fn grant(&self, g: &GrantDef) -> Res<()> {
        let v = self.grants(g)?;
        self.alter(|c| {
            for g in v {
                match c.grants.iter_mut().find(|x| same_grant(x, &g)) {
                    Some(x) => {
                        x.option |= g.option;
                        x.field = g.field.or(x.field.take());
                    }
                    None => c.grants.push(g),
                }
            }
            Ok(())
        })
    }
    fn revoke(&self, g: &GrantDef) -> Res<()> {
        let mut plain = g.clone();
        plain.option = false;
        let v = self.grants(&plain)?;
        self.alter(|c| {
            for x in v {
                if g.option {
                    c.grants.iter_mut().filter(|y| same_grant(y, &x)).for_each(|y| y.option = false);
                } else if x.privilege == 'M' && x.field.is_some() {
                    // REVOKE DEFAULT só tira a condição de papel padrão.
                    c.grants.iter_mut().filter(|y| same_grant(y, &x)).for_each(|y| y.field = None);
                } else {
                    c.grants.retain(|y| !same_grant(y, &x));
                }
            }
            Ok(())
        })
    }

    fn comment(&self, k: ObjKind, n: &str, sub: Option<&str>, t: Option<String>) -> Res<()> {
        let nf = || match (k, sub) {
            (ObjKind::Procedure, Some(p)) => gds("dyn_proc_param_not_found").s(p).s(n),
            (ObjKind::Function, Some(p)) => gds("dyn_func_param_not_found").s(p).s(n),
            (_, Some(s)) => gds("dyn_column_does_not_exist").s(s).s(n),
            (ObjKind::Table, _) => gds("dyn_table_not_found").s(n),
            (ObjKind::View, _) => gds("dyn_view_not_found").s(n),
            (ObjKind::Procedure, _) => gds("dyn_proc_not_found").s(n),
            (ObjKind::Function, _) => gds("dyn_func_not_found").s(n),
            (ObjKind::Trigger, _) => gds("dyn_trig_not_found").s(n),
            (ObjKind::Package, _) => gds("dyn_package_not_found").s(n),
            (ObjKind::Generator, _) => gds("dyn_gen_not_found").s(n),
            (ObjKind::Role, _) => gds("dyn_role_not_found").s(n),
            (ObjKind::Exception, _) => gds("dyn_exception_not_found"),
            (ObjKind::Domain, _) => gds("dyn_domain_not_found"),
            (ObjKind::Index, _) => gds("dyn_index_not_found"),
            _ => gds("dyn_column_does_not_exist").s(n).s(n),
        };
        self.alter(|c| {
            macro_rules! set {
                ($m:ident) => {
                    Arc::make_mut(c.$m.get_mut(n).ok_or_else(nf)?).comment = t
                };
            }
            match (k, sub) {
                (ObjKind::Database, _) => c.comment = t,
                (ObjKind::Table, Some(s)) if c.relations.contains_key(n) => {
                    let r = Arc::make_mut(c.relations.get_mut(n).ok_or_else(nf)?);
                    r.fields.iter_mut().find(|f| f.name == s).ok_or_else(nf)?.comment = t;
                }
                (ObjKind::Table | ObjKind::Procedure | ObjKind::Function, Some(s)) => {
                    let r = if c.procedures.contains_key(n) { c.procedures.get_mut(n) } else { c.functions.get_mut(n) };
                    let r = Arc::make_mut(r.ok_or_else(nf)?);
                    r.ins.iter_mut().chain(&mut r.outs).find(|p| p.name == s).ok_or_else(nf)?.comment = t;
                }
                (ObjKind::Table | ObjKind::View, _) => set!(relations),
                (ObjKind::Procedure, _) => set!(procedures),
                (ObjKind::Function, _) => set!(functions),
                (ObjKind::Trigger, _) => set!(triggers),
                (ObjKind::Package, _) => set!(packages),
                (ObjKind::Generator, _) => set!(generators),
                (ObjKind::Exception, _) => set!(exceptions),
                (ObjKind::Domain, _) => set!(domains),
                (ObjKind::Index, _) => set!(indexes),
                (ObjKind::Role, _) => c.roles.get_mut(n).ok_or_else(nf)?.comment = t,
                (ObjKind::User, _) => self.a.sec.comment(n, t)?,
                _ => {}
            }
            Ok(())
        })
    }
}

fn same_grant(a: &Grant, b: &Grant) -> bool {
    let k = |k: ObjKind| if k == ObjKind::View { ObjKind::Table } else { k };
    a.grantee == b.grantee && a.grantee_kind == b.grantee_kind && a.privilege == b.privilege && a.object == b.object && k(a.kind) == k(b.kind) && (a.field == b.field || a.privilege == 'M')
}

/// Nome repetido em uma tabela de sistema.
fn dup(index: &str, table: &str, key: &[(&str, &str)]) -> Error {
    let k: Vec<String> = key.iter().map(|(c, v)| format!("\"{c}\" = '{v}'")).collect();
    gds("unique_key_violation").s(index).s(table).gds("idx_key_value").s(format!("({})", k.join(", ")))
}

/// Posição do corpo, depois do `AS` do cabeçalho.
fn body_offset(text: &str) -> usize {
    crate::parser_ddl::parse_routine(text, false).or_else(|_| crate::parser_ddl::parse_routine(text, true)).map_or(0, |d| d.body_pos)
}

/// Regras do Firebird para ALTER ... TYPE: só conversões que não perdem dados.
fn can_convert(n: &str, from: &Desc, to: &Desc) -> Res<()> {
    if from.is_array() || to.is_array() || from.is_blob() != to.is_blob() || from.is_blob() && from.ty != to.ty {
        return Err(gds("dyn_dtype_invalid").s(n));
    }
    if from.is_text() && !to.is_text() {
        return Err(gds("dyn_dtype_conv_invalid").s(n));
    }
    if to.is_text() && to.text_len() < from.text_len() {
        return Err(gds("dyn_char_fld_too_small").s(n).n(from.text_len() as i32));
    }
    if from.is_exact() && to.is_exact() {
        let digits = |d: &Desc| match d.ty {
            Ty::Short => 4,
            Ty::Long => 9,
            Ty::Int64 => 18,
            _ => 38,
        } + d.scale as i32;
        if digits(to) < digits(from) {
            if from.scale == 0 && to.scale == 0 {
                return Err(gds("dyn_invalid_dtype_conversion").s(n).s(from.name()).s(to.name()));
            }
            return Err(gds("dyn_precision_too_small").s(n).n(from.precision as i32));
        }
        if to.scale > from.scale {
            return Err(gds("dyn_scale_too_big").s(n).n(-from.scale as i32));
        }
    } else if !to.is_text() && (from.is_num() != to.is_num() || from.is_dt() != to.is_dt() || (from.ty == Ty::Bool) != (to.ty == Ty::Bool)) {
        return Err(gds("dyn_invalid_dtype_conversion").s(n).s(from.name()).s(to.name()));
    }
    Ok(())
}
