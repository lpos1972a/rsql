//! Mapeamento de usuários: troca a identidade de quem se conecta por outro usuário ou papel.
//!
//! Há mapeamentos do banco (`CREATE MAPPING`) e do servidor (`CREATE GLOBAL MAPPING`). Os do
//! servidor só valem para o que os do banco não decidiram.

use crate::error::*;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

pub type Mappings = BTreeMap<String, Mapping>;

/// Nome do mapeamento de `ALTER ROLE RDB$ADMIN SET AUTO ADMIN MAPPING`.
pub const AUTO_ADMIN: &str = "AutoAdminImplementationMapping";

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Mapping {
    /// `P` plugin, `S` plugin em todo o servidor, `M` outro mapeamento, `*` qualquer origem.
    pub using: char,
    /// Sem nome, qualquer plugin.
    pub plugin: Option<String>,
    /// Banco de segurança de onde veio o usuário.
    pub db: Option<String>,
    pub from_type: String,
    /// `*` aceita qualquer nome.
    pub from: String,
    pub to_role: bool,
    /// Sem nome, o mesmo de quem se conecta.
    pub to: Option<String>,
    #[serde(default)]
    pub comment: Option<String>,
}

impl Mapping {
    /// Mapeamento de administradores do Windows. É aceito e listado, mas não há como usá-lo aqui.
    pub fn auto_admin() -> Mapping {
        Mapping {
            using: 'P', plugin: Some("Win_Sspi".into()), db: None, from_type: "Predefined_Group".into(), from: "DOMAIN_ANY_RID_ADMINS".into(),
            to_role: true, to: Some("RDB$ADMIN".into()), comment: None,
        }
    }
    fn applies(&self, plugin: &str, user: &str, own_db: &dyn Fn(&str) -> bool) -> bool {
        // `S` e `M` tratam de quem já foi autenticado em outro lugar, o que não acontece aqui.
        matches!(self.using, 'P' | '*')
            && self.plugin.as_ref().is_none_or(|p| p.eq_ignore_ascii_case(plugin))
            && self.db.as_ref().is_none_or(|d| own_db(d))
            && self.from_type.eq_ignore_ascii_case("USER")
            && (self.from == "*" || self.from.to_uppercase() == user.to_uppercase())
    }
}

/// Usuário e papel que resultaram dos mapeamentos.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Mapped {
    pub user: Option<String>,
    pub role: Option<String>,
}
impl Mapped {
    /// Completa com o que `other` decidiu.
    pub fn or(self, other: Mapped) -> Mapped {
        Mapped { user: self.user.or(other.user), role: self.role.or(other.role) }
    }
}

/// Aplica os mapeamentos a um usuário autenticado. Dois resultados diferentes são um erro,
/// mesmo que um deles venha de uma regra mais específica.
pub fn resolve(maps: &Mappings, plugin: &str, user: &str, own_db: &dyn Fn(&str) -> bool) -> Res<Mapped> {
    let mut r = Mapped::default();
    for m in maps.values().filter(|m| m.applies(plugin, user, own_db)) {
        let to = m.to.clone().unwrap_or_else(|| user.into());
        let slot = if m.to_role { &mut r.role } else { &mut r.user };
        if slot.as_ref().is_some_and(|x| x.to_uppercase() != to.to_uppercase()) {
            return Err(gds("map_multi").s(user));
        }
        *slot = Some(to);
    }
    Ok(r)
}

/// CREATE, ALTER e CREATE OR ALTER.
pub fn put(maps: &mut Mappings, mode: crate::ast::Mode, name: &str, def: &Mapping) -> Res<()> {
    use crate::ast::Mode;
    match (mode, maps.get(name)) {
        (Mode::Create, Some(_)) => return Err(gds("map_already_exists").s(name)),
        (Mode::Alter, None) => return Err(gds("map_not_exists").s(name)),
        _ => {}
    }
    let comment = maps.get(name).and_then(|m| m.comment.clone());
    maps.insert(name.into(), Mapping { comment, ..def.clone() });
    Ok(())
}
pub fn remove(maps: &mut Mappings, name: &str) -> Res<()> {
    maps.remove(name).map(|_| ()).ok_or_else(|| gds("map_not_exists").s(name))
}
pub fn comment(maps: &mut Mappings, name: &str, text: Option<String>) -> Res<()> {
    maps.get_mut(name).ok_or_else(|| gds("map_not_exists").s(name))?.comment = text;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn map(using: char, plugin: Option<&str>, from: &str, to_role: bool, to: Option<&str>) -> Mapping {
        Mapping { using, plugin: plugin.map(Into::into), db: None, from_type: "USER".into(), from: from.into(), to_role, to: to.map(Into::into), comment: None }
    }
    fn go(v: &[Mapping], user: &str) -> Res<Mapped> {
        let m = v.iter().enumerate().map(|(i, m)| (format!("M{i}"), m.clone())).collect();
        resolve(&m, "Srp256", user, &|d| d == "security.db")
    }

    #[test]
    fn regras_do_firebird() {
        let user = |u: &str| Mapped { user: Some(u.into()), role: None };
        let none = Mapped::default();
        assert_eq!(go(&[map('P', Some("SRP256"), "ANA", false, Some("CARLOS"))], "ANA").unwrap(), user("CARLOS"));
        assert_eq!(go(&[map('P', Some("SRP"), "ANA", false, Some("CARLOS"))], "ANA").unwrap(), none);
        assert_eq!(go(&[map('M', None, "ANA", false, Some("CARLOS"))], "ANA").unwrap(), none);
        assert_eq!(go(&[map('S', None, "ANA", false, Some("CARLOS"))], "ANA").unwrap(), none);
        assert_eq!(go(&[map('*', None, "ana", false, Some("CARLOS"))], "ANA").unwrap(), user("CARLOS"));
        assert_eq!(go(&[map('*', None, "*", false, None)], "BIA").unwrap(), user("BIA"));
        // Regra geral e específica: só vale se concordarem.
        assert!(go(&[map('*', None, "*", false, None), map('*', None, "ANA", false, Some("ZECA"))], "ANA").is_err_and(|e| e.is("map_multi")));
        assert_eq!(go(&[map('*', None, "*", true, Some("R1")), map('*', None, "ANA", true, Some("R1"))], "ANA").unwrap().role.as_deref(), Some("R1"));
        // O papel e o usuário são decididos em separado.
        let both = go(&[map('*', None, "ANA", false, Some("CARLOS")), map('*', None, "ANA", true, Some("R2"))], "ANA").unwrap();
        assert_eq!(both, Mapped { user: Some("CARLOS".into()), role: Some("R2".into()) });
        // De outro banco de segurança, não vale.
        let mut m = map('*', None, "ANA", false, Some("CARLOS"));
        m.db = Some("security.db".into());
        assert_eq!(go(&[m.clone()], "ANA").unwrap(), user("CARLOS"));
        m.db = Some("outro.fdb".into());
        assert_eq!(go(&[m], "ANA").unwrap(), none);
    }
}
