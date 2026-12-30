//! Metadados do banco. O catálogo é imutável e compartilhado; cada DDL produz uma nova cópia,
//! visível apenas para a transação que a criou até o commit.

use crate::ast::{ObjKind, RefAction, TrigEvents};
use crate::value::{Desc, Value};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::sync::Arc;

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq)]
pub struct Field {
    pub name: String,
    /// Posição do valor no registro armazenado; nunca é reutilizada.
    pub id: usize,
    pub desc: Desc,
    pub domain: Option<String>,
    pub not_null: bool,
    pub default: Option<String>,
    pub computed: Option<String>,
    pub identity: Option<Identity>,
    /// O tipo mudou depois de haver dados: converte na leitura.
    #[serde(default)]
    pub retyped: bool,
    #[serde(default)]
    pub comment: Option<String>,
    #[serde(default)]
    pub collate: Option<String>,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq)]
pub struct Identity {
    pub always: bool,
    pub generator: String,
}

#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub enum RelKind {
    Table,
    View,
    GttDelete,
    GttPreserve,
    /// Registros em um arquivo fora do banco.
    External,
    System,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq)]
pub enum ConType {
    Primary { index: String },
    Unique { index: String },
    Foreign {
        #[serde(default)]
        trig: u32,
        index: String, table: String, ref_index: String, on_update: RefAction, on_delete: RefAction },
    Check {
        text: String,
        /// Número do primeiro dos dois gatilhos CHECK_n.
        #[serde(default)]
        trig: u32,
    },
    NotNull { col: String },
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq)]
pub struct Constraint {
    pub name: String,
    pub kind: ConType,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq)]
pub struct Relation {
    pub id: u32,
    pub name: String,
    pub kind: RelKind,
    pub fields: Vec<Field>,
    pub next_field: usize,
    pub constraints: Vec<Constraint>,
    pub view: Option<ViewDef>,
    pub owner: String,
    pub definer: Option<bool>,
    #[serde(default)]
    pub comment: Option<String>,
    /// Arquivo de uma tabela externa.
    #[serde(default)]
    pub file: Option<String>,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq)]
pub struct ViewDef {
    pub text: String,
    pub check: bool,
    #[serde(default)]
    pub trig: u32,
    pub cols: Vec<String>,
}

impl Relation {
    pub fn field(&self, name: &str) -> Option<&Field> {
        self.fields.iter().find(|f| f.name == name)
    }
    pub fn primary(&self) -> Option<&str> {
        self.constraints.iter().find_map(|c| match &c.kind {
            ConType::Primary { index } => Some(index.as_str()),
            _ => None,
        })
    }
    pub fn is_view(&self) -> bool {
        self.kind == RelKind::View
    }
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq)]
pub struct Index {
    pub id: u32,
    pub name: String,
    pub table: String,
    pub cols: Vec<String>,
    pub expr: Option<String>,
    pub cond: Option<String>,
    pub unique: bool,
    pub desc: bool,
    pub active: bool,
    #[serde(default)]
    pub comment: Option<String>,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq)]
pub struct Domain {
    pub name: String,
    pub desc: Desc,
    pub not_null: bool,
    pub default: Option<String>,
    pub check: Option<String>,
    pub owner: String,
    #[serde(default)]
    pub comment: Option<String>,
    #[serde(default)]
    pub collate: Option<String>,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq)]
pub struct Generator {
    pub id: u32,
    pub name: String,
    pub initial: i64,
    pub increment: i64,
    pub owner: String,
    /// Criado implicitamente por uma coluna IDENTITY.
    pub system: bool,
    #[serde(default)]
    pub comment: Option<String>,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq)]
pub struct Exception {
    pub id: u32,
    pub name: String,
    pub msg: String,
    pub owner: String,
    #[serde(default)]
    pub comment: Option<String>,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq)]
pub struct Param {
    pub name: String,
    pub desc: Desc,
    pub not_null: bool,
    pub default: Option<String>,
    pub domain: Option<String>,
    #[serde(default)]
    pub like: Like,
    #[serde(default)]
    pub comment: Option<String>,
}

/// O que um parâmetro declarado com `TYPE OF` copia.
#[derive(Clone, Debug, Default, Serialize, Deserialize, PartialEq)]
pub enum Like {
    #[default]
    None,
    Domain(String),
    Column(String, String),
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq)]
pub struct Routine {
    pub id: u32,
    pub name: String,
    pub package: Option<String>,
    pub func: bool,
    /// Texto a partir do nome, reanalisado ao compilar.
    pub text: String,
    pub body_pos: usize,
    /// Linha do início do texto no comando original.
    pub line: u32,
    /// Coluna em que o texto começa no comando original.
    #[serde(default)]
    pub col: u32,
    pub ins: Vec<Param>,
    pub outs: Vec<Param>,
    pub ret: Option<Param>,
    pub deterministic: bool,
    pub definer: Option<bool>,
    pub owner: String,
    /// Contém SUSPEND.
    pub selectable: bool,
    /// Rotina de pacote ausente do cabeçalho.
    pub private: bool,
    #[serde(default)]
    pub comment: Option<String>,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq)]
pub struct Trigger {
    pub name: String,
    pub table: Option<String>,
    pub events: TrigEvents,
    pub active: bool,
    pub pos: i32,
    pub text: String,
    pub line: u32,
    /// Coluna em que o texto começa no comando original.
    #[serde(default)]
    pub col: u32,
    pub owner: String,
    pub definer: Option<bool>,
    #[serde(default)]
    pub comment: Option<String>,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq)]
pub struct Package {
    pub name: String,
    pub header: String,
    pub body: Option<String>,
    pub owner: String,
    pub definer: Option<bool>,
    #[serde(default)]
    pub comment: Option<String>,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq)]
pub struct Grant {
    pub grantee: String,
    pub grantee_kind: ObjKind,
    pub privilege: char,
    pub object: String,
    pub kind: ObjKind,
    pub field: Option<String>,
    pub option: bool,
    pub grantor: String,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq)]
pub struct Collation {
    pub name: String,
    pub cs: u8,
    pub base: Option<String>,
    pub coll: crate::charset::Coll,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Role {
    pub owner: String,
    #[serde(default)]
    pub comment: Option<String>,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct Catalog {
    /// Muda a cada DDL; invalida instruções compiladas.
    pub version: u64,
    pub next_id: u32,
    pub charset: u8,
    pub owner: String,
    pub created: (i32, u32),
    pub guid: String,
    pub linger: i32,
    pub comment: Option<String>,
    pub relations: BTreeMap<String, Arc<Relation>>,
    pub indexes: BTreeMap<String, Arc<Index>>,
    pub domains: BTreeMap<String, Arc<Domain>>,
    pub generators: BTreeMap<String, Arc<Generator>>,
    pub exceptions: BTreeMap<String, Arc<Exception>>,
    /// Chave: `NOME` ou `PACOTE.NOME`.
    pub procedures: BTreeMap<String, Arc<Routine>>,
    pub functions: BTreeMap<String, Arc<Routine>>,
    pub packages: BTreeMap<String, Arc<Package>>,
    pub triggers: BTreeMap<String, Arc<Trigger>>,
    pub roles: BTreeMap<String, Role>,
    #[serde(default)]
    pub mappings: crate::mapping::Mappings,
    pub collations: BTreeMap<String, Collation>,
    pub grants: Vec<Grant>,
    pub default_colls: BTreeMap<u8, String>,
    /// Contadores dos nomes automáticos (INTEG_n, CHECK_n, RDB$PRIMARYn).
    #[serde(default)]
    pub counters: BTreeMap<String, u32>,
}

impl Catalog {
    pub fn count(&mut self, what: &str) -> u32 {
        let n = self.counters.entry(what.into()).or_default();
        *n += 1;
        *n
    }
    pub fn new_id(&mut self) -> u32 {
        self.next_id = self.next_id.max(128) + 1;
        self.next_id
    }
    pub fn table_indexes<'a>(&'a self, table: &'a str) -> impl Iterator<Item = &'a Arc<Index>> + 'a {
        self.indexes.values().filter(move |i| i.table == table)
    }
    /// Gatilhos ativos de uma tabela para o evento, na ordem de disparo.
    pub fn table_triggers(&self, table: &str, before: bool, ev: char) -> Vec<Arc<Trigger>> {
        let mut v: Vec<_> = self
            .triggers
            .values()
            .filter(|t| t.active && t.table.as_deref() == Some(table))
            .filter(|t| matches!(&t.events, TrigEvents::Dml(b, e) if *b == before && e.contains(&ev)))
            .cloned()
            .collect();
        v.sort_by_key(|t| t.pos);
        v
    }
    pub fn event_triggers(&self, f: impl Fn(&TrigEvents) -> bool) -> Vec<Arc<Trigger>> {
        let mut v: Vec<_> = self.triggers.values().filter(|t| t.active && t.table.is_none() && f(&t.events)).cloned().collect();
        v.sort_by_key(|t| t.pos);
        v
    }
    /// Chaves estrangeiras que apontam para `table`.
    pub fn referencing(&self, table: &str) -> Vec<(Arc<Relation>, Constraint)> {
        let mut v = vec![];
        for r in self.relations.values() {
            for c in &r.constraints {
                if matches!(&c.kind, ConType::Foreign { table: t, .. } if t == table) {
                    v.push((r.clone(), c.clone()));
                }
            }
        }
        v
    }
    pub fn constraint_of_index(&self, index: &str) -> Option<(&Relation, &Constraint)> {
        self.relations.values().find_map(|r| {
            r.constraints
                .iter()
                .find(|c| match &c.kind {
                    ConType::Primary { index: i } | ConType::Unique { index: i } | ConType::Foreign { index: i, .. } => i == index,
                    _ => false,
                })
                .map(|c| (&**r, c))
        })
    }
}

/// Relações de sistema (RDB$, MON$, SEC$), montadas a partir das definições do Firebird 5.
pub fn system_relations() -> &'static BTreeMap<String, Arc<Relation>> {
    use crate::charset;
    use crate::value::Ty;
    use std::sync::OnceLock;
    static T: OnceLock<BTreeMap<String, Arc<Relation>>> = OnceLock::new();
    T.get_or_init(|| {
        let mut domains = BTreeMap::new();
        for l in include_str!("../data/sys_fields.txt").lines() {
            let p: Vec<&str> = l.split(':').collect();
            if p.len() < 6 {
                continue;
            }
            let n = |i: usize| p[i].parse::<i32>().unwrap_or(0);
            let cs = n(4).max(0) as u8;
            let len = n(2) as u32 / charset::bpc(cs);
            let ty = match n(1) {
                7 => Ty::Short,
                8 => Ty::Long,
                16 => Ty::Int64,
                23 => Ty::Bool,
                27 => Ty::Double,
                10 => Ty::Float,
                12 => Ty::Date,
                13 => Ty::Time,
                28 => Ty::TimeTz,
                29 => Ty::TimestampTz,
                35 => Ty::Timestamp,
                37 => Ty::Varying(len),
                261 => Ty::Blob(n(3) as i16),
                _ => Ty::Text(len),
            };
            let mut d = Desc { cs, nullable: true, ..Desc::new(ty) };
            if d.is_exact() {
                d.sub = 0;
            }
            domains.insert(p[0], d);
        }
        let mut out = BTreeMap::new();
        for (id, l) in include_str!("../data/sys_relations.txt").lines().enumerate() {
            let Some((name, cols)) = l.split_once('|') else { continue };
            let fields: Vec<Field> = cols
                .split(',')
                .enumerate()
                .filter_map(|(i, c)| {
                    let (n, d) = c.split_once(':')?;
                    Some(Field {
                        name: n.into(),
                        id: i,
                        desc: *domains.get(d)?,
                        domain: Some(d.into()),
                        not_null: false,
                        default: None,
                        computed: None,
                        identity: None,
                        retyped: false,
                        comment: None,
                        collate: None,
                    })
                })
                .collect();
            let next_field = fields.len();
            out.insert(
                name.to_string(),
                Arc::new(Relation {
                    id: id as u32,
                    name: name.into(),
                    kind: RelKind::System,
                    fields,
                    next_field,
                    constraints: vec![],
                    view: None,
                    owner: "SYSDBA".into(),
                    definer: None,
                    file: None, comment: None,
                }),
            );
        }
        out
    })
}

/// Monta um registro de sistema a partir de pares coluna/valor.
pub fn sys_row(rel: &Relation, vals: &[(&str, Value)]) -> crate::value::Row {
    let mut r = vec![Value::Null; rel.fields.len()];
    for (n, v) in vals {
        if let Some(f) = rel.field(n) {
            r[f.id] = match (f.desc.ty, v) {
                (crate::value::Ty::Text(_), Value::Str(_)) => {
                    crate::value::cast(v, &f.desc, &crate::value::Sess::default()).unwrap_or(Value::Null)
                }
                (crate::value::Ty::Blob(1), Value::Str(s)) => {
                    Value::Blob(crate::value::Blob::make(1, crate::charset::UTF8, s.as_bytes().to_vec()))
                }
                _ => v.clone(),
            };
        }
    }
    r.into()
}
