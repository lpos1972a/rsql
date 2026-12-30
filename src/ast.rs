//! Árvore sintática produzida pelo parser.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Concat,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    /// `IS NOT DISTINCT FROM`
    Same,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Ex {
    Null,
    Num(String),
    Str(String, Option<String>),
    Hex(Vec<u8>, Option<String>),
    Bool(bool),
    Date(String),
    Time(String),
    Timestamp(String),
    Param(usize),
    Name(Vec<String>),
    /// Elemento de um array: `coluna[1, 2]`.
    Elem(Box<Ex>, Vec<Ex>),
    Var(String),
    Neg(Box<Ex>),
    Not(Box<Ex>),
    Bin(BinOp, Box<Ex>, Box<Ex>),
    IsNull(Box<Ex>),
    Between(Box<Ex>, Box<Ex>, Box<Ex>),
    Like(Box<Ex>, Box<Ex>, Option<Box<Ex>>),
    Similar(Box<Ex>, Box<Ex>, Option<Box<Ex>>),
    Containing(Box<Ex>, Box<Ex>),
    Starting(Box<Ex>, Box<Ex>),
    In(Box<Ex>, Vec<Ex>),
    InSub(Box<Ex>, Box<Query>),
    Exists(Box<Query>),
    Singular(Box<Query>),
    /// Comparação quantificada; `true` = ALL.
    Quant(BinOp, bool, Box<Ex>, Box<Query>),
    Sub(Box<Query>),
    Case(Option<Box<Ex>>, Vec<(Ex, Ex)>, Option<Box<Ex>>),
    Cast(Box<Ex>, TypeRef),
    Call(Option<String>, String, Vec<Ex>),
    Agg(Box<Agg>),
    Collate(Box<Ex>, String),
    AtZone(Box<Ex>, Option<Box<Ex>>),
    NextVal(String),
    GenId(String, Box<Ex>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Agg {
    pub name: String,
    pub args: Vec<Ex>,
    pub distinct: bool,
    pub filter: Option<Ex>,
    pub over: Option<Window>,
    /// `FROM LAST` do NTH_VALUE.
    pub from_last: bool,
}

#[derive(Clone, Debug, PartialEq, Default)]
pub struct Window {
    pub base: Option<String>,
    pub partition: Vec<Ex>,
    pub order: Vec<OrderItem>,
    pub frame: Option<WinFrame>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct WinFrame {
    pub rows: bool,
    pub start: Bound,
    pub end: Bound,
    pub exclude: Exclude,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Exclude {
    None,
    Current,
    Group,
    Ties,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Bound {
    UnboundedPreceding,
    Preceding(Ex),
    Current,
    Following(Ex),
    UnboundedFollowing,
}

#[derive(Clone, Debug, PartialEq)]
pub struct OrderItem {
    pub ex: Ex,
    pub desc: bool,
    pub nulls_first: Option<bool>,
}

#[derive(Clone, Debug, PartialEq, Default)]
pub struct Query {
    pub with: Vec<Cte>,
    pub recursive: bool,
    pub body: Body,
    pub order: Vec<OrderItem>,
    pub skip: Option<Ex>,
    pub first: Option<Ex>,
    /// `ROWS m TO n`
    pub rows_to: Option<(Ex, Ex)>,
    pub for_update: bool,
    pub lock: bool,
    pub skip_locked: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Cte {
    pub name: String,
    pub cols: Vec<String>,
    pub query: Query,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Body {
    Select(Box<Select>),
    Union(Box<Body>, Box<Body>, bool),
    Paren(Box<Query>),
}
impl Default for Body {
    fn default() -> Self {
        Body::Select(Box::default())
    }
}

#[derive(Clone, Debug, PartialEq, Default)]
pub struct Select {
    pub distinct: bool,
    pub first: Option<Ex>,
    pub skip: Option<Ex>,
    pub items: Vec<Item>,
    pub from: Vec<From>,
    pub filter: Option<Ex>,
    pub group: Vec<Ex>,
    pub having: Option<Ex>,
    pub windows: Vec<(String, Window)>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Item {
    Star,
    TableStar(String),
    Ex(Ex, Option<String>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum JoinKind {
    Inner,
    Left,
    Right,
    Full,
}

#[derive(Clone, Debug, PartialEq)]
pub enum JoinCond {
    On(Ex),
    Using(Vec<String>),
    Natural,
    None,
}

#[derive(Clone, Debug, PartialEq)]
pub enum From {
    Table { pkg: Option<String>, name: String, args: Option<Vec<Ex>>, alias: Option<String> },
    Derived { query: Box<Query>, alias: Option<String>, cols: Vec<String>, lateral: bool },
    Join { left: Box<From>, right: Box<From>, kind: JoinKind, cond: JoinCond },
}

#[derive(Clone, Debug, PartialEq)]
pub enum TypeSpec {
    SmallInt,
    Integer,
    BigInt,
    Int128,
    Float,
    Double,
    Dec16,
    Dec34,
    Bool,
    Date,
    Time(bool),
    Timestamp(bool),
    /// Precisão, escala, e `true` para DECIMAL.
    Numeric(u8, u8, bool),
    /// Comprimento, varying, charset.
    Text(Option<u32>, bool, Option<String>),
    Blob(i16, Option<String>),
    Domain(String),
    /// `TYPE OF` de um domínio: só o tipo, sem as restrições dele.
    TypeOf(String),
    ColumnOf(String, String),
}

#[derive(Clone, Debug, PartialEq)]
pub struct TypeRef {
    pub spec: TypeSpec,
    pub not_null: bool,
    pub collate: Option<String>,
    /// Limites das dimensões de um ARRAY.
    pub dims: Vec<(i32, i32)>,
}

/// Trecho de código com o texto original, guardado nos metadados.
#[derive(Clone, Debug, PartialEq)]
pub struct Src<T> {
    pub text: String,
    /// Início do trecho no comando de origem.
    pub start: usize,
    pub node: T,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Stmt {
    Query(Query),
    Insert(Insert),
    Update(Update),
    Delete(Delete),
    UpdateOrInsert(UpdateOrInsert),
    Merge(Merge),
    ExecProc { pkg: Option<String>, name: String, args: Vec<Ex>, into: Vec<Ex> },
    ExecBlock(Box<RoutineDef>),
    SetTransaction(TxOpts),
    Commit(bool),
    Rollback(bool),
    Savepoint(String),
    ReleaseSavepoint(String, bool),
    RollbackTo(String),
    SetGenerator(String, Ex),
    SetSession(Session),
    Ddl(Ddl),
}

#[derive(Clone, Debug, PartialEq)]
pub enum Session {
    Role(Option<String>),
    TrustedRole,
    TimeZone(Option<String>),
    Bind(String, String),
    StatementTimeout(i64),
    IdleTimeout(i64),
    Reset,
    DecfloatRound(String),
    DecfloatTraps,
    Optimize,
    Debug,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Insert {
    pub table: String,
    pub cols: Option<Vec<String>>,
    pub overriding_system: Option<bool>,
    pub source: InsertSrc,
    pub returning: Vec<Item>,
    pub into: Vec<Ex>,
}
#[derive(Clone, Debug, PartialEq)]
pub enum InsertSrc {
    /// `None` = DEFAULT
    Values(Vec<Option<Ex>>),
    Query(Query),
    Default,
}
#[derive(Clone, Debug, PartialEq)]
pub struct Update {
    pub table: String,
    pub alias: Option<String>,
    pub sets: Vec<(String, Option<Ex>)>,
    pub filter: Option<Ex>,
    pub current_of: Option<String>,
    pub order: Vec<OrderItem>,
    pub skip: Option<Ex>,
    pub first: Option<Ex>,
    pub rows_to: Option<(Ex, Ex)>,
    pub skip_locked: bool,
    pub returning: Vec<Item>,
    pub into: Vec<Ex>,
}
pub type Delete = Update;

#[derive(Clone, Debug, PartialEq)]
pub struct UpdateOrInsert {
    pub table: String,
    pub cols: Option<Vec<String>>,
    pub values: Vec<Option<Ex>>,
    pub matching: Vec<String>,
    pub returning: Vec<Item>,
    pub into: Vec<Ex>,
}
#[derive(Clone, Debug, PartialEq)]
pub struct Merge {
    pub table: String,
    pub alias: Option<String>,
    pub using: From,
    pub on: Ex,
    pub whens: Vec<MergeWhen>,
    pub returning: Vec<Item>,
    pub into: Vec<Ex>,
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum MergeKind {
    Matched,
    NotMatched,
    NotMatchedBySource,
}
#[derive(Clone, Debug, PartialEq)]
pub struct MergeWhen {
    pub kind: MergeKind,
    pub cond: Option<Ex>,
    pub action: MergeAction,
}
#[derive(Clone, Debug, PartialEq)]
pub enum MergeAction {
    Update(Vec<(String, Option<Ex>)>),
    Delete,
    Insert(Option<Vec<String>>, Vec<Option<Ex>>),
}

#[derive(Clone, Debug, PartialEq, Default)]
pub struct TxOpts {
    pub read_only: bool,
    pub wait: Option<bool>,
    pub lock_timeout: Option<u32>,
    pub isolation: Isolation,
    pub no_auto_undo: bool,
    pub auto_commit: bool,
}
#[derive(Clone, Copy, Debug, PartialEq, Default)]
pub enum Isolation {
    #[default]
    Snapshot,
    TableStability,
    ReadCommitted {
        rec_version: bool,
        consistency: bool,
    },
}

#[derive(Clone, Debug, PartialEq)]
pub struct ParamDef {
    pub name: String,
    pub ty: TypeRef,
    pub default: Option<Src<Ex>>,
    /// Expressão ligada ao parâmetro (EXECUTE BLOCK).
    pub bind: Option<Ex>,
}

#[derive(Clone, Debug, PartialEq, Default)]
pub struct RoutineDef {
    pub name: String,
    pub ins: Vec<ParamDef>,
    pub outs: Vec<ParamDef>,
    pub ret: Option<TypeRef>,
    pub deterministic: bool,
    pub definer: Option<bool>,
    pub body: Option<Block>,
    /// Posição, no texto, do corpo que segue `AS`.
    pub body_pos: usize,
    pub external: bool,
    /// Texto da rotina, quando dentro de um pacote, e seu início no texto do pacote.
    pub text: String,
    pub start: usize,
}

#[derive(Clone, Debug, PartialEq, Default)]
pub struct Block {
    pub decls: Vec<Decl>,
    pub stmts: Vec<PStmt>,
    pub whens: Vec<(Vec<When>, PNode)>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Decl {
    Var(ParamDef),
    Cursor { name: String, scroll: bool, query: Query },
    Proc(RoutineDef),
    Func(RoutineDef),
}

#[derive(Clone, Debug, PartialEq)]
pub enum When {
    Any,
    Exception(String),
    Gds(String),
    SqlCode(i32),
    SqlState(String),
}

/// Instrução PSQL com linha e coluna de origem.
#[derive(Clone, Debug, PartialEq)]
pub struct PStmt {
    pub line: u32,
    pub col: u32,
    pub node: PNode,
}

#[derive(Clone, Debug, PartialEq)]
pub enum PNode {
    Empty,
    Block(Box<Block>),
    Assign(Ex, Ex),
    If(Ex, Box<PStmt>, Option<Box<PStmt>>),
    While(Option<String>, Ex, Box<PStmt>),
    ForSelect { label: Option<String>, query: Query, into: Vec<Ex>, cursor: Option<String>, body: Box<PStmt> },
    ForExec { label: Option<String>, exec: ExecStmt, body: Box<PStmt> },
    Leave(Option<String>),
    Continue(Option<String>),
    Exit,
    Suspend,
    Return(Ex),
    SelectInto(Query, Vec<Ex>),
    Sql(Box<Stmt>),
    ExecStmt(ExecStmt),
    Open(String),
    Fetch(String, FetchDir, Vec<Ex>),
    Close(String),
    Raise,
    Exception(String, Option<Ex>, Vec<Ex>),
    PostEvent(Ex, Option<Ex>),
    Autonomous(Box<PStmt>),
}

#[derive(Clone, Debug, PartialEq)]
pub enum FetchDir {
    Next,
    Prior,
    First,
    Last,
    Absolute(Ex),
    Relative(Ex),
}

#[derive(Clone, Debug, PartialEq, Default)]
pub struct ExecStmt {
    pub sql: Option<Box<Ex>>,
    pub named: Vec<(String, Ex)>,
    /// Parâmetros marcados com EXCESS, que podem não ser usados.
    pub excess: Vec<String>,
    pub params: Vec<Ex>,
    pub into: Vec<Ex>,
    pub autonomous: bool,
    /// `WITH COMMON TRANSACTION` e `WITH CALLER PRIVILEGES`.
    pub common: bool,
    pub caller: bool,
    pub external: Option<Box<Ex>>,
    pub user: Option<Box<Ex>>,
    pub password: Option<Box<Ex>>,
    pub role: Option<Box<Ex>>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Create,
    Alter,
    CreateOrAlter,
    Recreate,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ColDef {
    pub name: String,
    pub ty: Option<TypeRef>,
    pub default: Option<Src<Ex>>,
    pub computed: Option<Src<Ex>>,
    /// `Some(true)` = GENERATED ALWAYS; início e incremento.
    pub identity: Option<(bool, i64, i64)>,
    pub constraints: Vec<ConDef>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum RefAction {
    NoAction,
    Cascade,
    SetNull,
    SetDefault,
}

#[derive(Clone, Debug, PartialEq)]
pub enum ConKind {
    NotNull,
    Check(Src<Ex>),
    Unique(Vec<String>),
    Primary(Vec<String>),
    Foreign { cols: Vec<String>, table: String, refs: Vec<String>, on_update: RefAction, on_delete: RefAction },
}

#[derive(Clone, Debug, PartialEq)]
pub struct ConDef {
    /// O nome foi gerado, não declarado.
    pub auto: bool,
    pub name: Option<String>,
    pub kind: ConKind,
    /// `USING [ASC|DESC] INDEX nome`
    pub index: Option<(String, bool)>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GttKind {
    None,
    DeleteRows,
    PreserveRows,
}

#[derive(Clone, Debug, PartialEq)]
pub enum AlterCol {
    Type(TypeRef),
    Default(Option<Src<Ex>>),
    NotNull(bool),
    Rename(String),
    Position(i32),
    Computed(Option<TypeRef>, Src<Ex>),
    Restart(Option<i64>),
    Increment(i64),
    IdentityKind(bool),
    DropIdentity,
}

#[derive(Clone, Debug, PartialEq)]
pub enum AlterOp {
    Add(ColDef),
    AddCon(ConDef),
    Drop(String),
    DropCon(String),
    Alter(String, AlterCol),
    SqlSecurity(Option<bool>),
    Publication,
}

#[derive(Clone, Debug, PartialEq)]
pub enum DomOp {
    Type(TypeRef),
    Default(Option<Src<Ex>>),
    Check(Option<Src<Ex>>),
    NotNull(bool),
    Rename(String),
}

#[derive(Clone, Debug, PartialEq)]
pub struct UserDef {
    pub name: String,
    pub password: Option<String>,
    pub first: Option<Option<String>>,
    pub middle: Option<Option<String>>,
    pub last: Option<Option<String>>,
    pub active: Option<bool>,
    pub admin: Option<bool>,
    pub tags: Vec<(String, Option<String>)>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize, PartialOrd, Ord, Hash)]
pub enum ObjKind {
    Table,
    View,
    Trigger,
    Procedure,
    Function,
    Package,
    Generator,
    Exception,
    Domain,
    Role,
    User,
    Index,
    CharSet,
    Collation,
    Filter,
    Database,
    PublicOrUser,
    Mapping,
    GlobalMapping,
}

#[derive(Clone, Debug, PartialEq)]
pub struct GrantDef {
    /// Letra do privilégio (S, I, U, D, R, X, G, M, e os de DDL) e colunas.
    pub privs: Vec<(char, Vec<String>)>,
    pub kind: ObjKind,
    /// Vazio quando se concede papel (`GRANT papel TO ...`) ou privilégio DDL.
    pub object: String,
    pub grantees: Vec<(ObjKind, String)>,
    pub option: bool,
    pub grantor: Option<String>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Ddl {
    CreateTable { name: String, recreate: bool, gtt: GttKind, external: Option<String>, cols: Vec<ColDef>, cons: Vec<ConDef>, definer: Option<bool> },
    AlterTable(String, Vec<AlterOp>),
    View { mode: Mode, name: String, cols: Vec<String>, query: Src<Query>, check: bool },
    Index { name: String, table: String, unique: bool, desc: bool, cols: Vec<String>, expr: Option<Src<Ex>>, cond: Option<Src<Ex>> },
    AlterIndex(String, bool),
    SetStatistics(String),
    CreateDomain { name: String, ty: TypeRef, default: Option<Src<Ex>>, check: Option<Src<Ex>> },
    AlterDomain(String, Vec<DomOp>),
    Sequence { mode: Mode, name: String, start: Option<i64>, increment: Option<i64>, restart: Option<Option<i64>> },
    Exception { mode: Mode, name: String, msg: String },
    Procedure { mode: Mode, def: Src<RoutineDef> },
    Function { mode: Mode, def: Src<RoutineDef> },
    Trigger { mode: Mode, name: String, table: Option<String>, events: Option<TrigEvents>, active: Option<bool>, pos: Option<i32>, definer: Option<bool>, body: Option<Src<Block>> },
    Package { mode: Mode, name: String, definer: Option<bool>, items: Vec<RoutineDef>, src: String },
    PackageBody { mode: Mode, name: String, items: Vec<RoutineDef>, src: String },
    DropPackageBody(String),
    Role(String),
    AlterRole(String),
    User(Mode, UserDef),
    Drop(ObjKind, String),
    Grant(GrantDef),
    Revoke(GrantDef),
    RevokeAll(Vec<(ObjKind, String)>),
    Comment { kind: ObjKind, name: String, sub: Option<String>, text: Option<String> },
    Collation { name: String, charset: String, from: Option<String>, pad: Option<bool>, ci: bool, ai: bool },
    AlterDatabase(Vec<DbOp>),
    CharSetDefault(String, String),
    Mapping { mode: Mode, name: String, global: bool, def: crate::mapping::Mapping },
}

#[derive(Clone, Debug, PartialEq)]
pub enum DbOp {
    DefaultCharset(String),
    Linger(i32),
    BeginBackup,
    EndBackup,
    Other,
}

#[derive(Clone, Debug, PartialEq, serde::Serialize, serde::Deserialize)]
pub enum TrigEvents {
    /// BEFORE?, eventos dentre 'I','U','D'.
    Dml(bool, Vec<char>),
    Connect,
    Disconnect,
    TxStart,
    TxCommit,
    TxRollback,
    /// BEFORE?, eventos; vazio = ANY DDL STATEMENT.
    Ddl(bool, Vec<String>),
}
