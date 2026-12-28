use crate::diag::Span;

pub type Id = usize;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Ty {
    Int,
    Bool,
    Str,
    Unit,
    List(Box<Ty>),
    Chan(Box<Ty>),
    Option(Box<Ty>),
    Result(Box<Ty>, Box<Ty>),
    /// A struct or an enum.
    Named(String),
    /// The type of an expression that already has an error.
    Bad,
}

impl std::fmt::Display for Ty {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            Ty::Int => write!(f, "int"),
            Ty::Bool => write!(f, "bool"),
            Ty::Str => write!(f, "str"),
            Ty::Unit => write!(f, "nothing"),
            Ty::List(t) => write!(f, "[{t}]"),
            Ty::Chan(t) => write!(f, "Chan[{t}]"),
            Ty::Option(t) => write!(f, "Option[{t}]"),
            Ty::Result(a, b) => write!(f, "Result[{a}, {b}]"),
            Ty::Named(n) => write!(f, "{n}"),
            Ty::Bad => write!(f, "?"),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Read,
    Mut,
    Move,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    Implies,
}

impl Op {
    pub fn text(self) -> &'static str {
        use Op::*;
        match self {
            Add => "+",
            Sub => "-",
            Mul => "*",
            Div => "/",
            Rem => "%",
            Eq => "==",
            Ne => "!=",
            Lt => "<",
            Le => "<=",
            Gt => ">",
            Ge => ">=",
            And => "&&",
            Or => "||",
            Implies => "==>",
        }
    }
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub id: Id,
    pub span: Span,
    pub k: EK,
}

#[derive(Clone, Debug)]
pub enum EK {
    Int(i128),
    Bool(bool),
    Str(Vec<StrPart>),
    Name(String),
    Field(Box<Expr>, String),
    Index(Box<Expr>, Box<Expr>),
    Call(Box<Expr>, Vec<Expr>),
    Neg(Box<Expr>),
    Not(Box<Expr>),
    Bin(Op, Box<Expr>, Box<Expr>),
    Struct(String, Vec<(String, Expr)>),
    List(Vec<Expr>),
    Chan(Ty, Box<Expr>),
    Move(Box<Expr>),
    Copy(Box<Expr>),
    Mut(Box<Expr>),
    Old(Box<Expr>),
    Try(Box<Expr>),
}

#[derive(Clone, Debug)]
pub enum StrPart {
    Lit(String),
    Expr(Expr),
}

#[derive(Clone, Debug, Default)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Stmt {
    pub id: Id,
    pub span: Span,
    pub k: SK,
}

#[derive(Clone, Debug)]
pub enum SK {
    /// `name` is `None` for `let _ = ..`.
    Let { mutable: bool, name: Option<String>, ty: Option<Ty>, init: Expr },
    Assign { place: Expr, op: Option<Op>, rhs: Expr },
    Expr(Expr),
    If { cond: Expr, then: Block, els: Option<Block> },
    While { cond: Expr, invs: Vec<Expr>, body: Block },
    Range { var: String, lo: Expr, hi: Expr, invs: Vec<Expr>, body: Block },
    Each { var: String, list: Expr, body: Block },
    Match { on: Expr, arms: Vec<Arm> },
    Return(Option<Expr>),
    Break,
    Continue,
    Assert(Expr),
    Prove(Expr),
    Scope(Block),
    Spawn(Expr),
    Provide { svc: String, val: Expr, body: Block },
}

#[derive(Clone, Debug)]
pub struct Arm {
    pub span: Span,
    /// `None` is `_`.
    pub variant: Option<String>,
    pub binds: Vec<Bind>,
    pub body: Block,
}

#[derive(Clone, Debug)]
pub struct Bind {
    pub id: Id,
    pub name: Option<String>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Param {
    pub id: Id,
    pub mode: Mode,
    pub name: String,
    pub ty: Ty,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Func {
    pub id: Id,
    pub name: String,
    pub proved: bool,
    pub params: Vec<Param>,
    pub ret: Ty,
    pub needs: Vec<(String, Span)>,
    pub requires: Vec<Expr>,
    pub ensures: Vec<Expr>,
    pub body: Block,
    /// The signature, contracts included.
    pub sig: Span,
    pub name_span: Span,
}

#[derive(Clone, Debug)]
pub struct TypeDef {
    pub name: String,
    pub span: Span,
    /// Struct fields, or for an enum one entry per variant.
    pub kind: TypeKind,
}

#[derive(Clone, Debug)]
pub enum TypeKind {
    Struct(Vec<(String, Ty, Span)>),
    Enum(Vec<(String, Vec<Ty>, Span)>),
}

#[derive(Clone, Debug)]
pub struct Service {
    pub name: String,
    pub span: Span,
    pub methods: Vec<Func>,
}

#[derive(Clone, Debug)]
pub struct Impl {
    pub svc: String,
    pub ty: String,
    pub span: Span,
    pub methods: Vec<Func>,
}

#[derive(Clone, Debug, Default)]
pub struct Program {
    pub types: Vec<TypeDef>,
    pub fns: Vec<Func>,
    pub services: Vec<Service>,
    pub impls: Vec<Impl>,
    /// A test is a function whose parameters are generated.
    pub tests: Vec<Func>,
    pub ids: usize,
}

impl Expr {
    /// The variable a place expression starts from.
    pub fn root(&self) -> Option<&Expr> {
        match &self.k {
            EK::Name(_) => Some(self),
            EK::Field(b, _) | EK::Index(b, _) => b.root(),
            _ => None,
        }
    }
    pub fn is_place(&self) -> bool {
        self.root().is_some()
    }
}
