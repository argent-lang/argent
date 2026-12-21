//! Argent source declarations and the parser infrastructure that builds them.
//!
//! Authored Sil expressions and statements share the source parser with Argent declarations.

use std::collections::BTreeMap;
use std::path::PathBuf;

use silverscript_lang::ast as sil;

use self::node::{NodeId, SourceNodeIndex};
use self::source::{Origin, SourceFile};

pub(crate) use self::body::{EntryRoute, RouteId};

pub mod body;
pub mod lexer;
pub(crate) mod node;
pub mod parser;
pub(crate) mod source;
pub(crate) mod word;

/// Borrowed authored syntax produced from one frozen source set.
#[derive(Debug)]
pub(crate) struct Program<'src> {
    pub(crate) modules: Vec<SourceModule<'src>>,
    pub(crate) nodes: SourceNodeIndex,
}

#[derive(Debug)]
pub(crate) struct SourceModule<'src> {
    pub(crate) source: &'src SourceFile,
    pub(crate) legacy: Module,
    pub(crate) const_values: Vec<sil::Expr<'src>>,
    pub(crate) type_uses: BTreeMap<NodeId, ArgentTypeUse>,
    pub(crate) function_bodies: BTreeMap<NodeId, Vec<sil::Statement<'src>>>,
    pub(crate) entry_bodies: BTreeMap<NodeId, Vec<AuthoredEntryStatement<'src>>>,
    pub(crate) observe_exprs: BTreeMap<NodeId, sil::Expr<'src>>,
    pub(crate) name_paths: BTreeMap<NodeId, NamePath>,
    pub(crate) actor_targets: BTreeMap<NodeId, sil::Expr<'src>>,
}

/// Combined source syntax for an entry; ordinary statements use Sil nodes.
#[derive(Debug)]
pub(crate) enum AuthoredEntryStatement<'src> {
    Block {
        statements: Vec<Self>,
        span: sil::Span<'src>,
    },
    If {
        condition: sil::Expr<'src>,
        then_branch: Box<Self>,
        else_branch: Option<Box<Self>>,
        span: sil::Span<'src>,
    },
    Become {
        routes: Vec<AuthoredEntryRoute<'src>>,
        span: sil::Span<'src>,
    },
    ForeignBecome {
        group: NamePath,
        routes: Vec<AuthoredEntryRoute<'src>>,
        span: sil::Span<'src>,
    },
    Serve {
        interface: NamePath,
        method: String,
        method_span: sil::Span<'src>,
        binders: Vec<(String, sil::Span<'src>)>,
        prefix: Vec<sil::Statement<'src>>,
        answer: Box<sil::Expr<'src>>,
        span: sil::Span<'src>,
    },
    UnsafeBecome {
        output: String,
        span: sil::Span<'src>,
    },
    Sil(Box<sil::Statement<'src>>),
}

impl<'src> AuthoredEntryStatement<'src> {
    /// Visit expressions in an authored entry, including Argent control flow and routes.
    pub(crate) fn visit_with(&self, visitor: &mut impl sil::visit::AstVisitorMut<'src>) {
        match self {
            Self::Block { statements, .. } => {
                for statement in statements {
                    statement.visit_with(visitor);
                }
            }
            Self::If { condition, then_branch, else_branch, .. } => {
                visitor.visit_expr(&mut condition.clone());
                then_branch.visit_with(visitor);
                if let Some(else_branch) = else_branch {
                    else_branch.visit_with(visitor);
                }
            }
            Self::Become { routes, .. } | Self::ForeignBecome { routes, .. } => {
                for route in routes {
                    if let AuthoredSuccessor::Constructed { actor, state, .. } = &route.successor {
                        visitor.visit_expr(&mut actor.as_ref().clone());
                        if let Some(state) = state {
                            visitor.visit_expr(&mut state.as_ref().clone());
                        }
                    }
                }
            }
            Self::Serve { prefix, answer, .. } => {
                for statement in prefix {
                    visitor.visit_statement(&mut statement.clone());
                }
                visitor.visit_expr(&mut answer.as_ref().clone());
            }
            Self::UnsafeBecome { .. } => {}
            Self::Sil(statement) => visitor.visit_statement(&mut statement.as_ref().clone()),
        }
    }
}

#[derive(Debug)]
pub(crate) struct AuthoredEntryRoute<'src> {
    pub(crate) id: RouteId,
    pub(crate) output: NamePath,
    pub(crate) successor: AuthoredSuccessor<'src>,
}

#[derive(Debug)]
pub(crate) enum AuthoredSuccessor<'src> {
    SelfRef { origin: Origin },
    Constructed { actor: Box<sil::Expr<'src>>, state: Option<Box<sil::Expr<'src>>>, many: bool },
}

#[derive(Debug, Clone, Eq, PartialEq)]
pub(crate) struct NamePath {
    pub(crate) segments: Vec<String>,
    pub(crate) origin: Origin,
}

#[derive(Debug, Clone, Eq, PartialEq)]
pub(crate) struct ArgentTypeUse {
    pub(crate) ty: sil::TypeRef,
    pub(crate) actor_state: Option<NamePath>,
}

pub(crate) fn is_p2sh_input_binding(ty: &sil::TypeRef) -> bool {
    matches!(&ty.base, sil::TypeBase::Custom(name) if name == word::P2SH_INPUT) && ty.array_dims.is_empty()
}

#[derive(Debug, Clone)]
pub struct Module {
    pub path: PathBuf,
    pub imports: Vec<Import>,
    pub consts: Vec<ConstDecl>,
    pub states: Vec<StateDecl>,
    /// Global functions shared by every actor contract.
    pub functions: Vec<FunctionDecl>,
    pub actors: Vec<ActorDecl>,
    pub interfaces: Vec<InterfaceDecl>,
    pub actor_enums: Vec<ActorEnumDecl>,
    pub apps: Vec<AppDecl>,
}

#[derive(Debug, Clone)]
pub struct Import {
    pub path: String,
    pub alias: Option<String>,
}

#[derive(Debug, Clone)]
pub struct ConstDecl {
    pub ty: TypeRef,
    pub name: String,
}

#[derive(Debug, Clone)]
pub struct StateDecl {
    pub name: String,
    pub fields: Vec<FieldDecl>,
    pub expansion: Option<StateExpansionDecl>,
}

#[derive(Debug, Clone)]
pub struct FieldDecl {
    pub ty: TypeRef,
    pub name: String,
    pub virtual_slot: bool,
}

#[derive(Debug, Clone)]
pub struct StateExpansionDecl {
    pub base: String,
    pub digests: Vec<StateDigestExpansionDecl>,
}

#[derive(Debug, Clone)]
pub struct StateDigestExpansionDecl {
    pub field: String,
    pub state: String,
}

#[derive(Debug, Clone)]
pub struct FunctionDecl {
    pub name: String,
    pub params: Vec<ParamDecl>,
    pub return_ty: Option<TypeRef>,
}

#[derive(Debug, Clone)]
pub struct InterfaceDecl {
    pub name: String,
    pub methods: Vec<FunctionDecl>,
}

#[derive(Debug, Clone)]
pub struct ActorDecl {
    pub name: String,
    /// The authored state path, empty when the actor omits `owns`.
    pub state: String,
    pub implements: Vec<String>,
    /// Contract-scoped functions available only to this actor.
    pub functions: Vec<FunctionDecl>,
    pub entries: Vec<EntryDecl>,
}

impl ActorDecl {
    pub(crate) fn authored_state(&self) -> Option<&str> {
        (!self.state.is_empty()).then_some(self.state.as_str())
    }
}

#[derive(Debug, Clone)]
pub struct ActorEnumDecl {
    pub name: String,
    pub variants: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct EntryDecl {
    pub kind: EntryKind,
    pub name: String,
    pub params: Vec<ParamDecl>,
    pub consumes: Vec<ConsumeDecl>,
    pub observes: Vec<ObserveDecl>,
    pub spawns: Vec<SpawnDecl>,
    pub emits: EmitSpec,
    pub(crate) routes: Vec<EntryRoute>,
    pub(crate) terminal_route_sets: Vec<Vec<RouteId>>,
}

#[derive(Debug, Clone)]
pub struct SpawnDecl {
    pub name: String,
    pub covenant: String,
    pub outputs: Vec<SpawnOutputDecl>,
}

#[derive(Debug, Clone)]
pub struct SpawnOutputDecl {
    pub name: String,
    pub actor: String,
    pub cardinality: Cardinality,
}

#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub enum EntryKind {
    Leader,
    Delegate,
}

#[derive(Debug, Clone)]
pub struct ParamDecl {
    pub name: String,
    pub ty: TypeRef,
}

#[derive(Debug, Clone)]
pub struct ConsumeDecl {
    pub name: String,
    pub actor: String,
    pub cardinality: Cardinality,
}

#[derive(Debug, Clone)]
pub struct ObserveDecl {
    pub name: String,
    pub covenant_expr: String,
    pub inputs: Vec<ObservedActorDecl>,
    pub outputs: Vec<ObservedActorDecl>,
}

#[derive(Debug, Clone)]
pub struct ObservedActorDecl {
    pub name: String,
    pub actor: String,
    pub open_state: Option<String>,
    pub cardinality: Cardinality,
}

#[derive(Debug, Clone)]
pub enum EmitSpec {
    None,
    Outputs(Vec<EmitOutput>),
    DynamicScript { name: String },
}

#[derive(Debug, Clone)]
pub struct EmitOutput {
    pub name: String,
    pub actors: Vec<String>,
    pub cardinality: Cardinality,
    pub auth_index: usize,
}

/// The number of transaction items represented by one clause handle.
#[derive(Debug, Clone, Eq, PartialEq, Default)]
pub enum Cardinality {
    #[default]
    One,
    Range {
        minimum: CardinalityBound,
        maximum: CardinalityBound,
    },
}

/// One source-level bound of a clause range.
#[derive(Debug, Clone, Eq, PartialEq)]
pub enum CardinalityBound {
    Literal(i64),
    Const(String),
}

#[derive(Debug, Clone)]
pub struct AppDecl {
    pub name: String,
    pub open_lineage: bool,
    pub actors: Vec<String>,
}

#[derive(Debug, Clone, Eq, PartialEq)]
pub struct TypeRef {
    pub name: String,
    pub array: Option<ArrayDim>,
    pub actor_state: Option<String>,
}

#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub enum ArrayDim {
    Dynamic,
    Fixed(usize),
}

impl TypeRef {
    pub(crate) fn is_builtin(&self) -> bool {
        matches!(
            self.name.as_str(),
            "int"
                | "temporal"
                | "bool"
                | "byte"
                | "bytes"
                | "string"
                | "pubkey"
                | "sig"
                | "datasig"
                | "State"
                | word::COVENANT_ID
                | word::P2SH
        ) || self.is_actor_type()
    }

    pub fn new(name: impl Into<String>) -> Self {
        Self { name: name.into(), array: None, actor_state: None }
    }

    pub fn array(name: impl Into<String>, len: usize) -> Self {
        Self { name: name.into(), array: Some(ArrayDim::Fixed(len)), actor_state: None }
    }

    pub fn dynamic_array(name: impl Into<String>) -> Self {
        Self { name: name.into(), array: Some(ArrayDim::Dynamic), actor_state: None }
    }

    pub fn actor_type(state: impl Into<String>) -> Self {
        Self { name: word::ACTOR_TYPE.to_string(), array: None, actor_state: Some(state.into()) }
    }

    pub fn is_actor_type(&self) -> bool {
        self.name == word::ACTOR_TYPE && self.array.is_none() && self.actor_state.is_some()
    }

    pub fn to_sil(&self) -> String {
        if self.is_actor_type() {
            return "byte[32]".to_string();
        }
        match self.array {
            Some(ArrayDim::Dynamic) => format!("{}[]", self.name),
            Some(ArrayDim::Fixed(len)) => format!("{}[{}]", self.name, len),
            None => self.name.clone(),
        }
    }

    /// Render the type as written in Argent source.
    pub fn to_source(&self) -> String {
        if let Some(state) = &self.actor_state {
            format!("{}<{state}>", word::ACTOR_TYPE)
        } else {
            match self.array {
                Some(ArrayDim::Dynamic) => format!("{}[]", self.name),
                Some(ArrayDim::Fixed(len)) => format!("{}[{len}]", self.name),
                None => self.name.clone(),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::TypeRef;

    #[test]
    fn actor_type_requires_the_canonical_type_name() {
        let mut ty = TypeRef::actor_type("State");
        assert!(ty.is_actor_type());

        ty.name = "other".to_string();
        assert!(!ty.is_actor_type());
    }
}
