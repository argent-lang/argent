//! Values of authored helpers. Source local identities are paired with
//! target declarations as they come into scope.
use alloc::vec::Vec;

use super::access;
use super::functions::{Command, Functions, Syntax};
use super::{Contracts, Error};

pub mod dispatch;
mod statements;
pub mod term;
pub mod types;

pub(super) use statements::{binder_name, statement_head};
pub use statements::{block, statement};
use types::{DeclaredType, Dimension, TypeBase};

#[derive(Clone, Copy)]
pub struct Site {
    pub start: usize,
    pub end: usize,
}

#[derive(Clone, Copy)]
pub enum Role {
    Value,
    Call,
    Type,
    Binder,
    Write,
}

pub enum Binding<'a> {
    Local(usize),
    /// Entry bindings retain their exact source names. Only helpers may rename locals.
    Entry(&'a [u8]),
    Named(&'a [u8]),
    Linked(Vec<u8>),
    EnumVariant(i64),
    Builtin,
    Invalid,
}

/// Source resolution facts independent of target syntax. The key identifies
/// the callable and the actor whose contract is being checked.
pub trait Names {
    type Key: Copy;
    fn method(&self, key: Self::Key, site: Site) -> Option<dispatch::Method>;
    fn receiver(&self, key: Self::Key, site: Site) -> dispatch::Receiver;
    fn binding(&self, key: Self::Key, site: Site, role: Role) -> Binding<'_>;
    fn local_name(&self, key: Self::Key, id: usize) -> Option<&[u8]>;
    fn co_spent(&self, key: Self::Key, site: Site) -> bool;
    fn actor_field(&self, key: Self::Key, site: Site) -> bool;
    fn cast_name(&self, key: Self::Key, site: Site) -> Option<Vec<u8>>;
    fn p2sh_cast(&self, key: Self::Key, site: Site) -> bool;
    fn dimension(&self, key: Self::Key, site: Site, index: usize) -> Option<&[u8]>;
    /// A value occurrence naming the enum itself, e.g. the base in Move[i].
    fn enum_domain(&self, key: Self::Key, site: Site) -> bool;
    fn enum_type(&self, key: Self::Key, site: Site) -> bool;
    fn state_type(&self, key: Self::Key, site: Site) -> Option<&[u8]>;
}

pub trait Helpers<S>: Functions<S> + Names {
    fn helper(&self, actor: Self::Id, index: usize) -> Result<Self::Key, Self::Error>;
    fn parameter(&self, key: Self::Key, index: usize) -> Option<usize>;
    fn parameter_type(&self, key: Self::Key, index: usize) -> Option<DeclaredType<'_>>;
    fn result_type(&self, key: Self::Key) -> Option<DeclaredType<'_>>;
}

pub struct Binder<'a> {
    pub name: &'a [u8],
    pub site: Site,
    pub field: &'a [u8],
}

/// Supplemental payloads of individual nodes. Statement structure comes
/// from Syntax and the expression constructor and children come from Tree.
pub trait Terms: access::Syntax {
    fn term_site(&self, expression: &Self::E) -> Site;
    fn type_base<'a>(&self, ty: &'a Self::Type) -> TypeBase<'a>;
    fn type_dimension<'a>(&self, ty: &'a Self::Type, index: usize) -> Option<Dimension<'a>>;
    fn tuple_member<'a>(&self, ty: &'a Self::Type, index: usize) -> Option<&'a Self::Type>;
}

pub trait Values: Terms {
    type Func;
    fn param_type<'a>(&self, function: &'a Self::Func, index: usize) -> Option<&'a Self::Type>;
    fn return_type<'a>(&self, function: &'a Self::Func, index: usize) -> Option<&'a Self::Type>;
    fn binder<'a>(&self, statement: &'a Self::S, index: usize) -> Option<Binder<'a>>;
    fn binder_type<'a>(&self, statement: &'a Self::S, index: usize) -> Option<(&'a Self::Type, Site)>;
    fn call<'a>(&self, statement: &'a Self::S) -> Option<(&'a [u8], Site)>;
    fn structure<'a>(&self, statement: &'a Self::S) -> Option<(&'a [u8], Site)>;
    fn assignment<'a>(&self, statement: &'a Self::S) -> Option<(&'a [u8], Site)>;
    fn modifier<'a>(&self, statement: &'a Self::S, index: usize) -> Option<&'a [u8]>;
}

struct Local {
    source: usize,
    target: Vec<u8>,
}

/// In-scope pairs of source identities and target names. Slots discarded
/// when leaving a block can be reused by later declarations.
pub struct Scope {
    environment: Option<access::Environment>,
    locals: Vec<Local>,
    pub(super) used: usize,
}

impl Scope {
    /// A helper has no transaction handles. Entry code can also access
    /// resolved input and output slots and names from its declarations.
    pub fn entry(environment: access::Environment) -> Self {
        Self { environment: Some(environment), ..Self::new() }
    }

    pub fn new() -> Self {
        Self { environment: None, locals: Vec::new(), used: 0 }
    }

    /// Map a source binding identity to its corresponding target declaration.
    pub fn bind(&mut self, source: usize, name: &[u8]) {
        let local = Local { source, target: copy_name(name) };
        if self.used == self.locals.len() {
            self.locals.push(local);
        } else {
            self.locals[self.used] = local;
        }
        self.used += 1;
    }
}

impl Default for Scope {
    fn default() -> Self {
        Self::new()
    }
}

/// Sil references select the latest in-scope declaration of their spelling.
fn local(scope: &Scope, name: &[u8]) -> Option<usize> {
    let mut i = scope.used;
    let mut found = None;
    while i != 0 && found.is_none() {
        i -= 1;
        if same_name(&scope.locals[i].target, name) {
            found = Some(scope.locals[i].source);
        }
    }
    found
}

fn same_name(bound: &[u8], actual: &[u8]) -> bool {
    bound == actual
}

/// Preserve declaration collisions that the Sil compiler diagnoses, while
/// allowing a consistently renamed declaration and its uses.
fn declare<M: Names>(model: &M, key: M::Key, scope: &mut Scope, source: usize, target: &[u8]) -> bool {
    let Some(name) = model.local_name(key, source) else { return false };
    if !same_shadowing(model, key, scope, name, target) {
        return false;
    }
    scope.bind(source, target);
    true
}

fn same_shadowing<M: Names>(model: &M, key: M::Key, scope: &Scope, name: &[u8], target: &[u8]) -> bool {
    let mut i = 0;
    while i < scope.used && same_collision(model, key, &scope.locals[i], name, target) {
        i += 1;
    }
    i == scope.used
}

fn same_collision<M: Names>(model: &M, key: M::Key, previous: &Local, name: &[u8], target: &[u8]) -> bool {
    let Some(source) = model.local_name(key, previous.source) else { return false };
    (source == name) == same_name(&previous.target, target)
}

fn same_reference(binding: Binding<'_>, source: &[u8], target: &[u8], scope: &Scope) -> bool {
    match binding {
        Binding::Local(id) => match local(scope, target) {
            Some(found) => id == found,
            None => false,
        },
        Binding::Entry(name) => source == name && target == name,
        Binding::Named(name) => name == target && local(scope, target).is_none(),
        Binding::Linked(name) => same_name(&name, target) && local(scope, target).is_none(),
        Binding::Builtin => source == target && local(scope, target).is_none(),
        _ => false,
    }
}

const COV_ID: &[u8] = b"cov_id";
const P2SH: &[u8] = b"p2sh";
const BYTE32: &[u8] = b"byte[32]";

fn nominal(name: &[u8]) -> bool {
    name == COV_ID || name == P2SH
}

pub fn check<A: Syntax, V: Values<S = A::S, E = A::E, Func = A::Func>, M: Helpers<A::S>>(
    a: &A,
    v: &V,
    model: &M,
    contracts: &impl Contracts<A::Contract, M::Id, M::Error>,
) -> Result<(), Error<M::Id, M::Error>> {
    let mut i = 0;
    while i < model.app().actor_count {
        let Some((id, _)) = model.actor(i) else { return Err(Error::App("missing actor for helper value validation")) };
        let contract = match contracts.contract(id) {
            Ok(c) => c,
            Err(e) => return Err(Error::Lookup(e)),
        };
        match actor(a, v, model, id, contract) {
            Ok(()) => i += 1,
            Err(e) => return Err(e),
        }
    }
    Ok(())
}

pub fn actor<A: Syntax, V: Values<S = A::S, E = A::E, Func = A::Func>, M: Helpers<A::S>>(
    a: &A,
    v: &V,
    model: &M,
    id: M::Id,
    contract: &A::Contract,
) -> Result<(), Error<M::Id, M::Error>> {
    let count = match model.count(id) {
        Ok(n) => n,
        Err(e) => return Err(Error::Lookup(e)),
    };
    let functions = a.funcs(contract);
    if functions.len() < count {
        return Err(Error::Actor(id, "missing helper for value validation"));
    }
    let mut i = 0;
    while i < count {
        match helper(a, v, model, id, &functions[i], i) {
            Ok(()) => i += 1,
            Err(e) => return Err(e),
        }
    }
    Ok(())
}

fn helper<A: Syntax, V: Values<S = A::S, E = A::E, Func = A::Func>, M: Helpers<A::S>>(
    a: &A,
    v: &V,
    model: &M,
    id: M::Id,
    target: &A::Func,
    index: usize,
) -> Result<(), Error<M::Id, M::Error>> {
    let source = match model.function(id, index) {
        Ok(f) => f,
        Err(e) => return Err(Error::Lookup(e)),
    };
    let key = match model.helper(id, index) {
        Ok(k) => k,
        Err(e) => return Err(Error::Lookup(e)),
    };
    let mut scope = Scope::new();
    if source.name != a.func_name(target)
        || source.params != a.params_len(target)
        || !signature(a, v, model, key, (source.params, source.returns), target, &mut scope)
    {
        return Err(Error::Actor(id, "authored helper parameter or return type does not match Sil"));
    }
    if !block(a, v, model, key, &mut scope, source.body, a.body(target)) {
        return Err(Error::Actor(id, "authored helper value does not match Sil"));
    }
    Ok(())
}

fn parameter<A: Syntax, V: Values<S = A::S, E = A::E, Func = A::Func>, M: Helpers<A::S>>(
    a: &A,
    v: &V,
    model: &M,
    key: M::Key,
    i: usize,
    target: &A::Func,
    scope: &mut Scope,
) -> bool {
    let Some(source) = model.parameter(key, i) else { return false };
    let Some((name, _)) = a.param(target, i) else { return false };
    let Some(expected) = model.parameter_type(key, i) else { return false };
    let Some(ty) = v.param_type(target, i) else { return false };
    types::declared(v, expected, ty) && declare(model, key, scope, source, name)
}

fn signature<A: Syntax, V: Values<S = A::S, E = A::E, Func = A::Func>, M: Helpers<A::S>>(
    a: &A,
    v: &V,
    model: &M,
    key: M::Key,
    arity: (usize, usize),
    target: &A::Func,
    scope: &mut Scope,
) -> bool {
    let (params, returns) = arity;
    let mut i = 0;
    while i < params && parameter(a, v, model, key, i, target, scope) {
        i += 1;
    }
    if i != params {
        return false;
    }
    match returns {
        0 => model.result_type(key).is_none() && v.return_type(target, 0).is_none(),
        1 => {
            let Some(expected) = model.result_type(key) else { return false };
            let Some(ty) = v.return_type(target, 0) else { return false };
            types::declared(v, expected, ty) && v.return_type(target, 1).is_none()
        }
        _ => false,
    }
}

fn copy_name(name: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < name.len() {
        out.push(name[i]);
        i += 1;
    }
    out
}
