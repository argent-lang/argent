//! Correspondence for handle and authored-state expressions in entry bodies.
//! The environment records resolved identities and layouts. Syntax is borrowed
//! independently from the source and retained trees.

use super::terms::{Kind, Tree};
use crate::ast::{Expr, Read, Stmt, Ty};
use alloc::vec::Vec;

mod digest;
mod range;
mod state;

pub use digest::check_digest_body;
pub use range::{check_dispatch_input, check_index_body};

pub type Name = Vec<u8>;
pub type Site = (usize, usize);

pub trait Syntax: Tree {
    fn site(&self, e: &Self::E) -> Site;
    /// Position of the type name in a constructor or typed array literal.
    fn type_site(&self, e: &Self::E) -> Option<usize>;
    /// Nominal type name and dimension count of one array literal.
    fn array_nominal<'a>(&self, e: &'a Self::E) -> Option<(&'a [u8], usize)>;
    fn array_dimension<'a>(&self, e: &'a Self::E, index: usize) -> Option<Dimension<'a>>;
}

pub enum Dimension<'a> {
    Dynamic,
    Inferred,
    Fixed(usize),
    Constant(&'a [u8]),
}

pub struct Parameter<'a> {
    pub name: &'a [u8],
    pub primitive: Ty,
    pub nominal: Option<&'a [u8]>,
}

pub struct HelperHead<'a> {
    pub name: &'a [u8],
    pub entrypoint: bool,
    pub attributes: usize,
    pub arity: usize,
    pub scalar_return: Option<Ty>,
}

pub trait Helpers: Tree {
    type Function;
    fn helper_head<'a>(&self, f: &'a Self::Function) -> HelperHead<'a>;
    fn helper_parameter<'a>(&self, f: &'a Self::Function, index: usize) -> Option<Parameter<'a>>;
    fn helper_body<'a>(&self, f: &'a Self::Function) -> &'a [Self::S];
}

#[derive(Default)]
pub struct Environment {
    /// Input zero is the active input.
    pub inputs: Vec<Input>,
    pub input_sites: Vec<(Site, usize)>,
    pub active_fields: Vec<(Site, Name)>,
    pub locals: Vec<(Site, usize)>,
    pub outputs: Vec<Output>,
    pub states: Vec<State>,
    pub digest_sites: Vec<(Site, usize)>,
    pub type_sites: Vec<(usize, usize)>,
    pub dimensions: Vec<((usize, usize), Name)>,
}

pub struct Input {
    pub state: usize,
    pub authored: bool,
    pub origin: InputOrigin,
    pub fields: Vec<InputField>,
    pub range: Option<InputRange>,
}

pub enum InputOrigin {
    Active,
    External { index: Name, binding: Name, reads_state: bool, direct_type: bool },
}

pub struct InputField {
    pub name: Name,
    pub access: FieldAccess,
    /// Name of the field cache for ranges whose complete state is unavailable.
    pub cache: Name,
}

pub enum FieldAccess {
    Unavailable,
    Physical(Name),
    Opened { state: usize, components: Vec<(Name, Name)> },
}

pub struct InputRange {
    pub position: Range,
    pub current: bool,
    pub covenant: Name,
    pub authored_cache: Name,
}

pub struct Output {
    pub local: usize,
    /// Absent for a bare emit. Otherwise the member of the group's outputs.
    pub member: Option<Name>,
    pub location: OutputLocation,
}

pub enum OutputLocation {
    Single(Name),
    Dynamic(Name),
    Authorized(Range),
    Observed { range: Range, covenant: Name },
    Spawned { range: Range, indices: Name },
}

pub struct Range {
    pub count: Name,
    pub minimum: i64,
    pub start: i64,
}

pub struct State {
    pub sil_name: Name,
    pub digest_helper: Name,
    /// Storage declaration order, including virtual slots.
    pub fields: Vec<StateField>,
}

pub struct StateField {
    pub name: Name,
    pub packing: Packing,
    pub slot: Slot,
}

pub enum Slot {
    Direct,
    Expanded(usize),
    Virtual,
}

pub enum Packing {
    Int,
    Temporal,
    Bool,
    Bytes,
    Unsupported,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Input,
    Output,
    State,
    Digest,
    Index,
}

/// A successful rewrite with the remaining expression comparisons and any
/// generated helper definitions needed to justify the rewrite.
pub struct Matched<'a, E> {
    /// A pair nested within a rewrite, such as its checked index.
    pub pair: Option<(&'a E, &'a E)>,
    /// Paired child positions for constructors whose labels were checked.
    pub child_pairs: Vec<(usize, usize)>,
    pub checked_index_helper: bool,
    pub digest_helper: Option<usize>,
}

impl<E> Matched<'_, E> {
    fn new() -> Self {
        Self { pair: None, child_pairs: Vec::new(), checked_index_helper: false, digest_helper: None }
    }
}

/// Read a pair selected by [Matched::child_pairs] from the original nodes.
pub fn child_pair<'a, A: Tree>(a: &A, source: &'a A::E, target: &'a A::E, positions: (usize, usize)) -> Option<(&'a A::E, &'a A::E)> {
    let (i, j) = positions;
    let (_, left) = take!(a.child(source, i));
    let (_, right) = take!(a.child(target, j));
    Some((left, right))
}

macro_rules! shape {
    ($a:expr, $e:expr, $kind:ident, $arity:expr) => {{
        let head = $a.head($e);
        matches!(head.kind, Kind::$kind) && head.arity == $arity
    }};
}

macro_rules! take {
    ($e:expr) => {
        match $e {
            Some(value) => value,
            None => return None,
        }
    };
}

use shape;
use take;

/// Recognize one access or state rewrite. `Ok(None)` leaves the node to the
/// general expression checker. A recognized but incorrect rewrite is an error.
pub fn check<'a, A: Syntax>(a: &A, env: &Environment, source: &'a A::E, target: &'a A::E) -> Result<Option<Matched<'a, A::E>>, Error> {
    let head = a.head(source);
    match head.kind {
        Kind::Call if same_name(head.name, b"state") => checked(state::state(a, env, source, target), Error::State),
        Kind::Call if same_name(head.name, b"digest") => checked(digest::digest(a, env, source, target), Error::Digest),
        Kind::Struct | Kind::New | Kind::Array => {
            let Some(id) = state::bound_type(a, env, source) else { return Ok(None) };
            checked(state::constructor(a, env, id, source, target), Error::State)
        }
        Kind::Field => field(a, env, source, target),
        Kind::Ident => {
            if let Some(name) = active_field(a, env, source) {
                let Some(input) = active_input(env) else { return Err(Error::Input) };
                if let Some(slot) = find_field(input, name) {
                    return atom(state::projection(a, env, input, slot, target), Error::Input);
                }
                if state::virtual_field(env, input, name) {
                    return Err(Error::Input);
                }
            }
            if is_ranged(input(a, env, source)) {
                return Err(Error::Input);
            }
            Ok(None)
        }
        Kind::Length => {
            let Some(handle) = positional(a, source, 0) else { return Err(Error::Index) };
            if let Some(input) = input(a, env, handle)
                && let Some(range) = &input.range
            {
                return atom(ident(a, target, &range.position.count), Error::Input);
            }
            if let Some(output) = range::output(a, env, handle)
                && let Some(range) = range::output_range(&output.location)
            {
                return atom(ident(a, target, &range.count), Error::Output);
            }
            Ok(None)
        }
        Kind::Index => {
            let Some(handle) = positional(a, source, 0) else { return Err(Error::Index) };
            if is_ranged(input(a, env, handle)) {
                return Err(Error::Input);
            }
            Ok(None)
        }
        _ => Ok(None),
    }
}

fn field<'a, A: Syntax>(a: &A, env: &Environment, source: &'a A::E, target: &'a A::E) -> Result<Option<Matched<'a, A::E>>, Error> {
    let name = a.head(source).name;
    let Some(handle) = positional(a, source, 0) else { return Err(Error::Input) };
    if let Some(binding) = opened_component(a, env, handle, name) {
        return atom(ident(a, target, binding), Error::Input);
    }
    match indexed(a, handle) {
        Some((array, index)) => ranged_field(a, env, name, array, index, target),
        None => match range::output(a, env, handle) {
            Some(output) => singleton_output(a, output, name, target),
            None => singleton_input(a, env, name, handle, target),
        },
    }
}

fn opened_component<'a, A: Syntax>(a: &A, env: &'a Environment, handle: &A::E, name: &[u8]) -> Option<&'a Name> {
    let opened = take!(active_field(a, env, handle));
    let active = take!(active_input(env));
    let slot = take!(find_field(active, opened));
    match &slot.access {
        FieldAccess::Opened { components, .. } => lookup_name(components, name),
        _ => None,
    }
}

fn ranged_field<'a, A: Syntax>(
    a: &A,
    env: &Environment,
    name: &[u8],
    array: &A::E,
    index: &'a A::E,
    target: &'a A::E,
) -> Result<Option<Matched<'a, A::E>>, Error> {
    if let Some(input) = input(a, env, array)
        && let Some(range) = &input.range
    {
        return checked(range::input_field(a, input, range, name, index, target), Error::Input);
    }
    if !same_name(name, b"value") {
        return Ok(None);
    }
    let Some(output) = range::output(a, env, array) else { return Ok(None) };
    match output.location {
        OutputLocation::Single(_) | OutputLocation::Dynamic(_) => Ok(None),
        _ => checked(range::output_value(a, &output.location, index, target), Error::Output),
    }
}

const VALUE: &[u8] = b"value";
const SCRIPT_PUB_KEY: &[u8] = b"scriptPubKey";

fn singleton_output<'a, A: Tree>(a: &A, output: &Output, name: &[u8], target: &'a A::E) -> Result<Option<Matched<'a, A::E>>, Error> {
    match &output.location {
        OutputLocation::Single(index) => {
            if name == VALUE {
                atom(output_value(a, target, index), Error::Output)
            } else {
                Ok(None)
            }
        }
        OutputLocation::Dynamic(index) => {
            if name == VALUE {
                atom(output_value(a, target, index), Error::Output)
            } else if name == SCRIPT_PUB_KEY {
                atom(output_script(a, target, index), Error::Output)
            } else {
                Ok(None)
            }
        }
        _ => Ok(None),
    }
}

fn output_value<A: Tree>(a: &A, target: &A::E, index: &[u8]) -> bool {
    match a.expr(target) {
        Expr::Indexed(Read::OutputValue, value) => ident(a, value, index),
        _ => false,
    }
}

fn output_script<A: Tree>(a: &A, target: &A::E, index: &[u8]) -> bool {
    match a.expr(target) {
        Expr::Indexed(Read::OutputScriptPubKey, value) => ident(a, value, index),
        _ => false,
    }
}

fn singleton_input<'a, A: Syntax>(
    a: &A,
    env: &Environment,
    name: &[u8],
    handle: &A::E,
    target: &'a A::E,
) -> Result<Option<Matched<'a, A::E>>, Error> {
    let Some(input) = input(a, env, handle) else { return Ok(None) };
    if input.range.is_some() || same_name(name, b"state") {
        return Err(Error::Input);
    }
    let slot = find_field(input, name);
    if matches!(input.origin, InputOrigin::Active) {
        if let Some(slot) = slot {
            return atom(state::projection(a, env, input, slot, target), Error::Input);
        }
        if state::virtual_field(env, input, name) {
            return Err(Error::Input);
        }
    }
    if same_name(name, b"value") || same_name(name, b"cov_id") {
        let shape =
            if same_name(name, b"value") { shape!(a, target, InputValue, 1) } else { call(a, target, b"OpInputCovenantId", 1) };
        let Some(index) = positional(a, target, 0) else { return Err(Error::Input) };
        return atom(shape && input_index(a, input, index), Error::Input);
    }
    if let Some(slot) = slot {
        return atom(state::projection(a, env, input, slot, target), Error::Input);
    }
    if input.authored && !state::virtual_field(env, input, name) { Ok(None) } else { Err(Error::Input) }
}

fn single_result<'a, A: Tree>(a: &A, statement: &'a A::S) -> Option<&'a A::E> {
    match a.stmt(statement) {
        Stmt::Return => {
            if a.operand(statement, 1).is_some() {
                None
            } else {
                a.operand(statement, 0)
            }
        }
        _ => None,
    }
}

fn checked<E>(value: Option<Matched<'_, E>>, error: Error) -> Result<Option<Matched<'_, E>>, Error> {
    match value {
        Some(value) => Ok(Some(value)),
        None => Err(error),
    }
}

fn atom<'a, E>(ok: bool, error: Error) -> Result<Option<Matched<'a, E>>, Error> {
    if ok { Ok(Some(Matched::new())) } else { Err(error) }
}

fn ident<A: Tree>(a: &A, e: &A::E, name: &[u8]) -> bool {
    let head = a.head(e);
    matches!(head.kind, Kind::Ident) && head.arity == 0 && head.name == name
}

fn call<A: Tree>(a: &A, e: &A::E, name: &[u8], arity: usize) -> bool {
    let head = a.head(e);
    matches!(head.kind, Kind::Call) && head.arity == arity && head.name == name
}

fn positional<'a, A: Tree>(a: &A, e: &'a A::E, i: usize) -> Option<&'a A::E> {
    let (label, child) = take!(a.child(e, i));
    if label.is_empty() { Some(child) } else { None }
}

fn child_ident<A: Tree>(a: &A, e: &A::E, i: usize, name: &[u8]) -> bool {
    match positional(a, e, i) {
        Some(child) => ident(a, child, name),
        None => false,
    }
}

fn indexed<'a, A: Tree>(a: &A, e: &'a A::E) -> Option<(&'a A::E, &'a A::E)> {
    if !shape!(a, e, Index, 2) {
        return None;
    }
    Some((take!(positional(a, e, 0)), take!(positional(a, e, 1))))
}

fn input_index<A: Tree>(a: &A, ref_input: &Input, e: &A::E) -> bool {
    match &ref_input.origin {
        InputOrigin::Active => shape!(a, e, ActiveInputIndex, 0),
        InputOrigin::External { index, .. } => ident(a, e, index),
    }
}

fn active_input(env: &Environment) -> Option<&Input> {
    if env.inputs.is_empty() { None } else { Some(&env.inputs[0]) }
}

fn find_field<'a>(input: &'a Input, name: &[u8]) -> Option<&'a InputField> {
    let mut i = 0;
    while i < input.fields.len() && !same_name(&input.fields[i].name, name) {
        i += 1;
    }
    input.fields.get(i)
}

fn input<'a, A: Syntax>(a: &A, env: &'a Environment, e: &A::E) -> Option<&'a Input> {
    if !matches!(a.head(e).kind, Kind::Ident | Kind::Field) {
        return None;
    }
    let id = take!(site_lookup(&env.input_sites, a.site(e)));
    env.inputs.get(*id)
}

fn is_ranged(input: Option<&Input>) -> bool {
    match input {
        Some(input) => input.range.is_some(),
        None => false,
    }
}

fn active_field<'a, A: Syntax>(a: &A, env: &'a Environment, e: &A::E) -> Option<&'a Name> {
    site_lookup(&env.active_fields, a.site(e))
}

fn site_lookup<T>(values: &[(Site, T)], site: Site) -> Option<&T> {
    let mut i = 0;
    while i < values.len() {
        let (location, _) = &values[i];
        if location.0 == site.0 && location.1 == site.1 {
            break;
        }
        i += 1;
    }
    match values.get(i) {
        Some((_, value)) => Some(value),
        None => None,
    }
}

fn lookup_name<'a>(values: &'a [(Name, Name)], label: &[u8]) -> Option<&'a Name> {
    let mut i = 0;
    while i < values.len() && !same_name(&values[i].0, label) {
        i += 1;
    }
    match values.get(i) {
        Some((_, value)) => Some(value),
        None => None,
    }
}

fn same_name(left: &[u8], right: &[u8]) -> bool {
    left == right
}
