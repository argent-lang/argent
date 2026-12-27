//! Exact ordered correspondence for a retained contract's constants.

use alloc::vec::Vec;

use super::terms::Tree;
use crate::ast::bytes;

mod expression;
pub use expression::{Cast, Reference, Resolution};

pub enum Dim {
    Dynamic,
    Inferred,
    Fixed(usize),
    Constant(Vec<u8>),
}

/// A primitive and a custom type with the same spelling are distinct.
pub struct Type {
    pub base: Vec<u8>,
    pub builtin: bool,
    pub dims: Vec<Dim>,
}

pub struct Constant<'a, E> {
    pub name: &'a [u8],
    pub ty: Type,
    pub expr: &'a E,
}

pub trait Syntax: Tree {
    type Contract;
    fn constants_len(&self, contract: &Self::Contract) -> usize;
    fn constant<'a>(&self, contract: &'a Self::Contract, index: usize) -> Option<Constant<'a, Self::E>>;
    fn type_view(&self, ty: &Self::Type) -> Option<Type>;
}

pub struct StateType {
    pub name: Vec<u8>,
    pub dim: Option<Dim>,
}

pub struct Shared<Id, E> {
    pub id: Id,
    pub name: Vec<u8>,
    pub authored_type: Type,
    pub actor_handle: bool,
    pub actor_enum: bool,
    pub state: Option<StateType>,
    pub expr: E,
}

pub struct Target {
    pub fixed_name: Vec<u8>,
    pub kind: TargetKind,
}

pub enum TargetKind {
    /// Fixed classification from the completed in-app layout.
    Local {
        fixed: bool,
    },
    Linked {
        template_name: Vec<u8>,
        hash: Vec<u8>,
        spk: Option<Vec<u8>>,
    },
}

pub struct InputUse {
    pub target: usize,
    pub same_covenant: bool,
}

pub struct EntryUses {
    pub inputs: Vec<InputUse>,
    /// Static outputs of existing and genesis covenants.
    pub foreign_outputs: Vec<usize>,
    /// Concrete current-covenant successors selected by the entry's routes.
    pub successors: Vec<usize>,
    /// Targets of explicit fixed input bindings.
    pub fixed_inputs: Vec<usize>,
}

pub struct Source<'a, Id, E> {
    pub shared: &'a [Shared<Id, E>],
    /// Bound identity order, with local declarations before linked actors.
    pub targets: &'a [Target],
    pub current_actor: usize,
    pub local_count: usize,
    /// Resolved linked actor values used in global or actor-local expressions.
    pub actor_values: &'a [usize],
    pub entries: &'a [EntryUses],
    pub prefix_name: &'a [u8],
    pub suffix_name: &'a [u8],
}

#[derive(Clone, Copy)]
pub struct Layout {
    pub bytecode_len: usize,
    pub state_offset: usize,
    pub state_len: usize,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Constant(usize),
    ExtraConstant(usize),
    Target,
    Layout,
}

pub fn check<A: Syntax, Id: Copy>(
    a: &A,
    resolution: &impl Resolution<A::E, Id>,
    source: &Source<'_, Id, A::E>,
    contract: &A::Contract,
    layout: Layout,
) -> Result<(), Error> {
    let at = check_shared(a, resolution, source.shared, contract)?;
    let needs = needs(source)?;
    let at = check_imports(a, source.targets, contract, &needs.imports, at)?;
    let mut at = check_fixed(a, source.targets, contract, &needs.fixed, at)?;

    if needs.current {
        let Some((prefix, suffix)) = layout_lengths(layout) else { return Err(Error::Layout) };
        if !byte_constant(a, contract, at, source.prefix_name, &prefix) {
            return Err(Error::Constant(at));
        }
        at += 1;
        if !byte_constant(a, contract, at, source.suffix_name, &suffix) {
            return Err(Error::Constant(at));
        }
        at += 1;
    }
    if a.constants_len(contract) != at {
        return Err(Error::ExtraConstant(at));
    }
    Ok(())
}

fn check_shared<A: Syntax, Id: Copy>(
    a: &A,
    resolution: &impl Resolution<A::E, Id>,
    shared: &[Shared<Id, A::E>],
    contract: &A::Contract,
) -> Result<usize, Error> {
    let mut at = 0;
    while at < shared.len() {
        if !shared_constant(a, resolution, &shared[at], contract, at) {
            return Err(Error::Constant(at));
        }
        at += 1;
    }
    Ok(at)
}

fn check_imports<A: Syntax>(
    a: &A,
    targets: &[Target],
    contract: &A::Contract,
    needed: &[bool],
    mut at: usize,
) -> Result<usize, Error> {
    let mut i = 0;
    while i < needed.len() {
        if needed[i] {
            let TargetKind::Linked { template_name, hash, .. } = &targets[i].kind else { return Err(Error::Target) };
            if hash.len() != 32 || !byte_constant(a, contract, at, template_name, hash) {
                return Err(Error::Constant(at));
            }
            at += 1;
        }
        i += 1;
    }
    Ok(at)
}

struct Needs {
    imports: Vec<bool>,
    fixed: Vec<bool>,
    current: bool,
}

fn needs<Id, E>(source: &Source<'_, Id, E>) -> Result<Needs, Error> {
    let mut needs = Needs { imports: flags(source.targets.len()), fixed: flags(source.targets.len()), current: false };
    if !mark(&mut needs.imports, source.actor_values) {
        return Err(Error::Target);
    }
    if !read_entries(source.targets, source.current_actor, source.local_count, source.entries, &mut needs) {
        return Err(Error::Target);
    }
    Ok(needs)
}

fn read_entries(targets: &[Target], actor: usize, local_count: usize, entries: &[EntryUses], needs: &mut Needs) -> bool {
    let mut i = 0;
    while i < entries.len() {
        if !read_entry(targets, actor, local_count, &entries[i], needs) {
            return false;
        }
        i += 1;
    }
    true
}

fn flags(len: usize) -> Vec<bool> {
    let mut flags = Vec::with_capacity(len);
    let mut i = 0;
    while i < len {
        flags.push(false);
        i += 1;
    }
    flags
}

fn read_entry(targets: &[Target], actor: usize, local_count: usize, entry: &EntryUses, needs: &mut Needs) -> bool {
    read_inputs(targets, actor, local_count, &entry.inputs, needs)
        && read_targets(targets, actor, &entry.foreign_outputs, &mut needs.imports, false)
        && read_targets(targets, actor, &entry.successors, &mut needs.fixed, true)
        && mark(&mut needs.fixed, &entry.fixed_inputs)
}

fn read_inputs(targets: &[Target], actor: usize, local_count: usize, inputs: &[InputUse], needs: &mut Needs) -> bool {
    let mut i = 0;
    while i < inputs.len() {
        let input = &inputs[i];
        if input.target >= targets.len() {
            return false;
        }
        let target = &targets[input.target];
        if linked(target) {
            needs.imports[input.target] = true;
        } else if input.target == actor {
            needs.current = local_count > 1;
        } else if input.same_covenant && local_fixed(target) {
            needs.fixed[input.target] = true;
        }
        i += 1;
    }
    true
}

fn read_targets(table: &[Target], actor: usize, targets: &[usize], needed: &mut [bool], successors: bool) -> bool {
    let mut i = 0;
    while i < targets.len() {
        let target = targets[i];
        if target >= table.len() {
            return false;
        }
        let needed_here = if successors { target != actor && local_fixed(&table[target]) } else { linked(&table[target]) };
        if needed_here {
            needed[target] = true;
        }
        i += 1;
    }
    true
}

fn linked(target: &Target) -> bool {
    matches!(target.kind, TargetKind::Linked { .. })
}

fn local_fixed(target: &Target) -> bool {
    if let TargetKind::Local { fixed } = &target.kind { *fixed } else { false }
}

fn check_fixed<A: Syntax>(a: &A, targets: &[Target], contract: &A::Contract, needed: &[bool], mut at: usize) -> Result<usize, Error> {
    let mut i = 0;
    while i < needed.len() {
        if needed[i] {
            let item = &targets[i];
            let valid = match &item.kind {
                // The existing fixed gate checks the type and value against
                // the compiled in-app target. Here we check its unique slot.
                TargetKind::Local { .. } => constant_name(a, contract, at, &item.fixed_name),
                TargetKind::Linked { spk: Some(spk), .. } => byte_constant(a, contract, at, &item.fixed_name, spk),
                TargetKind::Linked { spk: None, .. } => return Err(Error::Target),
            };
            if !valid {
                return Err(Error::Constant(at));
            }
            at += 1;
        }
        i += 1;
    }
    Ok(at)
}

fn mark(needed: &mut [bool], targets: &[usize]) -> bool {
    let mut i = 0;
    while i < targets.len() {
        let target = targets[i];
        if target >= needed.len() {
            return false;
        }
        needed[target] = true;
        i += 1;
    }
    true
}

fn layout_lengths(layout: Layout) -> Option<([u8; 4], [u8; 4])> {
    let Some(end) = layout.state_offset.checked_add(layout.state_len) else { return None };
    if end > layout.bytecode_len {
        return None;
    }
    let suffix = layout.bytecode_len - end;
    if layout.state_offset > i32::MAX as usize || suffix > i32::MAX as usize {
        return None;
    }
    Some((length_bytes(layout.state_offset), length_bytes(suffix)))
}

fn length_bytes(len: usize) -> [u8; 4] {
    [len as u8, (len >> 8) as u8, (len >> 16) as u8, (len >> 24) as u8]
}

fn shared_constant<A: Syntax, Id: Copy>(
    a: &A,
    resolution: &impl Resolution<A::E, Id>,
    source: &Shared<Id, A::E>,
    contract: &A::Contract,
    at: usize,
) -> bool {
    let Some(actual) = a.constant(contract, at) else { return false };
    equal(&source.name, actual.name)
        && shared_type(source, &actual.ty)
        && expression::same(a, resolution, source.id, &source.expr, actual.expr)
}

fn shared_type<Id, E>(source: &Shared<Id, E>, target: &Type) -> bool {
    if let Some(state) = &source.state {
        return !target.builtin
            && equal(&state.name, &target.base)
            && match &state.dim {
                None => target.dims.is_empty(),
                Some(dim) => target.dims.len() == 1 && same_dim(dim, &target.dims[0]),
            };
    }
    let ty = &source.authored_type;
    let base: &[u8] = &ty.base;
    let nominal = source.actor_handle || (!ty.builtin && (equal(base, b"cov_id") || equal(base, b"p2sh")));
    if nominal {
        return target.builtin
            && equal(&target.base, b"byte")
            && !target.dims.is_empty()
            && fixed_dim(&target.dims[0], 32)
            && same_dims(&ty.dims, &target.dims, 1);
    }
    let expected: &[u8] = if source.actor_enum { b"int" } else { base };
    target.builtin == (ty.builtin || source.actor_enum) && equal(&target.base, expected) && same_dims(&ty.dims, &target.dims, 0)
}

fn constant_name<A: Syntax>(a: &A, contract: &A::Contract, at: usize, expected: &[u8]) -> bool {
    let Some(item) = a.constant(contract, at) else { return false };
    equal(item.name, expected)
}

fn byte_constant<A: Syntax>(a: &A, contract: &A::Contract, at: usize, expected_name: &[u8], expected: &[u8]) -> bool {
    let Some(item) = a.constant(contract, at) else { return false };
    if !equal(item.name, expected_name) {
        return false;
    }
    let Some(actual) = bytes(a, item.expr) else { return false };
    let ty = item.ty;
    ty.builtin && equal(&ty.base, b"byte") && ty.dims.len() == 1 && fixed_dim(&ty.dims[0], actual.len()) && equal(&actual, expected)
}

fn same_dims(source: &[Dim], target: &[Dim], offset: usize) -> bool {
    if offset > target.len() || source.len() != target.len() - offset {
        return false;
    }
    let mut i = 0;
    while i < source.len() {
        if !same_dim(&source[i], &target[offset + i]) {
            return false;
        }
        i += 1;
    }
    true
}

fn same_dim(source: &Dim, target: &Dim) -> bool {
    match (source, target) {
        (Dim::Dynamic, Dim::Dynamic) | (Dim::Inferred, Dim::Inferred) => true,
        (Dim::Fixed(l), Dim::Fixed(r)) => l == r,
        (Dim::Constant(l), Dim::Constant(r)) => equal(l, r),
        _ => false,
    }
}

fn equal(left: &[u8], right: &[u8]) -> bool {
    left == right
}

fn fixed_dim(dim: &Dim, expected: usize) -> bool {
    if let Dim::Fixed(len) = dim { *len == expected } else { false }
}
