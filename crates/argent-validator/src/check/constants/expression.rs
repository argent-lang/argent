//! Compare expression trees under bindings of the original source sites.

use alloc::vec::Vec;

use super::{Dim, Syntax, equal, fixed_dim, same_dim};
use crate::check::terms::{Head, Kind};
use crate::generated_names::RESERVED_INTERNAL_AS_CAST_PREFIX;

pub enum Reference {
    Unbound,
    Builtin,
    Name(Vec<u8>),
    EnumType(Vec<u8>),
    EnumVariant(i64),
}

pub enum Cast {
    Unchanged,
    P2sh,
    /// Type spelling after resolving names of array dimension constants.
    BoundType(Vec<u8>),
}

pub trait Resolution<E, Id> {
    fn reference(&self, id: Id, expr: &E) -> Reference;
    fn field_label(&self, id: Id, expr: &E, index: usize) -> Option<Vec<u8>>;
    fn state_type(&self, id: Id, expr: &E) -> Option<Vec<u8>>;
    fn array_builtin(&self, id: Id, expr: &E) -> bool;
    fn dimension(&self, id: Id, expr: &E, index: usize) -> Option<Vec<u8>>;
    fn cast(&self, id: Id, expr: &E) -> Cast;
}

pub fn same<A: Syntax, Id: Copy>(a: &A, resolution: &impl Resolution<A::E, Id>, id: Id, source: &A::E, target: &A::E) -> bool {
    let sh = a.head(source);
    let th = a.head(target);
    match sh.kind {
        Kind::Index => {
            let Some((_, indexed)) = a.child(source, 0) else { return false };
            if enum_type(a, resolution, id, indexed) {
                let Some((_, index)) = a.child(source, 1) else { return false };
                return same(a, resolution, id, index, target);
            }
        }
        Kind::Ident => {
            if let Reference::EnumVariant(ordinal) = resolution.reference(id, source) {
                return matches!(th.kind, Kind::Int) && th.arity == 0 && th.number == ordinal;
            }
        }
        _ => {}
    }
    if sh.kind as u8 != th.kind as u8 || sh.number != th.number || sh.arity != th.arity {
        return false;
    }
    if !same_name(resolution, id, source, &sh, th.name) {
        return false;
    }
    if matches!(sh.kind, Kind::Array) && !same_array(a, resolution, id, source, target) {
        return false;
    }
    same_children(a, resolution, id, source, target, sh.arity)
}

fn enum_type<A: Syntax, Id: Copy>(a: &A, resolution: &impl Resolution<A::E, Id>, id: Id, expr: &A::E) -> bool {
    matches!(a.head(expr).kind, Kind::Ident) && matches!(resolution.reference(id, expr), Reference::EnumType(_))
}

fn same_name<E, Id: Copy>(resolution: &impl Resolution<E, Id>, id: Id, source: &E, head: &Head<'_>, target: &[u8]) -> bool {
    match head.kind {
        Kind::Struct => match resolution.state_type(id, source) {
            Some(name) => equal(&name, target),
            None => equal(head.name, target),
        },
        Kind::New => match resolution.state_type(id, source) {
            Some(name) => equal(&name, target),
            None => reference_name(&resolution.reference(id, source), head.name, target),
        },
        Kind::Call => call_name(resolution, id, source, head, target),
        Kind::Ident | Kind::Field => reference_name(&resolution.reference(id, source), head.name, target),
        _ => equal(head.name, target),
    }
}

fn call_name<E, Id: Copy>(resolution: &impl Resolution<E, Id>, id: Id, source: &E, head: &Head<'_>, target: &[u8]) -> bool {
    let reference = resolution.reference(id, source);
    if matches!(reference, Reference::Builtin) && head.arity == 1 && nominal_cast(head.name) {
        return equal(target, b"byte[32]");
    }
    let prefix = const { RESERVED_INTERNAL_AS_CAST_PREFIX.as_bytes() };
    if starts_with(head.name, prefix) {
        match resolution.cast(id, source) {
            Cast::P2sh => return equal(target, b"byte[32]"),
            Cast::BoundType(spelling) => return suffixed(target, prefix, &spelling),
            Cast::Unchanged => return equal(head.name, target),
        }
    }
    reference_name(&reference, head.name, target)
}

fn nominal_cast(name: &[u8]) -> bool {
    equal(name, b"p2sh") || equal(name, b"cov_id")
}

fn suffixed(text: &[u8], prefix: &[u8], suffix: &[u8]) -> bool {
    if !starts_with(text, prefix) || text.len() - prefix.len() != suffix.len() {
        return false;
    }
    let mut i = 0;
    while i < suffix.len() {
        if text[prefix.len() + i] != suffix[i] {
            return false;
        }
        i += 1;
    }
    true
}

fn reference_name(reference: &Reference, source: &[u8], target: &[u8]) -> bool {
    match reference {
        Reference::Name(name) | Reference::EnumType(name) => equal(name, target),
        _ => equal(source, target),
    }
}

fn starts_with(text: &[u8], prefix: &[u8]) -> bool {
    if prefix.len() > text.len() {
        return false;
    }
    let mut i = 0;
    while i < prefix.len() {
        if text[i] != prefix[i] {
            return false;
        }
        i += 1;
    }
    true
}

fn same_children<A: Syntax, Id: Copy>(
    a: &A,
    resolution: &impl Resolution<A::E, Id>,
    id: Id,
    source: &A::E,
    target: &A::E,
    arity: usize,
) -> bool {
    let mut i = 0;
    while i < arity {
        let Some((source_label, source_child)) = a.child(source, i) else { return false };
        let Some((target_label, target_child)) = a.child(target, i) else { return false };
        let label_matches = match resolution.field_label(id, source, i) {
            Some(name) => equal(&name, target_label),
            None => equal(source_label, target_label),
        };
        if !label_matches || !same(a, resolution, id, source_child, target_child) {
            return false;
        }
        i += 1;
    }
    true
}

fn same_array<A: Syntax, Id: Copy>(a: &A, resolution: &impl Resolution<A::E, Id>, id: Id, source: &A::E, target: &A::E) -> bool {
    let Some(st) = a.array_type(source) else { return false };
    let Some(tt) = a.array_type(target) else { return false };
    let Some(st) = a.type_view(st) else { return false };
    let Some(tt) = a.type_view(tt) else { return false };
    let p2sh = !st.builtin && equal(&st.base, b"p2sh") && resolution.array_builtin(id, source);
    let offset = if p2sh {
        if !tt.builtin || !equal(&tt.base, b"byte") || tt.dims.is_empty() || !fixed_dim(&tt.dims[0], 32) {
            return false;
        }
        1
    } else {
        let base_matches = match resolution.state_type(id, source) {
            Some(name) => !tt.builtin && equal(&name, &tt.base),
            None => st.builtin == tt.builtin && equal(&st.base, &tt.base),
        };
        if !base_matches {
            return false;
        }
        0
    };
    if tt.dims.len() - offset != st.dims.len() {
        return false;
    }
    let mut i = 0;
    while i < st.dims.len() {
        let expected = &st.dims[i];
        let actual = &tt.dims[offset + i];
        let valid = if matches!(expected, Dim::Constant(_)) {
            match resolution.dimension(id, source, i) {
                Some(name) => named_dimension(actual, &name),
                None => same_dim(expected, actual),
            }
        } else {
            same_dim(expected, actual)
        };
        if !valid {
            return false;
        }
        i += 1;
    }
    true
}

fn named_dimension(dim: &Dim, name: &[u8]) -> bool {
    if let Dim::Constant(value) = dim { equal(value, name) } else { false }
}
