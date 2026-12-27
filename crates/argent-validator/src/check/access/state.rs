use super::{
    Dimension, Environment, FieldAccess, Input, InputField, InputOrigin, Matched, Slot, StateField, Syntax, child_ident, ident,
    indexed, input, positional, site_lookup, take,
};
use crate::check::terms::{Kind, Tree};

pub(super) fn bound_type<A: Syntax>(a: &A, env: &Environment, source: &A::E) -> Option<usize> {
    let site = take!(a.type_site(source));
    let mut i = 0;
    while i < env.type_sites.len() {
        let (location, _) = env.type_sites[i];
        if location == site {
            break;
        }
        i += 1;
    }
    let (_, id) = take!(env.type_sites.get(i));
    Some(*id)
}

pub(super) fn virtual_field(env: &Environment, input: &Input, field: &[u8]) -> bool {
    let Some(state) = env.states.get(input.state) else { return false };
    let mut i = 0;
    while i < state.fields.len() && !super::same_name(&state.fields[i].name, field) {
        i += 1;
    }
    matches!(state.fields.get(i), Some(slot) if matches!(slot.slot, Slot::Virtual))
}

pub(super) fn projection<A: Tree>(a: &A, env: &Environment, input: &Input, field: &InputField, target: &A::E) -> bool {
    match &field.access {
        FieldAccess::Unavailable => false,
        FieldAccess::Physical(name) => match &input.origin {
            InputOrigin::Active => ident(a, target, name),
            InputOrigin::External { binding, reads_state, .. } => {
                let head = a.head(target);
                *reads_state
                    && matches!(head.kind, Kind::Field)
                    && super::same_name(head.name, name)
                    && head.arity == 1
                    && child_ident(a, target, 0, binding)
            }
        },
        FieldAccess::Opened { state, components } => {
            let Some(state) = env.states.get(*state) else { return false };
            let head = a.head(target);
            if !matches!(head.kind, Kind::Struct) || !super::same_name(head.name, &state.sil_name) || head.arity != components.len() {
                return false;
            }
            let mut i = 0;
            while i < components.len() {
                let (name, binding) = &components[i];
                match a.child(target, i) {
                    Some((label, value)) if super::same_name(label, name) && ident(a, value, binding) => i += 1,
                    _ => break,
                }
            }
            i == components.len()
        }
    }
}

pub(super) fn state<'a, A: Syntax>(a: &A, env: &Environment, source: &'a A::E, target: &'a A::E) -> Option<Matched<'a, A::E>> {
    if a.head(source).arity != 1 {
        return None;
    }
    let handle = take!(positional(a, source, 0));
    if let Some((array, index)) = indexed(a, handle)
        && let Some(input) = input(a, env, array)
        && let Some(range) = &input.range
    {
        return super::range::state_item(a, input, range, index, target);
    }
    let input = take!(input(a, env, handle));
    if !input.authored || input.range.is_some() || !complete(a, env, input, target) {
        return None;
    }
    Some(Matched::new())
}

fn complete<A: Tree>(a: &A, env: &Environment, input: &Input, target: &A::E) -> bool {
    if let InputOrigin::External { binding, reads_state: true, direct_type: true, .. } = &input.origin {
        return ident(a, target, binding);
    }
    let Some(state) = env.states.get(input.state) else { return false };
    let head = a.head(target);
    if !matches!(head.kind, Kind::Struct) || !super::same_name(head.name, &state.sil_name) || head.arity != input.fields.len() {
        return false;
    }
    let mut i = 0;
    while i < input.fields.len() {
        let field = &input.fields[i];
        match a.child(target, i) {
            Some((label, value)) if super::same_name(label, &field.name) && projection(a, env, input, field, value) => i += 1,
            _ => break,
        }
    }
    i == input.fields.len()
}

pub(super) fn constructor<'a, A: Syntax>(
    a: &A,
    env: &Environment,
    id: usize,
    source: &'a A::E,
    target: &'a A::E,
) -> Option<Matched<'a, A::E>> {
    let state = take!(env.states.get(id));
    let lhs = a.head(source);
    let rhs = a.head(target);
    if lhs.arity != rhs.arity {
        return None;
    }
    if matches!(lhs.kind, Kind::Array) {
        if !array_type(a, env, &state.sil_name, source, target) {
            return None;
        }
    } else if !super::same_name(rhs.name, &state.sil_name) {
        return None;
    }
    let mut result = Matched::new();
    match (lhs.kind, rhs.kind) {
        (Kind::New, Kind::New) | (Kind::Array, Kind::Array) => {
            let mut i = 0;
            while i < lhs.arity {
                if !same_positional_child(a, source, target, i) {
                    break;
                }
                result.child_pairs.push((i, i));
                i += 1;
            }
            if i != lhs.arity {
                return None;
            }
        }
        (Kind::Struct, Kind::Struct) => {
            let mut i = 0;
            let mut n = 0;
            while i < state.fields.len() {
                let field = &state.fields[i];
                if let Some(j) = source_field_from(a, source, &field.name, 0, lhs.arity) {
                    if !constructor_field(a, source, target, field, j, n) {
                        break;
                    }
                    result.child_pairs.push((j, n));
                    n += 1;
                }
                i += 1;
            }
            if i != state.fields.len() || n != lhs.arity {
                return None;
            }
        }
        _ => return None,
    }
    Some(result)
}

fn array_type<A: Syntax>(a: &A, env: &Environment, name: &[u8], source: &A::E, target: &A::E) -> bool {
    let Some((_, source_dims)) = a.array_nominal(source) else { return false };
    let Some((target_name, target_dims)) = a.array_nominal(target) else { return false };
    let Some(site) = a.type_site(source) else { return false };
    if name != target_name || source_dims != target_dims {
        return false;
    }
    let mut i = 0;
    while i < source_dims && dimension(a, env, site, source, target, i) {
        i += 1;
    }
    i == source_dims
}

fn dimension<A: Syntax>(a: &A, env: &Environment, site: usize, source: &A::E, target: &A::E, i: usize) -> bool {
    match (a.array_dimension(source, i), a.array_dimension(target, i)) {
        (Some(Dimension::Dynamic), Some(Dimension::Dynamic)) | (Some(Dimension::Inferred), Some(Dimension::Inferred)) => true,
        (Some(Dimension::Fixed(left)), Some(Dimension::Fixed(right))) => left == right,
        (Some(Dimension::Constant(left)), Some(Dimension::Constant(right))) => match site_lookup(&env.dimensions, (site, i)) {
            Some(bound) => super::same_name(right, bound),
            None => left == right,
        },
        _ => false,
    }
}

fn same_positional_child<A: Tree>(a: &A, source: &A::E, target: &A::E, index: usize) -> bool {
    positional(a, source, index).is_some() && positional(a, target, index).is_some()
}

fn constructor_field<A: Tree>(a: &A, source: &A::E, target: &A::E, field: &StateField, i: usize, j: usize) -> bool {
    let allowed = match field.slot {
        Slot::Virtual => false,
        Slot::Expanded(_) => named_component(a, source, i),
        Slot::Direct => true,
    };
    if !allowed {
        return false;
    }
    match a.child(target, j) {
        Some((name, _)) => super::same_name(name, &field.name),
        None => false,
    }
}

fn named_component<A: Tree>(a: &A, source: &A::E, index: usize) -> bool {
    let Some((_, value)) = a.child(source, index) else { return false };
    let head = a.head(value);
    match head.kind {
        Kind::Struct => !head.name.is_empty(),
        _ => true,
    }
}

fn source_field_from<A: Tree>(a: &A, source: &A::E, name: &[u8], i: usize, len: usize) -> Option<usize> {
    if i == len {
        return None;
    }
    match a.child(source, i) {
        Some((label, _)) => {
            if label == name {
                Some(i)
            } else {
                source_field_from(a, source, name, i + 1, len)
            }
        }
        None => None,
    }
}
