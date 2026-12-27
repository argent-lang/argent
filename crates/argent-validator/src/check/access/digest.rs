use super::{
    Environment, FieldAccess, HelperHead, Helpers, Input, Matched, Packing, Slot, StateField, Syntax, active_field, call, find_field,
    ident, indexed, input, positional, shape, site_lookup, take,
};
use crate::ast::{Expr, Ty};
use crate::check::terms::{Kind, Tree};
use alloc::vec::Vec;

pub(super) fn digest<'a, A: Syntax>(a: &A, env: &Environment, source: &'a A::E, target: &'a A::E) -> Option<Matched<'a, A::E>> {
    if a.head(source).arity != 1 {
        return None;
    }
    let value = take!(positional(a, source, 0));
    if call(a, value, b"state", 1) {
        let handle = take!(positional(a, value, 0));
        if let Some((array, _)) = indexed(a, handle)
            && let Some(input) = input(a, env, array)
            && input.range.is_some()
        {
            return helper(a, env, input.state, value, target);
        }
        let input = take!(input(a, env, handle));
        if !input.authored || input.range.is_some() {
            return None;
        }
        let state = take!(env.states.get(input.state));
        let payload = take!(hash_payload(a, target));
        if !input_parts(a, env, input, &state.fields, payload) {
            return None;
        }
        return Some(Matched::new());
    }

    let id = *take!(site_lookup(&env.digest_sites, a.site(value)));
    let inline = if shape!(a, value, Ident, 0) {
        match active_field(a, env, value) {
            Some(name) => {
                let active = take!(super::active_input(env));
                let slot = take!(find_field(active, name));
                matches!(slot.access, FieldAccess::Physical(_))
            }
            None => true,
        }
    } else if let Some(name) = active_field(a, env, value)
        && let Some(active) = super::active_input(env)
        && let Some(slot) = find_field(active, name)
    {
        matches!(slot.access, FieldAccess::Physical(_))
    } else {
        false
    };

    if !inline {
        return helper(a, env, id, value, target);
    }
    let root = take!(authored_hash(a, env, id, target, &[]));
    let mut matched = Matched::new();
    if let Some(root) = root {
        matched.pair = Some((value, root));
    }
    Some(matched)
}

fn helper<'a, A: Tree>(a: &A, env: &Environment, id: usize, value: &'a A::E, target: &'a A::E) -> Option<Matched<'a, A::E>> {
    let state = take!(env.states.get(id));
    if !call(a, target, &state.digest_helper, 1) || !packable(env, id) {
        return None;
    }
    let mut matched = Matched::new();
    matched.digest_helper = Some(id);
    matched.pair = Some((value, take!(positional(a, target, 0))));
    Some(matched)
}

fn packable(env: &Environment, id: usize) -> bool {
    let Some(state) = env.states.get(id) else { return false };
    let mut i = 0;
    while i < state.fields.len() && packed_field(env, &state.fields[i]) {
        i += 1;
    }
    i == state.fields.len()
}

fn packed_field(env: &Environment, field: &StateField) -> bool {
    if matches!(field.packing, Packing::Unsupported) {
        return false;
    }
    match field.slot {
        Slot::Virtual => false,
        Slot::Expanded(nested) => packable(env, nested),
        Slot::Direct => true,
    }
}

fn unary<'a, A: Tree>(a: &A, node: &'a A::E, name: &[u8]) -> Option<&'a A::E> {
    if !call(a, node, name, 1) {
        return None;
    }
    positional(a, node, 0)
}

fn hash_payload<'a, A: Tree>(a: &A, e: &'a A::E) -> Option<&'a A::E> {
    unary(a, take!(unary(a, e, b"blake3")), b"byte[]")
}

fn unpack<'a, A: Tree>(a: &A, packing: &Packing, e: &'a A::E) -> Option<&'a A::E> {
    match packing {
        Packing::Int => unary(a, e, b"__as_cast_byte[8]"),
        Packing::Temporal => unary(a, take!(unary(a, e, b"__as_cast_byte[8]")), b"int"),
        Packing::Bool => unary(a, take!(unary(a, e, b"__as_cast_byte[1]")), b"__as_cast_int"),
        Packing::Bytes => unary(a, e, b"byte[]"),
        Packing::Unsupported => None,
    }
}

fn empty_payload<A: Tree>(a: &A, e: &A::E) -> bool {
    match a.expr(e) {
        Expr::Array(Ty::FixedBytes(0), values) => values.is_empty(),
        _ => false,
    }
}

fn concatenation<'a, A: Tree>(a: &A, e: &'a A::E) -> Option<(&'a A::E, &'a A::E)> {
    if !shape!(a, e, Add, 2) {
        return None;
    }
    Some((take!(positional(a, e, 0)), take!(positional(a, e, 1))))
}

fn input_parts<A: Tree>(a: &A, env: &Environment, input: &Input, fields: &[StateField], payload: &A::E) -> bool {
    let n = fields.len();
    if n == 0 {
        return empty_payload(a, payload);
    }
    if n == 1 {
        return input_part(a, env, input, &fields[0], payload);
    }
    let Some((left, right)) = concatenation(a, payload) else { return false };
    input_part(a, env, input, &fields[n - 1], right) && input_parts(a, env, input, &fields[..n - 1], left)
}

fn input_part<A: Tree>(a: &A, env: &Environment, input: &Input, field: &StateField, part: &A::E) -> bool {
    let Some(slot) = find_field(input, &field.name) else { return false };
    let Some(retained) = unpack(a, &field.packing, part) else { return false };
    match field.slot {
        Slot::Virtual => false,
        Slot::Expanded(_) => matches!(slot.access, FieldAccess::Opened { .. }) && ident(a, retained, &field.name),
        Slot::Direct => super::state::projection(a, env, input, slot, retained),
    }
}

// An inline digest duplicates only an identifier. Every occurrence must have
// the same spelling, so one comparison discharges that operand.
fn authored_hash<'a, A: Tree>(
    a: &A,
    env: &Environment,
    id: usize,
    target: &'a A::E,
    path: &[(usize, usize)],
) -> Option<Option<&'a A::E>> {
    let state = take!(env.states.get(id));
    let payload = take!(hash_payload(a, target));
    authored_parts(a, env, id, state.fields.len(), payload, path)
}

fn authored_parts<'a, A: Tree>(
    a: &A,
    env: &Environment,
    state: usize,
    n: usize,
    payload: &'a A::E,
    path: &[(usize, usize)],
) -> Option<Option<&'a A::E>> {
    if n == 0 {
        return if empty_payload(a, payload) { Some(None) } else { None };
    }
    if n == 1 {
        return authored_part(a, env, state, 0, payload, path);
    }
    let (left, right) = take!(concatenation(a, payload));
    let last = take!(authored_part(a, env, state, n - 1, right, path));
    let rest = take!(authored_parts(a, env, state, n - 1, left, path));
    match (rest, last) {
        (Some(l), Some(r)) => {
            if same_root(a, l, r) {
                Some(Some(l))
            } else {
                None
            }
        }
        (Some(root), None) | (None, Some(root)) => Some(Some(root)),
        (None, None) => Some(None),
    }
}

fn authored_part<'a, A: Tree>(
    a: &A,
    env: &Environment,
    state: usize,
    index: usize,
    part: &'a A::E,
    path: &[(usize, usize)],
) -> Option<Option<&'a A::E>> {
    let field = take!(take!(env.states.get(state)).fields.get(index));
    let value = take!(unpack(a, &field.packing, part));
    match field.slot {
        Slot::Virtual => None,
        Slot::Expanded(nested) => {
            let inner = append_path(path, state, index);
            authored_hash(a, env, nested, value, &inner)
        }
        Slot::Direct => {
            let root = take!(field_child(a, value, &field.name));
            let root = take!(path_root(a, env, root, path, path.len()));
            digest_root(a, root)
        }
    }
}

fn append_path(path: &[(usize, usize)], state: usize, index: usize) -> Vec<(usize, usize)> {
    let mut inner = Vec::new();
    let mut i = 0;
    while i < path.len() {
        inner.push(path[i]);
        i += 1;
    }
    inner.push((state, index));
    inner
}

fn same_root<A: Tree>(a: &A, left: &A::E, right: &A::E) -> bool {
    a.head(left).name == a.head(right).name
}

fn digest_root<'a, A: Tree>(a: &A, root: &'a A::E) -> Option<Option<&'a A::E>> {
    if shape!(a, root, Ident, 0) { Some(Some(root)) } else { None }
}

fn path_root<'a, A: Tree>(a: &A, env: &Environment, target: &'a A::E, path: &[(usize, usize)], n: usize) -> Option<&'a A::E> {
    if n == 0 {
        return Some(target);
    }
    let (id, index) = path[n - 1];
    let field = take!(take!(env.states.get(id)).fields.get(index));
    let root = take!(field_child(a, target, &field.name));
    path_root(a, env, root, path, n - 1)
}

fn field_child<'a, A: Tree>(a: &A, target: &'a A::E, field: &[u8]) -> Option<&'a A::E> {
    let head = a.head(target);
    if !matches!(head.kind, Kind::Field) || head.name != field || head.arity != 1 {
        return None;
    }
    positional(a, target, 0)
}

/// Check the generated digest helper selected by `Matched::digest_helper`.
pub fn check_digest_body<A: Helpers>(a: &A, env: &Environment, id: usize, helper: &A::Function) -> bool {
    let Some(state) = env.states.get(id) else { return false };
    if !digest_signature(a.helper_head(helper), &state.digest_helper) {
        return false;
    }
    let body = a.helper_body(helper);
    if body.len() != 1 {
        return false;
    }
    let Some(value) = super::single_result(a, &body[0]) else { return false };
    let Some(parameter) = a.helper_parameter(helper, 0) else { return false };
    let Some(nominal) = parameter.nominal else { return false };
    if !super::same_name(nominal, &state.sil_name) {
        return false;
    }
    match authored_hash(a, env, id, value, &[]) {
        Some(Some(root)) => ident(a, root, parameter.name),
        Some(None) => true,
        None => false,
    }
}

fn digest_signature(head: HelperHead<'_>, name: &[u8]) -> bool {
    if head.name != name || head.entrypoint || head.attributes != 0 || head.arity != 1 {
        return false;
    }
    match head.scalar_return {
        Some(Ty::FixedBytes(width)) => width == 32,
        _ => false,
    }
}
