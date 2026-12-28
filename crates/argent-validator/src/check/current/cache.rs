use alloc::vec::Vec;

use super::{Field, Input, Syntax, authenticate, binding, bounded_count, integer, ordinal, position, typed_binding};
use crate::ast::{Expr, Op, Stmt, Ty, generated, named};

pub(super) fn ranged<A: Syntax>(
    a: &A,
    singleton_app: bool,
    body: &[A::S],
    start: usize,
    input: &Input,
    offset: usize,
    excluded: usize,
) -> Option<usize> {
    let Some(bounds) = input.handle.range else { return None };
    let (_, maximum) = bounds;
    let handle = &input.handle.name[..];
    let count = generated(handle, b"_count");
    if !bounded_count(a, body, start, &count, true, excluded, bounds) {
        return None;
    }
    let complete = complete_cache(input);
    let Some(loop_at) = declarations(a, body, start + 3, input, complete) else { return None };
    if loop_at >= body.len() {
        return None;
    }
    let Stmt::For { ident, start, end, max, body: steps } = a.stmt(&body[loop_at]) else { return None };
    let variable = generated(handle, b"_position");
    if ident != &variable[..] || !integer(a, start, 0) || !named(a, end, &count) || !integer(a, max, maximum) {
        return None;
    }
    let index = generated(handle, b"_input_idx");
    if !member_index(a, steps, &index, ident, offset)
        || !authenticate(a, singleton_app, steps, 1, input, &index)
        || !appends(a, steps, input, complete)
    {
        return None;
    }
    Some(loop_at + 1)
}

fn member_index<A: Syntax>(a: &A, steps: &[A::S], index: &[u8], position: &[u8], offset: usize) -> bool {
    let Some(value) = binding(a, steps, 0, index, Ty::Int) else { return false };
    let Some(slot) = position::lookup(a, value, true) else { return false };
    let Expr::Binary(Op::Add, left, right) = a.expr(slot) else { return false };
    ordinal(a, left, offset) && named(a, right, position)
}

fn complete_cache(input: &Input) -> bool {
    if !input.authored_state || input.fixed_actor {
        return false;
    }
    let mut i = 0;
    while i < input.fields.len() && input.fields[i].identity {
        i += 1;
    }
    i == input.fields.len()
}

fn field_cache(handle: &[u8], field: &[u8]) -> Vec<u8> {
    let mut name = generated(handle, b"_");
    name.extend_from_slice(field);
    name.extend_from_slice(b"_values");
    name
}

fn declaration<A: Syntax>(a: &A, code: &[A::S], at: usize, name: &[u8], element: &[u8]) -> bool {
    let mut ty = element.to_vec();
    ty.extend_from_slice(b"[]");
    matches!(typed_binding(a, code, at, name, &ty, false), Some(None))
}

fn declarations<A: Syntax>(a: &A, code: &[A::S], at: usize, input: &Input, complete: bool) -> Option<usize> {
    let handle = &input.handle.name[..];
    if complete {
        let cache = generated(handle, b"_authored_states");
        return if declaration(a, code, at, &cache, &input.authored_type) { Some(at + 1) } else { None };
    }
    let mut next = at;
    let mut i = 0;
    while i < input.fields.len() {
        let field = &input.fields[i];
        if field.identity {
            let name = field_cache(handle, &field.source);
            if !declaration(a, code, next, &name, &field.element_type) {
                break;
            }
            next += 1;
        }
        i += 1;
    }
    if i == input.fields.len() { Some(next) } else { None }
}

fn appends<A: Syntax>(a: &A, code: &[A::S], input: &Input, complete: bool) -> bool {
    let handle = &input.handle.name[..];
    let state = generated(handle, b"_state");
    let mut next = 2;
    if complete {
        let cache = generated(handle, b"_authored_states");
        let Some(value) = appended(a, code, next, &cache) else { return false };
        return code.len() == 3 && complete_value(a, value, &state, input);
    }
    let mut i = 0;
    while i < input.fields.len() {
        let field = &input.fields[i];
        if field.identity {
            let cache = field_cache(handle, &field.source);
            if !appended_projection(a, code, next, &cache, &state, field) {
                break;
            }
            next += 1;
        }
        i += 1;
    }
    i == input.fields.len() && next == code.len()
}

fn appended_projection<A: Syntax>(a: &A, code: &[A::S], next: usize, cache: &[u8], state: &[u8], field: &Field) -> bool {
    let Some(value) = appended(a, code, next, cache) else { return false };
    projection(a, value, state, field)
}

fn appended<'a, A: Syntax>(a: &A, code: &'a [A::S], at: usize, cache: &[u8]) -> Option<&'a A::E> {
    if at >= code.len() {
        return None;
    }
    let Some((target, expr)) = a.assignment(&code[at]) else { return None };
    let Some((base, args)) = a.append(expr) else { return None };
    if target == cache && named(a, base, cache) && args.len() == 1 { Some(&args[0]) } else { None }
}

fn projection<A: Syntax>(a: &A, e: &A::E, state: &[u8], field: &Field) -> bool {
    matches!(a.expr(e), Expr::Field(base, name) if name == &field.physical[..] && named(a, base, state))
}

fn complete_value<A: Syntax>(a: &A, e: &A::E, state: &[u8], input: &Input) -> bool {
    if input.identity_layout && input.physical_type == input.authored_type {
        return named(a, e, state);
    }
    let Some((ty, count)) = a.literal(e) else { return false };
    if ty != &input.authored_type[..] || count != input.fields.len() {
        return false;
    }
    let mut i = 0;
    while i < count {
        if !literal_projection(a, e, i, state, &input.fields[i]) {
            break;
        }
        i += 1;
    }
    i == count
}

fn literal_projection<A: Syntax>(a: &A, e: &A::E, i: usize, state: &[u8], field: &Field) -> bool {
    let Some((name, value)) = a.literal_field(e, i) else { return false };
    name == &field.source[..] && projection(a, value, state, field)
}
