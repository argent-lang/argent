//! Verify every iteration reads the declared member and appends its authenticated projection.

use alloc::vec::Vec;

use super::{Field, Input, Layout, Range, Side, Syntax, at, authenticates, integer, lookup};
use crate::ast::{Expr, Op, Stmt, generated, named};

fn field_cache(stem: &[u8], field: &[u8]) -> Vec<u8> {
    let mut key = stem.to_vec();
    key.push(b'_');
    key.extend_from_slice(field);
    generated(&key, b"_values")
}

fn complete(layout: &Layout) -> bool {
    if layout.authored_type.is_none() {
        return false;
    }
    let mut index = 0;
    while index < layout.fields.len() {
        if matches!(&layout.fields[index], Field::Unavailable) {
            return false;
        }
        index += 1;
    }
    true
}

fn array_declaration<A: Syntax>(a: &A, stmt: &A::S, name: &[u8], element_type: &[u8]) -> bool {
    let Stmt::Let(actual, _, None) = a.stmt(stmt) else { return false };
    let Some((actual_type, modifiers)) = a.declaration_type(stmt) else { return false };
    let mut expected_type = element_type.to_vec();
    expected_type.extend_from_slice(b"[]");
    actual == name && actual_type == expected_type && modifiers == 0
}

pub(super) fn declarations<A: Syntax>(a: &A, layout: &Layout, range: &Range, body: &[A::S], mut next: usize) -> Option<usize> {
    if complete(layout) {
        let Some(ty) = &layout.authored_type else { return None };
        let Some(stmt) = at(body, next) else { return None };
        return if array_declaration(a, stmt, &generated(&range.stem, b"_authored_states"), ty) { Some(next + 1) } else { None };
    }
    let mut index = 0;
    while index < layout.fields.len() {
        if let Field::Direct { source, ty, .. } = &layout.fields[index] {
            let Some(stmt) = at(body, next) else { return None };
            if !array_declaration(a, stmt, &field_cache(&range.stem, source), ty) {
                return None;
            }
            next += 1;
        }
        index += 1;
    }
    Some(next)
}

fn appended<'a, A: Syntax>(a: &A, stmt: &'a A::S, cache: &[u8]) -> Option<&'a A::E> {
    let Some((name, value)) = a.assignment(stmt) else { return None };
    let Some((array, items)) = a.append(value) else { return None };
    if name == cache && named(a, array, cache) && items.len() == 1 { Some(&items[0]) } else { None }
}

fn projection<A: Syntax>(a: &A, expr: &A::E, state: &[u8], physical: &[u8]) -> bool {
    matches!(a.expr(expr), Expr::Field(object, field) if field == physical && named(a, object, state))
}

fn record<A: Syntax>(a: &A, expr: &A::E, state: &[u8], layout: &Layout, authored: &[u8]) -> bool {
    let physical: &[u8] = &layout.physical_type;
    if layout.identity && physical == authored {
        return named(a, expr, state);
    }
    let Some((name, len)) = a.record(expr) else { return false };
    if name != authored || len != layout.fields.len() {
        return false;
    }
    let mut index = 0;
    while index < len && record_field(a, expr, state, &layout.fields[index], index) {
        index += 1;
    }
    index == len
}

fn record_field<A: Syntax>(a: &A, expr: &A::E, state: &[u8], field: &Field, index: usize) -> bool {
    let Field::Direct { source, physical, .. } = field else { return false };
    let Some((actual, value)) = a.record_field(expr, index) else { return false };
    let source: &[u8] = source;
    actual == source && projection(a, value, state, physical)
}

fn writes<A: Syntax>(a: &A, body: &[A::S], layout: &Layout, range: &Range, state: &[u8]) -> bool {
    if complete(layout) {
        let Some(ty) = &layout.authored_type else { return false };
        if body.len() != 1 {
            return false;
        }
        let Some(value) = appended(a, &body[0], &generated(&range.stem, b"_authored_states")) else { return false };
        return record(a, value, state, layout, ty);
    }
    let mut statement = 0;
    let mut index = 0;
    while index < layout.fields.len() {
        if let Field::Direct { source, physical, .. } = &layout.fields[index] {
            let Some(stmt) = at(body, statement) else { return false };
            let Some(value) = appended(a, stmt, &field_cache(&range.stem, source)) else { return false };
            if !projection(a, value, state, physical) {
                return false;
            }
            statement += 1;
        }
        index += 1;
    }
    statement == body.len()
}

fn position<A: Syntax>(a: &A, expr: &A::E, offset: i64, ident: &[u8]) -> bool {
    if offset == 0 {
        named(a, expr, ident)
    } else {
        matches!(a.expr(expr), Expr::Binary(Op::Add, left, right) if integer(a, left, offset) && named(a, right, ident))
    }
}

pub(super) fn read<A: Syntax>(
    a: &A,
    stmt: &A::S,
    input: &Input,
    range: &Range,
    covenant: &[u8],
    offset: i64,
    singleton_app: bool,
) -> bool {
    let Stmt::For { ident, start, end, max, body } = a.stmt(stmt) else { return false };
    let expected: &[u8] = &generated(&range.stem, b"_position");
    if ident != expected
        || !integer(a, start, 0)
        || !named(a, end, &generated(&range.stem, b"_count"))
        || !integer(a, max, range.maximum)
        || body.len() < 2
    {
        return false;
    }
    let index = generated(&range.stem, b"_input_idx");
    let state = generated(&range.stem, b"_state");
    let Some(slot) = lookup(a, &body[0], &index, Side::Input, covenant) else { return false };
    position(a, slot, offset, ident)
        && authenticates(a, &body[1], input, &index, &state, singleton_app)
        && writes(a, &body[2..], &input.layout, range, &state)
}
