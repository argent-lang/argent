//! Exact contiguous genesis prelude for the source's ordered spawn groups.

use alloc::vec::Vec;

use crate::ast::{self, Cardinality, Expr, Op, Program, Sil, Stmt, Ty};

mod preimage;

pub enum Extra<'a, E> {
    Neg(&'a E),
    Index(&'a E, &'a E),
    Ternary(&'a E, &'a E, &'a E),
    String(&'a [u8]),
    Other,
}

pub trait Syntax: Program {
    type Spawn;
    type SpawnOutput;

    fn spawns<'a>(&self, entry: &'a Self::Entry) -> &'a [Self::Spawn];
    fn spawn<'a>(&self, spawn: &'a Self::Spawn) -> (&'a [u8], &'a [u8], &'a [Self::SpawnOutput]);
    fn spawn_output<'a>(&self, output: &'a Self::SpawnOutput) -> (&'a [u8], Cardinality);
    fn extra<'a>(&self, expr: &'a Self::E) -> Extra<'a, Self::E>;
    fn assignment<'a>(&self, stmt: &'a Self::S) -> Option<(&'a [u8], &'a Self::E)>;
}

/// Source resolution for ranged declarations, including named constants.
pub trait Bounds {
    fn spawn_bounds(&self, group: usize, output: usize) -> Option<(&[u8], i64, i64)>;
}

struct Range {
    output: usize,
    minimum: i64,
    maximum: i64,
    indices: Vec<u8>,
    count: Vec<u8>,
    index: Vec<u8>,
    position: Vec<u8>,
}

fn append_decimal(bytes: &mut Vec<u8>, number: usize) {
    let mut place = 1;
    while number / place >= 10 {
        place *= 10;
    }
    while place > 0 {
        bytes.push(b'0' + ((number / place) % 10) as u8);
        place /= 10;
    }
}

fn output_index(spawn: &[u8], handle: &[u8]) -> Vec<u8> {
    let mut index = ast::generated(spawn, b"_");
    index.extend_from_slice(handle);
    index.extend_from_slice(b"_output_idx");
    index
}

fn range<A: Syntax, B: Bounds>(a: &A, outputs: &[A::SpawnOutput], bounds: &B, group: usize) -> Option<Option<Range>> {
    let mut position = outputs.len();
    let mut output = 0;
    while output < outputs.len() {
        let (_, cardinality) = a.spawn_output(&outputs[output]);
        if cardinality == Cardinality::Range {
            if position != outputs.len() {
                break;
            }
            position = output;
        }
        output += 1;
    }
    if output != outputs.len() {
        return None;
    }
    if position == outputs.len() {
        return Some(None);
    }
    let (handle, _) = a.spawn_output(&outputs[position]);
    let Some((resolved, minimum, maximum)) = bounds.spawn_bounds(group, position) else { return None };
    if handle != resolved || minimum < 0 || maximum < minimum || (minimum == 0 && outputs.len() == 1) {
        return None;
    }
    let mut stem = Vec::new();
    append_decimal(&mut stem, group);
    stem.extend_from_slice(b"_spawned_output_");
    append_decimal(&mut stem, position);
    stem.push(b'_');
    stem.extend_from_slice(handle);
    Some(Some(Range {
        output: position,
        minimum,
        maximum,
        indices: ast::generated(&stem, b"_output_indices"),
        count: ast::generated(&stem, b"_output_count"),
        index: ast::generated(&stem, b"_output_idx"),
        position: ast::generated(&stem, b"_output_position"),
    }))
}

fn int<A: Sil>(a: &A, expr: &A::E, expected: i64) -> bool {
    matches!(a.expr(expr), Expr::Int(value) if value == expected)
}

fn binding<'a, A: Sil>(a: &A, stmt: &'a A::S, name: &[u8], ty: Ty) -> Option<&'a A::E> {
    let Stmt::Let(actual, actual_type, Some(value)) = a.stmt(stmt) else { return None };
    let typed = match (actual_type, ty) {
        (Ty::Int, Ty::Int) | (Ty::Bytes, Ty::Bytes) => true,
        (Ty::FixedBytes(actual), Ty::FixedBytes(expected)) => actual == expected,
        _ => false,
    };
    if actual == name && typed { Some(value) } else { None }
}

fn relation<'a, A: Sil>(a: &A, stmt: &'a A::S, op: Op) -> Option<(&'a A::E, &'a A::E)> {
    let Stmt::Require(value) = a.stmt(stmt) else { return None };
    let Expr::Binary(actual, left, right) = a.expr(value) else { return None };
    if actual == op { Some((left, right)) } else { None }
}

fn ordered<A: Sil>(a: &A, stmt: &A::S, before: &[u8], after: &[u8]) -> bool {
    let Some((left, right)) = relation(a, stmt, Op::Lt) else { return false };
    ast::named(a, left, before) && ast::named(a, right, after)
}

fn range_bound<A: Sil>(a: &A, stmt: &A::S, name: &[u8], op: Op, bound: i64) -> bool {
    let Some((left, right)) = relation(a, stmt, op) else { return false };
    ast::named(a, left, name) && int(a, right, bound)
}

fn range_count<A: Sil>(a: &A, code: &[A::S], at: usize, range: &Range) -> bool {
    if at > code.len() || code.len() - at < 3 {
        return false;
    }
    let Some(value) = binding(a, &code[at], &range.count, Ty::Int) else { return false };
    let Expr::Length(array) = a.expr(value) else { return false };
    ast::named(a, array, &range.indices)
        && range_bound(a, &code[at + 1], &range.count, Op::Ge, range.minimum)
        && range_bound(a, &code[at + 2], &range.count, Op::Le, range.maximum)
}

fn append_record<A: Syntax>(a: &A, code: &[A::S], at: usize, previous: &[u8], preimage: &[u8], index: &[u8]) -> bool {
    if at > code.len() || code.len() - at < 3 || !ordered(a, &code[at], previous, index) {
        return false;
    }
    let Some((target, value)) = a.assignment(&code[at + 1]) else { return false };
    if target != preimage {
        return false;
    }
    let Some(prefix) = preimage::record(a, value, index) else { return false };
    let Some((target, value)) = a.assignment(&code[at + 2]) else { return false };
    ast::named(a, prefix, preimage) && target == previous && ast::named(a, value, index)
}

fn range_records<A: Syntax>(a: &A, stmt: &A::S, range: &Range, previous: &[u8], preimage: &[u8]) -> bool {
    let Stmt::For { ident, start, end, max, body } = a.stmt(stmt) else { return false };
    if !equal(ident, &range.position)
        || !int(a, start, 0)
        || !ast::named(a, end, &range.count)
        || !int(a, max, range.maximum)
        || body.len() != 4
    {
        return false;
    }
    let Some(value) = binding(a, &body[0], &range.index, Ty::Int) else { return false };
    let Extra::Index(array, position) = a.extra(value) else { return false };
    ast::named(a, array, &range.indices)
        && ast::named(a, position, &range.position)
        && append_record(a, body, 1, previous, preimage, &range.index)
}

fn first_element<A: Syntax>(a: &A, value: &A::E, range: &Range) -> bool {
    let Extra::Index(array, position) = a.extra(value) else { return false };
    ast::named(a, array, &range.indices) && int(a, position, 0)
}

fn first_index<A: Syntax>(a: &A, value: &A::E, range: &Range, spawn: &[u8], outputs: &[A::SpawnOutput]) -> bool {
    if range.output != 0 {
        let (handle, _) = a.spawn_output(&outputs[0]);
        return ast::named(a, value, &output_index(spawn, handle));
    }
    if range.minimum > 0 {
        return first_element(a, value, range);
    }
    let Extra::Ternary(condition, present, absent) = a.extra(value) else { return false };
    let Expr::Binary(Op::Gt, count, zero) = a.expr(condition) else { return false };
    let (fallback, _) = a.spawn_output(&outputs[1]);
    ast::named(a, count, &range.count)
        && int(a, zero, 0)
        && first_element(a, present, range)
        && ast::named(a, absent, &output_index(spawn, fallback))
}

fn ranged_body<A: Syntax>(
    a: &A,
    code: &[A::S],
    mut at: usize,
    range: &Range,
    spawn: &[u8],
    outputs: &[A::SpawnOutput],
    preimage: &[u8],
) -> Option<(usize, Vec<u8>)> {
    let previous = ast::generated(spawn, b"_genesis_previous_index");
    let Some(stmt) = code.get(at) else { return None };
    let Some(value) = binding(a, stmt, &previous, Ty::Int) else { return None };
    let Extra::Neg(one) = a.extra(value) else { return None };
    if !int(a, one, 1) {
        return None;
    }
    at += 1;
    let mut output = 0;
    while output < outputs.len() {
        if output == range.output {
            if at == code.len() || !range_records(a, &code[at], range, &previous, preimage) {
                break;
            }
            at += 1;
        } else {
            let (handle, _) = a.spawn_output(&outputs[output]);
            if !append_record(a, code, at, &previous, preimage, &output_index(spawn, handle)) {
                break;
            }
            at += 3;
        }
        output += 1;
    }
    if output != outputs.len() {
        return None;
    }
    let first = ast::generated(spawn, b"_genesis_first_index");
    let Some(stmt) = code.get(at) else { return None };
    let Some(value) = binding(a, stmt, &first, Ty::Int) else { return None };
    if first_index(a, value, range, spawn, outputs) { Some((at + 1, first)) } else { None }
}

fn covenant_binding<A: Syntax>(a: &A, stmt: &A::S, covenant: &[u8], preimage: &[u8]) -> bool {
    let Some(value) = binding(a, stmt, covenant, Ty::FixedBytes(32)) else { return false };
    let Expr::Call(name, args) = a.expr(value) else { return false };
    if !equal(name, b"blake2bWithKey") || args.len() != 2 || !ast::named(a, &args[0], preimage) {
        return false;
    }
    let Some(key) = ast::unary(a, &args[1], b"byte[]") else { return false };
    matches!(a.extra(key), Extra::String(value) if equal(value, b"CovenantID"))
}

fn covenant_guard<A: Sil>(a: &A, stmt: &A::S, first: &[u8], covenant: &[u8]) -> bool {
    let Some((read, id)) = relation(a, stmt, Op::Eq) else { return false };
    let Some(index) = ast::unary(a, read, b"OpOutputCovenantId") else { return false };
    ast::named(a, index, first) && ast::named(a, id, covenant)
}

fn equal(left: &[u8], right: &[u8]) -> bool {
    left == right
}

fn check_group<A: Syntax, B: Bounds>(
    a: &A,
    group: &A::Spawn,
    ordinal: usize,
    bounds: &B,
    code: &[A::S],
    mut at: usize,
    previous_first: &[u8],
) -> Option<(usize, Vec<u8>)> {
    let (spawn, covenant, outputs) = a.spawn(group);
    if outputs.is_empty() || outputs.len() > i64::MAX as usize {
        return None;
    }
    let Some(ranged) = range(a, outputs, bounds, ordinal) else { return None };
    if let Some(range) = &ranged {
        if !range_count(a, code, at, range) {
            return None;
        }
        at += 3;
    }
    let preimage = ast::generated(spawn, b"_genesis_preimage");
    let Some(stmt) = code.get(at) else { return None };
    let Some(value) = binding(a, stmt, &preimage, Ty::Bytes) else { return None };
    let (at, first) = match &ranged {
        Some(range) => {
            if !preimage::header(a, value, (outputs.len() - 1) as i64, Some(&range.count)) {
                return None;
            }
            let Some(tail) = ranged_body(a, code, at + 1, range, spawn, outputs, &preimage) else { return None };
            tail
        }
        None => {
            if !preimage::singleton_group(a, value, spawn, outputs) {
                return None;
            }
            let (handle, _) = a.spawn_output(&outputs[0]);
            (at + 1, output_index(spawn, handle))
        }
    };
    let Some(stmt) = code.get(at) else { return None };
    if !covenant_binding(a, stmt, covenant, &preimage) {
        return None;
    }
    let mut at = at + 1;
    if ordinal != 0 {
        let Some(stmt) = code.get(at) else { return None };
        if !ordered(a, stmt, previous_first, &first) {
            return None;
        }
        at += 1;
    }
    let Some(stmt) = code.get(at) else { return None };
    if covenant_guard(a, stmt, &first, covenant) { Some((at + 1, first)) } else { None }
}

/// Consume the spawn section at `at` and return the first unconsumed index.
/// The caller supplies the boundary established by the preceding entry sections.
pub fn match_at<A: Syntax, B: Bounds>(a: &A, entry: &A::Entry, bounds: &B, code: &[A::S], at: usize) -> Option<usize> {
    if at > code.len() {
        return None;
    }
    let mut next = at;
    let groups = a.spawns(entry);
    let mut group = 0;
    let mut previous = Vec::new();
    while group < groups.len() {
        let Some((end, first)) = check_group(a, &groups[group], group, bounds, code, next, &previous) else { break };
        next = end;
        previous = first;
        group += 1;
    }
    if group == groups.len() { Some(next) } else { None }
}

/// Standalone entry gate until the preceding sections supply a cursor.
/// The first expected binding anchors the section in the unconditional prefix.
pub fn check<A: Syntax, B: Bounds>(a: &A, entry: &A::Entry, bounds: &B, target: &A::Func) -> bool {
    let groups = a.spawns(entry);
    if groups.is_empty() {
        return true;
    }
    let (spawn, _, outputs) = a.spawn(&groups[0]);
    let code = a.body(target);
    match range(a, outputs, bounds, 0) {
        Some(Some(range)) => check_anchored(a, entry, bounds, code, &range.count),
        Some(None) => check_anchored(a, entry, bounds, code, &ast::generated(spawn, b"_genesis_preimage")),
        None => false,
    }
}

fn is_binding<A: Sil>(a: &A, stmt: &A::S, expected: &[u8]) -> bool {
    let Stmt::Let(name, _, _) = a.stmt(stmt) else { return false };
    name == expected
}

fn check_anchored<A: Syntax, B: Bounds>(a: &A, entry: &A::Entry, bounds: &B, code: &[A::S], anchor: &[u8]) -> bool {
    let mut at = 0;
    while at < code.len() {
        let stmt = &code[at];
        if !ast::falls_through(a, stmt) || is_binding(a, stmt, anchor) {
            break;
        }
        at += 1;
    }
    match_at(a, entry, bounds, code, at).is_some()
}
