use super::{
    Environment, Error, FieldAccess, Helpers, Input, InputOrigin, InputRange, Matched, Output, OutputLocation, Range, Syntax, call,
    child_ident, find_field, indexed, input, input_index, positional, shape, site_lookup, take,
};
use crate::ast::{Expr, Stmt, Ty};
use crate::check::terms::{Kind, Tree};
use crate::generated_names::{CHECKED_RANGE_INDEX, RANGE_COUNT, RANGE_INDEX, fixed_bytes};

const CHECKED: &[u8] = const { CHECKED_RANGE_INDEX.as_bytes() };

pub(super) fn output<'a, A: Syntax>(a: &A, env: &'a Environment, handle: &A::E) -> Option<&'a Output> {
    let head = a.head(handle);
    let (root, member) = match head.kind {
        Kind::Ident => (handle, None),
        Kind::Field => {
            let section = take!(positional(a, handle, 0));
            let section_head = a.head(section);
            if !matches!(section_head.kind, Kind::Field) || !super::same_name(section_head.name, b"outputs") {
                return None;
            }
            (take!(positional(a, section, 0)), Some(head.name))
        }
        _ => return None,
    };
    if !shape!(a, root, Ident, 0) {
        return None;
    }
    let local = *take!(site_lookup(&env.locals, a.site(root)));
    find_output(&env.outputs, local, member, 0)
}

fn find_output<'a>(outputs: &'a [Output], local: usize, member: Option<&[u8]>, i: usize) -> Option<&'a Output> {
    let output = take!(outputs.get(i));
    if output_path(output, local, member) { Some(output) } else { find_output(outputs, local, member, i + 1) }
}

fn output_path(output: &Output, local: usize, member: Option<&[u8]>) -> bool {
    output.local == local
        && match (&output.member, member) {
            (None, None) => true,
            (Some(expected), Some(actual)) => super::same_name(expected, actual),
            _ => false,
        }
}

pub(super) fn output_range(output: &OutputLocation) -> Option<&Range> {
    match output {
        OutputLocation::Single(_) | OutputLocation::Dynamic(_) => None,
        OutputLocation::Authorized(range) | OutputLocation::Observed { range, .. } | OutputLocation::Spawned { range, .. } => {
            Some(range)
        }
    }
}

fn int<A: Tree>(a: &A, e: &A::E, value: i64) -> bool {
    let head = a.head(e);
    matches!(head.kind, Kind::Int) && head.arity == 0 && head.number == value
}

fn offset<'a, A: Tree>(a: &A, e: &'a A::E, start: i64) -> Option<&'a A::E> {
    if start == 0 {
        return Some(e);
    }
    if !shape!(a, e, Add, 2) || !int(a, take!(positional(a, e, 0)), start) {
        return None;
    }
    positional(a, e, 1)
}

fn checked_index<'a, A: Tree>(a: &A, range: &Range, source: &'a A::E, target: &'a A::E) -> Option<Matched<'a, A::E>> {
    let head = a.head(source);
    let guaranteed = matches!(head.kind, Kind::Int) && head.number >= 0 && head.number < range.minimum;
    let mut matched = Matched::new();
    let retained = if guaranteed {
        // This branch justifies the absence of a bounds check with this exact literal.
        if !int(a, target, head.number) {
            return None;
        }
        target
    } else {
        if !call(a, target, CHECKED, 2) || !child_ident(a, target, 1, &range.count) {
            return None;
        }
        matched.checked_index_helper = true;
        take!(positional(a, target, 0))
    };
    matched.pair = Some((source, retained));
    Some(matched)
}

fn covenant_slot<'a, A: Tree>(a: &A, e: &'a A::E, operation: &[u8], covenant: &[u8], start: i64) -> Option<&'a A::E> {
    if !call(a, e, operation, 2) || !child_ident(a, e, 0, covenant) {
        return None;
    }
    offset(a, take!(positional(a, e, 1)), start)
}

fn input_slot<'a, A: Tree>(a: &A, range: &InputRange, index: &'a A::E, target: &'a A::E) -> Option<Matched<'a, A::E>> {
    // The active leader occupies the first slot in the current covenant.
    let start = if range.current { range.position.start + 1 } else { range.position.start };
    let retained = take!(covenant_slot(a, target, b"OpCovInputIdx", &range.covenant, start));
    checked_index(a, &range.position, index, retained)
}

pub(super) fn output_value<'a, A: Tree>(
    a: &A,
    output: &OutputLocation,
    index: &'a A::E,
    target: &'a A::E,
) -> Option<Matched<'a, A::E>> {
    if !shape!(a, target, OutputValue, 1) {
        return None;
    }
    let location = take!(positional(a, target, 0));
    let (range, retained) = match output {
        OutputLocation::Authorized(range) => {
            if !call(a, location, b"OpAuthOutputIdx", 2) || !shape!(a, take!(positional(a, location, 0)), ActiveInputIndex, 0) {
                return None;
            }
            (range, take!(offset(a, take!(positional(a, location, 1)), range.start)))
        }
        OutputLocation::Observed { range, covenant } => {
            (range, take!(covenant_slot(a, location, b"OpCovOutputIdx", covenant, range.start)))
        }
        OutputLocation::Spawned { range, indices } => (range, take!(cache_index(a, location, indices))),
        OutputLocation::Single(_) | OutputLocation::Dynamic(_) => return None,
    };
    checked_index(a, range, index, retained)
}

fn cache_index<'a, A: Tree>(a: &A, e: &'a A::E, name: &[u8]) -> Option<&'a A::E> {
    if !shape!(a, e, Index, 2) || !child_ident(a, e, 0, name) {
        return None;
    }
    positional(a, e, 1)
}

fn complete(input: &Input) -> bool {
    if !input.authored || !matches!(input.origin, InputOrigin::External { reads_state: true, .. }) {
        return false;
    }
    let mut i = 0;
    while i < input.fields.len() && !matches!(input.fields[i].access, FieldAccess::Unavailable) {
        i += 1;
    }
    i == input.fields.len()
}

pub(super) fn input_field<'a, A: Tree>(
    a: &A,
    input: &Input,
    range: &InputRange,
    field: &[u8],
    index: &'a A::E,
    target: &'a A::E,
) -> Option<Matched<'a, A::E>> {
    if super::same_name(field, b"value") || super::same_name(field, b"cov_id") {
        let shape = if super::same_name(field, b"value") {
            shape!(a, target, InputValue, 1)
        } else {
            call(a, target, b"OpInputCovenantId", 1)
        };
        if !shape {
            return None;
        }
        return input_slot(a, range, index, take!(positional(a, target, 0)));
    }
    let slot = take!(find_field(input, field));
    if matches!(slot.access, FieldAccess::Unavailable) {
        return None;
    }
    let (name, access) = if complete(input) {
        let head = a.head(target);
        if !matches!(head.kind, Kind::Field) || head.name != field || head.arity != 1 {
            return None;
        }
        (&range.authored_cache, take!(positional(a, target, 0)))
    } else {
        (&slot.cache, target)
    };
    checked_index(a, &range.position, index, take!(cache_index(a, access, name)))
}

pub(super) fn state_item<'a, A: Tree>(
    a: &A,
    input: &Input,
    range: &InputRange,
    index: &'a A::E,
    target: &'a A::E,
) -> Option<Matched<'a, A::E>> {
    if !complete(input) {
        return None;
    }
    checked_index(a, &range.position, index, take!(cache_index(a, target, &range.authored_cache)))
}

/// First argument of a resolved P2SH-input dispatch. The parent owns
/// dispatch selection, the call head, and the other arguments.
pub fn check_dispatch_input<'a, A: Syntax>(
    a: &A,
    env: &Environment,
    source: &'a A::E,
    target: &'a A::E,
) -> Result<Option<Matched<'a, A::E>>, Error> {
    match indexed(a, source) {
        Some((array, index)) => match input(a, env, array) {
            Some(Input { range: Some(range), .. }) => super::checked(input_slot(a, range, index, target), Error::Index),
            _ => Ok(None),
        },
        None => match input(a, env, source) {
            Some(input) => {
                if input.range.is_none() && input_index(a, input, target) {
                    Ok(Some(Matched::new()))
                } else {
                    Err(Error::Index)
                }
            }
            None => Ok(None),
        },
    }
}

/// Check the helper needed by `Matched::checked_index_helper`.
pub fn check_index_body<A: Helpers>(a: &A, helper: &A::Function) -> bool {
    let index = fixed_bytes!(RANGE_INDEX);
    let count = fixed_bytes!(RANGE_COUNT);
    let head = a.helper_head(helper);
    let body = a.helper_body(helper);
    if head.name != CHECKED
        || head.entrypoint
        || head.attributes != 0
        || head.arity != 2
        || !matches!(head.scalar_return, Some(Ty::Int))
        || body.len() != 3
        || !int_param(a, helper, 0, index)
        || !int_param(a, helper, 1, count)
    {
        return false;
    }
    let (Stmt::Require(lower), Stmt::Require(upper)) = (a.stmt(&body[0]), a.stmt(&body[1])) else {
        return false;
    };
    let Expr::Binary(crate::expression::Op::Ge, lo, zero) = a.expr(lower) else { return false };
    let Expr::Binary(crate::expression::Op::Lt, hi, len) = a.expr(upper) else { return false };
    let Some(result) = super::single_result(a, &body[2]) else { return false };
    super::ident(a, lo, index)
        && int(a, zero, 0)
        && super::ident(a, hi, index)
        && super::ident(a, len, count)
        && super::ident(a, result, index)
}

fn int_param<A: Helpers>(a: &A, helper: &A::Function, i: usize, expected: &[u8]) -> bool {
    let Some(parameter) = a.helper_parameter(helper, i) else { return false };
    parameter.name == expected && matches!(parameter.primitive, Ty::Int)
}
