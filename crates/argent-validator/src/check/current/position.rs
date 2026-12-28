use alloc::vec::Vec;

use super::{Current, Policy, input_range, policy};
use crate::ast::{COV, Expr, Sil, active, named};

/// Neighboring prefix facts used to position the standalone gate.
pub struct BeforeLocals {
    pub bus: bool,
    pub serves: bool,
    pub physical_state: bool,
    pub any_outputs: bool,
    pub imported_templates: usize,
    pub families: usize,
    pub table_templates: usize,
}

pub struct Observed {
    pub singleton_inputs: usize,
    pub singleton_outputs: usize,
    pub ranged_input: Option<ObservedRange>,
    pub ranged_output: bool,
    pub dynamic_bindings: usize,
}

pub struct ObservedRange {
    pub authored_state: bool,
    pub fields: usize,
    pub direct_fields: usize,
}

pub struct AfterInputs {
    pub observed: Vec<Observed>,
    pub expansion_fields: Vec<usize>,
}

pub(super) fn locals_start(current: &Current, before: &BeforeLocals) -> Option<usize> {
    let mut next = before.imported_templates + before.families + before.table_templates;
    if before.bus {
        next += 1;
        if before.serves {
            next += 1;
            let Some(range) = input_range(&current.inputs) else { return None };
            if (before.physical_state || before.any_outputs)
                && matches!(policy(current, range < current.inputs.len()), Policy::Batchable)
            {
                next += 2;
            }
        }
    }
    Some(next)
}

pub(super) fn outputs_start(after: &AfterInputs, end: usize) -> usize {
    let mut next = end;
    let mut i = 0;
    while i < after.observed.len() {
        let width = observed_width(&after.observed[i]);
        next += width;
        i += 1;
    }
    i = 0;
    while i < after.expansion_fields.len() {
        next += 1 + after.expansion_fields[i];
        i += 1;
    }
    next
}

fn observed_width(group: &Observed) -> usize {
    let output = if group.ranged_output { 3 } else { 1 };
    let input = ranged_input_width(&group.ranged_input);
    1 + 2 * group.singleton_inputs + group.singleton_outputs + group.dynamic_bindings + input + output
}

fn ranged_input_width(range: &Option<ObservedRange>) -> usize {
    let Some(range) = range else { return 1 };
    let caches = if range.authored_state && range.fields == range.direct_fields { 1 } else { range.direct_fields };
    // One count binding, two bounds and one traversal.
    4 + caches
}

pub(super) fn lookup<'a, A: Sil>(a: &A, value: &'a A::E, input: bool) -> Option<&'a A::E> {
    let Expr::Call(op, args) = a.expr(value) else { return None };
    let expected: &[u8] = if input { b"OpCovInputIdx" } else { b"OpAuthOutputIdx" };
    if op != expected || args.len() != 2 {
        return None;
    }
    if !lookup_owner(a, &args[0], input) {
        return None;
    }
    Some(&args[1])
}

fn lookup_owner<A: Sil>(a: &A, owner: &A::E, input: bool) -> bool {
    if input { named(a, owner, COV) } else { active(a, owner) }
}
