//! Exact statement cursors for the current covenant's entry prelude.

use alloc::vec::Vec;

use crate::ast::{COV, Expr, Kind, Op, Read, Sil, Stmt, Ty, active, generated, named, unary};

mod cache;
mod position;

/// Extra borrowed syntax used by ranged input caches. Types use canonical
/// Sil syntax, preserving both nominal names and each array dimension.
pub trait Syntax: Sil {
    fn local_type(&self, stmt: &Self::S) -> Option<Vec<u8>>;
    fn assignment<'a>(&self, stmt: &'a Self::S) -> Option<(&'a [u8], &'a Self::E)>;
    fn append<'a>(&self, expr: &'a Self::E) -> Option<(&'a Self::E, &'a [Self::E])>;
    fn literal<'a>(&self, expr: &'a Self::E) -> Option<(&'a [u8], usize)>;
    fn literal_field<'a>(&self, expr: &'a Self::E, index: usize) -> Option<(&'a [u8], &'a Self::E)>;
}

pub struct Local {
    pub name: Vec<u8>,
    pub constant: Vec<u8>,
}

/// Source uses of a target, in static actor identity order. Each actor occurs once.
pub struct ActorUses {
    pub owner: bool,
    pub fixed_actor: bool,
    pub current_input: bool,
    pub observed_input: bool,
    pub current_route: bool,
    pub dispatch_input: bool,
    pub script: Local,
}

pub struct Locals {
    pub actors: Vec<ActorUses>,
    pub singleton_app: bool,
    pub prefix_len: Local,
    pub suffix_len: Local,
}

pub struct Handle {
    pub name: Vec<u8>,
    pub range: Option<(i64, i64)>,
}

pub struct Template {
    pub name: Vec<u8>,
    pub prefix: Vec<u8>,
    pub suffix: Vec<u8>,
    pub byte_witnesses: bool,
}

pub struct Field {
    pub source: Vec<u8>,
    pub physical: Vec<u8>,
    pub element_type: Vec<u8>,
    pub identity: bool,
}

pub struct Input {
    pub handle: Handle,
    pub fixed_actor: bool,
    pub same_actor: bool,
    pub fixed_script: Vec<u8>,
    pub template: Option<Template>,
    pub physical_type: Vec<u8>,
    pub authored_type: Vec<u8>,
    pub identity_layout: bool,
    pub authored_state: bool,
    pub fields: Vec<Field>,
}

pub struct Current {
    pub kind: Kind,
    pub actor_leads_delegate: bool,
    pub actor_has_delegate_entry: bool,
    pub locals: Locals,
    pub inputs: Vec<Input>,
    pub outputs: Vec<Handle>,
}

pub use position::{AfterInputs, BeforeLocals, Observed, ObservedRange};

/// Standalone gate with source-derived offsets around other preludes.
/// The individual cursors allow composition with checks for those preludes.
pub fn check<A: Syntax>(a: &A, current: &Current, before: &BeforeLocals, after: &AfterInputs, body: &[A::S]) -> Option<usize> {
    let Some(start) = position::locals_start(current, before) else { return None };
    let Some(inputs) = check_locals(a, &current.locals, body, start) else { return None };
    let Some(end) = check_inputs(a, current, body, inputs) else { return None };
    let outputs = position::outputs_start(after, end);
    let Some(next) = check_outputs(a, current, body, outputs) else { return None };
    // No earlier successful exit may bypass one of these preludes.
    let mut i = 0;
    while i < next && crate::ast::falls_through(a, &body[i]) {
        i += 1;
    }
    if i == next { Some(next) } else { None }
}

pub fn check_locals<A: Sil>(a: &A, locals: &Locals, body: &[A::S], start: usize) -> Option<usize> {
    if start > body.len() {
        return None;
    }
    let mut next = start;
    let mut i = 0;
    let mut reads_self = false;
    while i < locals.actors.len() {
        let actor = &locals.actors[i];
        if needs_script(actor) {
            if !script_local(a, body, next, &actor.script) {
                break;
            }
            next += 1;
        }
        reads_self |= reads_actor(actor, locals.singleton_app);
        i += 1;
    }
    if i != locals.actors.len() {
        return None;
    }
    if reads_self {
        if !length_local(a, body, next, &locals.prefix_len) || !length_local(a, body, next + 1, &locals.suffix_len) {
            return None;
        }
        next += 2;
    }
    Some(next)
}

fn needs_script(actor: &ActorUses) -> bool {
    actor.dispatch_input || (actor.fixed_actor && !actor.owner && (actor.current_input || actor.current_route))
}

fn reads_actor(actor: &ActorUses, singleton_app: bool) -> bool {
    actor.owner && !singleton_app && (actor.current_input || actor.observed_input)
}

fn script_local<A: Sil>(a: &A, body: &[A::S], next: usize, script: &Local) -> bool {
    // The two-byte version precedes the 35-byte P2SH script.
    let Some(value) = binding(a, body, next, &script.name, Ty::FixedBytes(37)) else { return false };
    named(a, value, &script.constant)
}

fn length_local<A: Sil>(a: &A, body: &[A::S], position: usize, local: &Local) -> bool {
    let Some(value) = binding(a, body, position, &local.name, Ty::Int) else { return false };
    let Some(argument) = unary(a, value, b"int") else { return false };
    named(a, argument, &local.constant)
}

enum Policy {
    Batchable,
    OptionalDelegate,
    LeaderFixed,
    LeaderRange,
    Delegate,
}

fn policy(current: &Current, has_input_range: bool) -> Policy {
    if matches!(current.kind, Kind::Delegate) {
        return Policy::Delegate;
    }
    if !current.inputs.is_empty() || current.actor_leads_delegate {
        return if has_input_range { Policy::LeaderRange } else { Policy::LeaderFixed };
    }
    if current.actor_has_delegate_entry && no_mandatory_outputs(&current.outputs) {
        Policy::OptionalDelegate
    } else {
        Policy::Batchable
    }
}

fn no_mandatory_outputs(outputs: &[Handle]) -> bool {
    let mut i = 0;
    while i < outputs.len() && is_optional(&outputs[i]) {
        i += 1;
    }
    i == outputs.len()
}

fn is_optional(handle: &Handle) -> bool {
    matches!(handle.range, Some((0, _)))
}

pub fn check_inputs<A: Syntax>(a: &A, current: &Current, body: &[A::S], start: usize) -> Option<usize> {
    if start > body.len() {
        return None;
    }
    let inputs = &current.inputs[..];
    let Some(range) = input_range(inputs) else { return None };
    let policy = policy(current, range < inputs.len());
    if matches!(policy, Policy::Batchable) {
        return Some(start);
    }
    let Some(value) = binding(a, body, start, COV, Ty::FixedBytes(32)) else { return None };
    let Some(input) = unary(a, value, b"OpInputCovenantId") else { return None };
    if !active(a, input) {
        return None;
    }
    let mut next = start + 1;
    let slot_offset = match policy {
        Policy::OptionalDelegate => {
            return if active_slot(a, body, next, Op::Eq) { Some(next + 1) } else { None };
        }
        Policy::LeaderFixed => {
            if !count_guard(a, body, next, Op::Eq, true, inputs.len() + 1) {
                return None;
            }
            next += 1;
            if !inputs.is_empty() {
                if !active_slot(a, body, next, Op::Eq) {
                    return None;
                }
                next += 1;
            }
            1
        }
        Policy::LeaderRange => {
            if !active_slot(a, body, next, Op::Eq) {
                return None;
            }
            next += 1;
            1
        }
        Policy::Delegate => {
            if inputs.len() != 1
                || range != 1
                || !count_guard(a, body, next, Op::Ge, true, 2)
                || !active_slot(a, body, next + 1, Op::Ne)
            {
                return None;
            }
            next += 2;
            0
        }
        Policy::Batchable => return None,
    };
    check_members(a, body, next, inputs, range, slot_offset, current.locals.singleton_app)
}

fn check_members<A: Syntax>(
    a: &A,
    body: &[A::S],
    start: usize,
    inputs: &[Input],
    range: usize,
    offset: usize,
    singleton_app: bool,
) -> Option<usize> {
    let mut next = start;
    let mut i = 0;
    while i < inputs.len() {
        let slot = member_slot(i, range, inputs.len(), offset);
        let Some(end) = check_member(a, body, next, &inputs[i], slot, singleton_app) else { break };
        next = end;
        i += 1;
    }
    if i == inputs.len() { Some(next) } else { None }
}

enum MemberSlot {
    Singleton { ordinal: usize, from_end: bool },
    Range { offset: usize, excluded: usize },
}

fn member_slot(i: usize, range: usize, len: usize, offset: usize) -> MemberSlot {
    if i == range {
        MemberSlot::Range { offset: i + offset, excluded: len }
    } else {
        MemberSlot::Singleton { ordinal: singleton_ordinal(i, range, len, offset), from_end: i > range }
    }
}

fn check_member<A: Syntax>(a: &A, body: &[A::S], next: usize, input: &Input, slot: MemberSlot, singleton_app: bool) -> Option<usize> {
    match slot {
        MemberSlot::Range { offset, excluded } => cache::ranged(a, singleton_app, body, next, input, offset, excluded),
        MemberSlot::Singleton { ordinal, from_end } => {
            let index = generated(&input.handle.name, b"_input_idx");
            if singleton(a, body, next, &index, true, from_end, ordinal)
                && authenticate(a, singleton_app, body, next + 1, input, &index)
            {
                Some(next + 2)
            } else {
                None
            }
        }
    }
}

fn singleton_ordinal(i: usize, range: usize, len: usize, offset: usize) -> usize {
    if i < range { i + offset } else { len - i }
}

fn input_range(inputs: &[Input]) -> Option<usize> {
    let mut range = inputs.len();
    let mut i = 0;
    while i < inputs.len() {
        let Some(next) = range_at(&inputs[i].handle, i, range, inputs.len()) else { break };
        range = next;
        i += 1;
    }
    if i == inputs.len() { Some(range) } else { None }
}

fn range_at(handle: &Handle, i: usize, range: usize, len: usize) -> Option<usize> {
    match handle.range {
        Some((minimum, maximum)) if range == len && minimum >= 0 && maximum >= minimum => Some(i),
        Some(_) => None,
        None => Some(range),
    }
}

pub fn check_outputs<A: Sil>(a: &A, current: &Current, body: &[A::S], start: usize) -> Option<usize> {
    if start > body.len() {
        return None;
    }
    let outputs = &current.outputs[..];
    let mut range = outputs.len();
    let mut i = 0;
    while i < outputs.len() {
        let Some(next) = range_at(&outputs[i], i, range, outputs.len()) else { break };
        range = next;
        i += 1;
    }
    if i != outputs.len() {
        return None;
    }
    let mut next = start;
    if range == outputs.len() {
        if !count_guard(a, body, next, Op::Eq, false, outputs.len()) {
            return None;
        }
        next += 1;
    }
    i = 0;
    while i < outputs.len() {
        let Some(end) = check_output(a, body, next, outputs, i, range) else { break };
        next = end;
        i += 1;
    }
    if i != outputs.len() {
        return None;
    }
    if matches!(current.kind, Kind::Leader) && !current.inputs.is_empty() {
        let Some((left, right)) = guard(a, body, next, Op::Eq) else { return None };
        let Some(owner) = unary(a, left, b"OpCovOutputCount") else { return None };
        if !named(a, owner, COV) || !count_expr(a, right, false) {
            return None;
        }
        next += 1;
    }
    Some(next)
}

fn check_output<A: Sil>(a: &A, body: &[A::S], next: usize, outputs: &[Handle], i: usize, range: usize) -> Option<usize> {
    let handle = &outputs[i];
    if let Some(bounds) = handle.range {
        let count = generated(&handle.name, b"_output_count");
        if bounded_count(a, body, next, &count, false, outputs.len() - 1, bounds) { Some(next + 3) } else { None }
    } else {
        let index = generated(&handle.name, b"_output_idx");
        let ordinal = singleton_ordinal(i, range, outputs.len(), 0);
        if singleton(a, body, next, &index, false, i > range, ordinal) { Some(next + 1) } else { None }
    }
}

fn authenticate<A: Syntax>(a: &A, singleton_app: bool, body: &[A::S], next: usize, input: &Input, index: &[u8]) -> bool {
    if input.fixed_actor {
        let Some((left, right)) = guard(a, body, next, Op::Eq) else { return false };
        let Expr::Indexed(Read::InputScriptPubKey, idx) = a.expr(left) else { return false };
        return named(a, idx, index)
            && if input.same_actor {
                matches!(a.expr(right), Expr::Indexed(Read::InputScriptPubKey, active_index) if active(a, active_index))
            } else {
                matches!(unary(a, right, b"byte[]"), Some(script) if named(a, script, &input.fixed_script))
            };
    }
    let state = generated(&input.handle.name, b"_state");
    let Some(value) = typed_binding(a, body, next, &state, &input.physical_type, true) else { return false };
    let Some(value) = value else { return false };
    if singleton_app && input.same_actor {
        return matches!(unary(a, value, b"readInputState"), Some(idx) if named(a, idx, index));
    }
    let Some(template) = &input.template else { return false };
    let Expr::Call(name, args) = a.expr(value) else { return false };
    name == (b"readInputStateWithTemplate" as &[u8])
        && args.len() == 4
        && named(a, &args[0], index)
        && length(a, &args[1], &template.prefix, template.byte_witnesses)
        && length(a, &args[2], &template.suffix, template.byte_witnesses)
        && named(a, &args[3], &template.name)
}

fn length<A: Sil>(a: &A, expr: &A::E, witness: &[u8], bytes: bool) -> bool {
    if bytes { matches!(a.expr(expr), Expr::Length(source) if named(a, source, witness)) } else { named(a, expr, witness) }
}

fn binding<'a, A: Sil>(a: &A, body: &'a [A::S], position: usize, name: &[u8], ty: Ty) -> Option<&'a A::E> {
    if position >= body.len() {
        return None;
    }
    let Stmt::Let(local, actual, value) = a.stmt(&body[position]) else { return None };
    if local != name {
        return None;
    }
    match ty {
        Ty::Int if matches!(actual, Ty::Int) => value,
        Ty::FixedBytes(n) if matches!(actual, Ty::FixedBytes(m) if n == m) => value,
        _ => None,
    }
}

fn typed_binding<'a, A: Syntax>(
    a: &A,
    body: &'a [A::S],
    position: usize,
    name: &[u8],
    ty: &[u8],
    initialized: bool,
) -> Option<Option<&'a A::E>> {
    if position >= body.len() {
        return None;
    }
    let stmt = &body[position];
    let Stmt::Let(local, _, value) = a.stmt(stmt) else { return None };
    if local != name || value.is_some() != initialized {
        return None;
    }
    let Some(actual) = a.local_type(stmt) else { return None };
    if &actual[..] == ty { Some(value) } else { None }
}

fn guard<'a, A: Sil>(a: &A, body: &'a [A::S], position: usize, op: Op) -> Option<(&'a A::E, &'a A::E)> {
    if position >= body.len() {
        return None;
    }
    let Stmt::Require(expr) = a.stmt(&body[position]) else { return None };
    let Expr::Binary(actual, left, right) = a.expr(expr) else { return None };
    if actual == op { Some((left, right)) } else { None }
}

fn integer<A: Sil>(a: &A, expr: &A::E, expected: i64) -> bool {
    matches!(a.expr(expr), Expr::Int(value) if value == expected)
}

fn ordinal<A: Sil>(a: &A, expr: &A::E, expected: usize) -> bool {
    expected <= i64::MAX as usize && integer(a, expr, expected as i64)
}

fn count_expr<A: Sil>(a: &A, expr: &A::E, input: bool) -> bool {
    matches!(super::mixed::count_owner(a, expr, input), Some(true))
}

fn count_guard<A: Sil>(a: &A, body: &[A::S], next: usize, op: Op, input: bool, expected: usize) -> bool {
    let Some((left, right)) = guard(a, body, next, op) else { return false };
    count_expr(a, left, input) && ordinal(a, right, expected)
}

fn active_slot<A: Sil>(a: &A, body: &[A::S], next: usize, op: Op) -> bool {
    let Some((left, right)) = guard(a, body, next, op) else { return false };
    if !active(a, right) {
        return false;
    }
    let Some(index) = position::lookup(a, left, true) else { return false };
    integer(a, index, 0)
}

fn singleton<A: Sil>(a: &A, body: &[A::S], next: usize, name: &[u8], input: bool, from_end: bool, expected: usize) -> bool {
    let Some(value) = binding(a, body, next, name, Ty::Int) else { return false };
    let Some(index) = position::lookup(a, value, input) else { return false };
    if from_end {
        matches!(a.expr(index), Expr::Binary(Op::Sub, count, distance)
            if count_expr(a, count, input) && ordinal(a, distance, expected))
    } else {
        ordinal(a, index, expected)
    }
}

fn bounded_count<A: Sil>(a: &A, body: &[A::S], next: usize, name: &[u8], input: bool, excluded: usize, bounds: (i64, i64)) -> bool {
    if next >= body.len() || body.len() - next < 3 {
        return false;
    }
    let Some(value) = binding(a, body, next, name, Ty::Int) else { return false };
    let valid_count = if excluded == 0 {
        count_expr(a, value, input)
    } else {
        matches!(a.expr(value), Expr::Binary(Op::Sub, count, literal)
            if count_expr(a, count, input) && ordinal(a, literal, excluded))
    };
    valid_count && bound_guard(a, body, next + 1, name, Op::Ge, bounds.0) && bound_guard(a, body, next + 2, name, Op::Le, bounds.1)
}

fn bound_guard<A: Sil>(a: &A, body: &[A::S], next: usize, name: &[u8], op: Op, limit: i64) -> bool {
    let Some((left, right)) = guard(a, body, next, op) else { return false };
    named(a, left, name) && integer(a, right, limit)
}
