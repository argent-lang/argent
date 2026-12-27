//! Check the contiguous prelude for source `observes` declarations.

use alloc::vec::Vec;

use crate::ast::{Expr, Op, Sil, Stmt, falls_through, generated, named, preserves};

mod range;

/// Views of the few Sil nodes whose children are absent from the shared reader.
pub trait Syntax: Sil {
    /// Full local type spelling, including dimensions, and modifier count.
    fn declaration_type(&self, stmt: &Self::S) -> Option<(Vec<u8>, usize)>;
    fn assignment<'a>(&self, stmt: &'a Self::S) -> Option<(&'a [u8], &'a Self::E)>;
    fn append<'a>(&self, expr: &'a Self::E) -> Option<(&'a Self::E, &'a [Self::E])>;
    fn record<'a>(&self, expr: &'a Self::E) -> Option<(&'a [u8], usize)>;
    fn record_field<'a>(&self, expr: &'a Self::E, index: usize) -> Option<(&'a [u8], &'a Self::E)>;
}

/// Source declarations in order, with resolved names, layout and witness ABI.
pub struct Group {
    pub name: Vec<u8>,
    /// Authored entry argument or active storage field.
    pub covenant_source: Vec<u8>,
    pub inputs: Vec<Input>,
    pub outputs: Vec<Output>,
}

pub struct Slot {
    pub name: Vec<u8>,
    pub range: Option<Range>,
}

pub struct Range {
    pub minimum: i64,
    pub maximum: i64,
    /// Generated stem for this range, including its group and declaration index.
    pub stem: Vec<u8>,
}

pub struct Input {
    pub slot: Slot,
    pub actor: Actor,
    pub layout: Layout,
}

pub struct Output {
    pub slot: Slot,
    /// Resolved local actor identity, if the declaration references one.
    pub binding: Option<usize>,
}

pub enum Actor {
    Current(Option<Template>),
    Static(Template),
    Value(Template),
    Inferred { binding: usize, hash_witness: Vec<u8>, template: Template },
    Witness(Template),
}

pub struct Template {
    pub prefix: Vec<u8>,
    pub suffix: Vec<u8>,
    pub lengths_are_bytes: bool,
    pub hash: Vec<u8>,
}

pub struct Layout {
    pub physical_type: Vec<u8>,
    pub authored_type: Option<Vec<u8>>,
    pub identity: bool,
    /// Source fields in layout order, including inaccessible expanded fields.
    pub fields: Vec<Field>,
}

pub enum Field {
    Direct { source: Vec<u8>, physical: Vec<u8>, ty: Vec<u8> },
    Unavailable,
}

#[derive(Clone, Copy)]
enum Side {
    Input,
    Output,
}

trait Slotted {
    fn slot(&self) -> &Slot;
}

impl Slotted for Input {
    fn slot(&self) -> &Slot {
        &self.slot
    }
}

impl Slotted for Output {
    fn slot(&self) -> &Slot {
        &self.slot
    }
}

fn range_index<T: Slotted>(items: &[T]) -> Option<usize> {
    let mut found = items.len();
    let mut index = 0;
    while index < items.len() {
        if let Some(range) = &items[index].slot().range {
            if found != items.len() || range.minimum < 0 || range.minimum > range.maximum {
                return None;
            }
            found = index;
        }
        index += 1;
    }
    Some(found)
}

fn qualified(group: &Group, handle: &[u8]) -> Vec<u8> {
    let mut stem = group.name.clone();
    stem.push(b'_');
    stem.extend_from_slice(handle);
    stem
}

fn at<T>(body: &[T], index: usize) -> Option<&T> {
    if index < body.len() { Some(&body[index]) } else { None }
}

fn integer<A: Sil>(a: &A, expr: &A::E, value: i64) -> bool {
    matches!(a.expr(expr), Expr::Int(actual) if actual == value)
}

fn let_value<'a, A: Syntax>(a: &A, stmt: &'a A::S, name: &[u8], ty: &[u8]) -> Option<&'a A::E> {
    let Stmt::Let(actual, _, Some(value)) = a.stmt(stmt) else { return None };
    let Some((actual_ty, modifiers)) = a.declaration_type(stmt) else { return None };
    let actual_ty: &[u8] = &actual_ty;
    if actual == name && actual_ty == ty && modifiers == 0 { Some(value) } else { None }
}

fn count<A: Sil>(a: &A, expr: &A::E, side: Side, covenant: &[u8]) -> bool {
    let expected: &[u8] = match side {
        Side::Input => b"OpCovInputCount",
        Side::Output => b"OpCovOutputCount",
    };
    match a.expr(expr) {
        Expr::Call(op, args) => op == expected && args.len() == 1 && named(a, &args[0], covenant),
        _ => false,
    }
}

fn count_minus<A: Sil>(a: &A, expr: &A::E, side: Side, covenant: &[u8], excluded: i64) -> bool {
    if excluded == 0 {
        return count(a, expr, side, covenant);
    }
    match a.expr(expr) {
        Expr::Binary(Op::Sub, left, right) => count(a, left, side, covenant) && integer(a, right, excluded),
        _ => false,
    }
}

fn fixed_count<A: Sil>(a: &A, stmt: &A::S, side: Side, covenant: &[u8], expected: i64) -> bool {
    let Stmt::Require(value) = a.stmt(stmt) else { return false };
    match a.expr(value) {
        Expr::Binary(Op::Eq, left, right) => count(a, left, side, covenant) && integer(a, right, expected),
        _ => false,
    }
}

fn range_bound<A: Sil>(a: &A, stmt: &A::S, name: &[u8], limit: i64, minimum: bool) -> bool {
    let Stmt::Require(value) = a.stmt(stmt) else { return false };
    let (left, right) = match a.expr(value) {
        Expr::Binary(Op::Ge, left, right) if minimum => (left, right),
        Expr::Binary(Op::Le, left, right) if !minimum => (left, right),
        _ => return false,
    };
    named(a, left, name) && integer(a, right, limit)
}

fn range_count<A: Syntax>(a: &A, part: &[A::S], side: Side, covenant: &[u8], range: &Range, excluded: i64) -> bool {
    if part.len() < 3 {
        return false;
    }
    let suffix: &[u8] = match side {
        Side::Input => b"_count",
        Side::Output => b"_output_count",
    };
    let name = generated(&range.stem, suffix);
    let Some(value) = let_value(a, &part[0], &name, b"int") else { return false };
    count_minus(a, value, side, covenant, excluded)
        && range_bound(a, &part[1], &name, range.minimum, true)
        && range_bound(a, &part[2], &name, range.maximum, false)
}

fn lookup<'a, A: Syntax>(a: &A, stmt: &'a A::S, name: &[u8], side: Side, covenant: &[u8]) -> Option<&'a A::E> {
    let Some(value) = let_value(a, stmt, name, b"int") else { return None };
    let Expr::Call(op, args) = a.expr(value) else { return None };
    let expected: &[u8] = match side {
        Side::Input => b"OpCovInputIdx",
        Side::Output => b"OpCovOutputIdx",
    };
    if op == expected && args.len() == 2 && named(a, &args[0], covenant) { Some(&args[1]) } else { None }
}

struct Selection<'a> {
    covenant: &'a [u8],
    side: Side,
    range: usize,
    total: usize,
}

fn singleton_slot<A: Syntax>(a: &A, stmt: &A::S, name: &[u8], selection: &Selection<'_>, index: usize) -> bool {
    let Some(slot) = lookup(a, stmt, name, selection.side, selection.covenant) else { return false };
    if index < selection.range {
        integer(a, slot, index as i64)
    } else {
        count_minus(a, slot, selection.side, selection.covenant, (selection.total - index) as i64)
    }
}

fn template_length<A: Sil>(a: &A, expr: &A::E, name: &[u8], bytes: bool) -> bool {
    if bytes { matches!(a.expr(expr), Expr::Length(value) if named(a, value, name)) } else { named(a, expr, name) }
}

fn authenticates<A: Syntax>(a: &A, stmt: &A::S, input: &Input, index: &[u8], state: &[u8], singleton_app: bool) -> bool {
    let Some(value) = let_value(a, stmt, state, &input.layout.physical_type) else { return false };
    let Expr::Call(op, args) = a.expr(value) else { return false };
    if singleton_app && matches!(&input.actor, Actor::Current(_)) {
        return op == (b"readInputState" as &[u8]) && args.len() == 1 && named(a, &args[0], index);
    }
    let template = match &input.actor {
        Actor::Current(Some(t)) | Actor::Static(t) | Actor::Value(t) | Actor::Inferred { template: t, .. } | Actor::Witness(t) => t,
        Actor::Current(None) => return false,
    };
    op == (b"readInputStateWithTemplate" as &[u8])
        && args.len() == 4
        && named(a, &args[0], index)
        && template_length(a, &args[1], &template.prefix, template.lengths_are_bytes)
        && template_length(a, &args[2], &template.suffix, template.lengths_are_bytes)
        && named(a, &args[3], &template.hash)
}

/// Find the first guaranteed input supplying this inferred actor. An optional
/// input cannot establish a binding, and a fixed or authored value needs none.
fn inferred_input(inputs: &[Input], binding: usize) -> Option<usize> {
    let mut index = 0;
    while index < inputs.len() {
        let input = &inputs[index];
        if let Actor::Inferred { binding: id, .. } = &input.actor
            && *id == binding
        {
            match &input.slot.range {
                None => return Some(index),
                Some(range) if range.minimum > 0 => return Some(index),
                Some(_) => {}
            }
        }
        index += 1;
    }
    None
}

fn same_binding(output: &Output, expected: usize) -> bool {
    matches!(output.binding, Some(id) if id == expected)
}

fn first_output(outputs: &[Output], expected: usize) -> usize {
    let mut index = 0;
    while index < outputs.len() && !same_binding(&outputs[index], expected) {
        index += 1;
    }
    index
}

fn inferred_binding<A: Syntax>(a: &A, group: &Group, body: &[A::S], at_index: usize, output: usize) -> Option<usize> {
    let Some(binding) = group.outputs[output].binding else { return Some(at_index) };
    if first_output(&group.outputs, binding) != output {
        return Some(at_index);
    }
    let Some(input) = inferred_input(&group.inputs, binding) else { return Some(at_index) };
    let Actor::Inferred { template, hash_witness, .. } = &group.inputs[input].actor else { return None };
    let Some(stmt) = at(body, at_index) else { return None };
    let Some(value) = let_value(a, stmt, &template.hash, b"byte[32]") else { return None };
    if named(a, value, hash_witness) { Some(at_index + 1) } else { None }
}

fn inferred_bindings<A: Syntax>(a: &A, group: &Group, body: &[A::S], mut at_index: usize) -> Option<usize> {
    let mut index = 0;
    while index < group.outputs.len() {
        let Some(next) = inferred_binding(a, group, body, at_index, index) else { return None };
        at_index = next;
        index += 1;
    }
    Some(at_index)
}

fn check_group<A: Syntax>(a: &A, group: &Group, body: &[A::S], mut start: usize, singleton_app: bool) -> Option<usize> {
    let covenant = generated(&group.name, b"_cov_id");
    let Some(stmt) = at(body, start) else { return None };
    let Some(value) = let_value(a, stmt, &covenant, b"byte[32]") else { return None };
    if !named(a, value, &group.covenant_source) {
        return None;
    }
    start += 1;
    let inputs = group.inputs.len();
    let outputs = group.outputs.len();
    if inputs > i64::MAX as usize || outputs > i64::MAX as usize {
        return None;
    }
    let Some(input_range) = range_index(&group.inputs) else { return None };
    let Some(output_range) = range_index(&group.outputs) else { return None };
    if input_range == inputs {
        let Some(stmt) = at(body, start) else { return None };
        if !fixed_count(a, stmt, Side::Input, &covenant, inputs as i64) {
            return None;
        }
        start += 1;
    }
    if output_range == outputs {
        let Some(stmt) = at(body, start) else { return None };
        if !fixed_count(a, stmt, Side::Output, &covenant, outputs as i64) {
            return None;
        }
        start += 1;
    } else {
        let Some(range) = &group.outputs[output_range].slot.range else { return None };
        if !range_count(a, &body[start..], Side::Output, &covenant, range, (outputs - 1) as i64) {
            return None;
        }
        start += 3;
    }
    if input_range < inputs {
        let Some(range) = &group.inputs[input_range].slot.range else { return None };
        if !range_count(a, &body[start..], Side::Input, &covenant, range, (inputs - 1) as i64) {
            return None;
        }
        let Some(next) = range::declarations(a, &group.inputs[input_range].layout, range, body, start + 3) else { return None };
        start = next;
    }

    let Some(next) = inferred_bindings(a, group, body, start) else { return None };
    let Some(next) = read_inputs(a, group, body, next, &covenant, input_range, singleton_app) else { return None };
    read_outputs(a, group, body, next, &covenant, output_range)
}

fn has_inferred_provider(group: &Group, input: usize) -> bool {
    let Actor::Inferred { binding, .. } = &group.inputs[input].actor else { return true };
    let binding = *binding;
    let Some(provider) = inferred_input(&group.inputs, binding) else { return false };
    provider == input && first_output(&group.outputs, binding) < group.outputs.len()
}

fn read_input<A: Syntax>(
    a: &A,
    group: &Group,
    body: &[A::S],
    next: usize,
    selection: &Selection<'_>,
    index: usize,
    singleton_app: bool,
) -> Option<usize> {
    if !has_inferred_provider(group, index) {
        return None;
    }
    let input = &group.inputs[index];
    let Some(stmt) = at(body, next) else { return None };
    if let Some(range) = &input.slot.range {
        return if range::read(a, stmt, input, range, selection.covenant, index as i64, singleton_app) {
            Some(next + 1)
        } else {
            None
        };
    }
    let stem = qualified(group, &input.slot.name);
    let idx_name = generated(&stem, b"_input_idx");
    if !singleton_slot(a, stmt, &idx_name, selection, index) {
        return None;
    }
    let Some(auth) = at(body, next + 1) else { return None };
    if authenticates(a, auth, input, &idx_name, &generated(&stem, b"_state"), singleton_app) { Some(next + 2) } else { None }
}

fn read_inputs<A: Syntax>(
    a: &A,
    group: &Group,
    body: &[A::S],
    mut next: usize,
    covenant: &[u8],
    input_range: usize,
    singleton_app: bool,
) -> Option<usize> {
    let selection = Selection { covenant, side: Side::Input, range: input_range, total: group.inputs.len() };
    let mut index = 0;
    while index < group.inputs.len() {
        let Some(end) = read_input(a, group, body, next, &selection, index, singleton_app) else { return None };
        next = end;
        index += 1;
    }
    Some(next)
}

fn read_output<A: Syntax>(a: &A, group: &Group, body: &[A::S], next: usize, selection: &Selection<'_>, index: usize) -> Option<usize> {
    if index == selection.range {
        return Some(next);
    }
    let Some(stmt) = at(body, next) else { return None };
    let stem = qualified(group, &group.outputs[index].slot.name);
    let idx_name = generated(&stem, b"_output_idx");
    if singleton_slot(a, stmt, &idx_name, selection, index) { Some(next + 1) } else { None }
}

fn read_outputs<A: Syntax>(
    a: &A,
    group: &Group,
    body: &[A::S],
    mut next: usize,
    covenant: &[u8],
    output_range: usize,
) -> Option<usize> {
    let selection = Selection { covenant, side: Side::Output, range: output_range, total: group.outputs.len() };
    let mut index = 0;
    while index < group.outputs.len() {
        let Some(end) = read_output(a, group, body, next, &selection, index) else { return None };
        next = end;
        index += 1;
    }
    Some(next)
}

/// Consume all observations in source order, starting at a prefix boundary
/// established by the caller. An entry without observations consumes nothing.
pub fn check<A: Syntax>(a: &A, groups: &[Group], body: &[A::S], mut start: usize, singleton_app: bool) -> Option<usize> {
    if start > body.len() {
        return None;
    }
    let mut index = 0;
    while index < groups.len() {
        let Some(next) = check_group(a, &groups[index], body, start, singleton_app) else { return None };
        start = next;
        index += 1;
    }
    Some(start)
}

fn preserves_lengths<A: Syntax>(a: &A, stmt: &A::S, template: &Template) -> bool {
    preserves(a, stmt, &template.prefix) && preserves(a, stmt, &template.suffix)
}

fn preserves_value<A: Syntax>(a: &A, stmt: &A::S, input: &Input) -> bool {
    match &input.actor {
        Actor::Value(template) | Actor::Witness(template) => {
            preserves_lengths(a, stmt, template) && preserves(a, stmt, &template.hash)
        }
        Actor::Inferred { template, hash_witness, .. } => preserves_lengths(a, stmt, template) && preserves(a, stmt, hash_witness),
        // Static hashes and current-actor lengths may be materialized by the
        // earlier template section, whose provider is checked at its boundary.
        Actor::Static(template) => preserves_lengths(a, stmt, template),
        Actor::Current(_) => true,
    }
}

fn preserves_group_sources<A: Syntax>(a: &A, stmt: &A::S, group: &Group) -> bool {
    if !preserves(a, stmt, &group.covenant_source) {
        return false;
    }
    let mut input = 0;
    while input < group.inputs.len() && preserves_value(a, stmt, &group.inputs[input]) {
        input += 1;
    }
    input == group.inputs.len()
}

fn reaches_section<A: Syntax>(a: &A, stmt: &A::S, groups: &[Group]) -> bool {
    if !falls_through(a, stmt) {
        return false;
    }
    let mut group = 0;
    while group < groups.len() && preserves_group_sources(a, stmt, &groups[group]) {
        group += 1;
    }
    group == groups.len()
}

/// Check that earlier sections leave the observation sources intact.
pub(super) fn preserves_prefix<A: Syntax>(a: &A, groups: &[Group], body: &[A::S], end: usize) -> bool {
    if end > body.len() {
        return false;
    }
    let mut i = 0;
    while i < end && reaches_section(a, &body[i], groups) {
        i += 1;
    }
    i == end
}

fn declares<A: Syntax>(a: &A, stmt: &A::S, expected: &[u8]) -> bool {
    matches!(a.stmt(stmt), Stmt::Let(name, _, _) if name == expected)
}

/// Standalone entry gate for callers that have yet to establish a full prefix
/// boundary. Find the first covenant declaration, then use the same cursor
/// matcher. Earlier statements must preserve the source bindings.
pub fn locate<A: Syntax>(a: &A, groups: &[Group], body: &[A::S], singleton_app: bool) -> Option<(usize, usize)> {
    if groups.is_empty() {
        return Some((0, 0));
    }
    let first = generated(&groups[0].name, b"_cov_id");
    let mut start = 0;
    while start < body.len() && !declares(a, &body[start], &first) && reaches_section(a, &body[start], groups) {
        start += 1;
    }
    let Some(end) = check(a, groups, body, start, singleton_app) else { return None };
    Some((start, end))
}
