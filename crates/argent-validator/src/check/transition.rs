//! Check one source route at its exact position in a retained statement list.
use super::terms::{Kind, Tree};
use crate::ast::{Expr, Op, Read, Stmt};
use alloc::vec::Vec;

const BYTE_CAST: &[u8] = b"byte[]";
const TEMPLATE_CAST: &[u8] = b"byte[32]";
const AUTH_OUTPUT_INDEX: &[u8] = b"OpAuthOutputIdx";
const COV_OUTPUT_INDEX: &[u8] = b"OpCovOutputIdx";
const COV_INPUT_INDEX: &[u8] = b"OpCovInputIdx";
const CURRENT_PROOF: &[u8] = b"validateOutputState";
const INPUT_PROOF: &[u8] = b"validateOutputStateWithInputTemplate";
const WITNESS_PROOF: &[u8] = b"validateOutputStateWithTemplate";

pub type Name = Vec<u8>;

pub trait Syntax: Tree {
    /// Type of a local declaration, including whether it has modifiers.
    fn local_type<'a>(&self, stmt: &'a Self::S) -> LocalType<'a>;
}

pub enum LocalType<'a> {
    Int,
    Bytes32,
    Custom(&'a [u8]),
    Other,
}

pub struct Route {
    pub location: Location,
    pub output: Output,
    pub state: State,
}

pub enum Location {
    Single(Name),
    Range(Range),
}

pub struct Range {
    pub count: Name,
    pub position: Name,
    pub maximum: i64,
    pub start: i64,
    pub index: RangeIndex,
}

pub enum RangeIndex {
    Current,
    Observed(Name),
    Spawned(Name),
}

pub enum State {
    Absent,
    /// A scalar identifier stays in the validation operand or field projections.
    Inline,
    /// A scalar expression is bound to the source temporary.
    Scalar,
    /// The range count uses the array's length and each iteration reads its item.
    Array,
    /// Stateless script validation retains only the literal array's length.
    ArrayLiteral(i64),
}

pub enum Output {
    ExactSelf,
    Current(CurrentActor),
    Foreign(Materialized),
}

/// Static relationships and plans for a constructed current-covenant route.
pub struct CurrentActor {
    pub empty_self: bool,
    pub fixed: Option<Name>,
    pub materialized: Option<Materialized>,
}

pub enum Script {
    ActiveInput,
    Fixed,
}

/// Select when the route only needs an exact script comparison.
pub fn current_script(empty_self: bool, ranged: bool, has_state: bool, fixed: bool) -> Option<Script> {
    if empty_self && (!ranged || !has_state) {
        Some(Script::ActiveInput)
    } else if fixed {
        Some(Script::Fixed)
    } else {
        None
    }
}

pub struct Materialized {
    pub source_type: Name,
    pub source_binding: Name,
    pub layout: Layout,
    pub selector: Option<Selector>,
    pub proof: Proof,
}

pub struct Layout {
    pub source_storage_identity: bool,
    pub storage_physical_identity: bool,
    pub storage_fields: usize,
    pub ty: Name,
    pub binding: Name,
    pub fields: Vec<Field>,
}

pub struct Field {
    pub name: Name,
    pub value: FieldValue,
}

pub enum FieldValue {
    Copy(Name),
    Digest(Name, Vec<PackedField>),
    ZeroTemplate,
    Generated(Name),
    TemplateTable { ty: Name, templates: Vec<Name> },
    DigestTable(Name),
    DigestTemplates(Vec<Name>),
}

pub struct PackedField {
    pub name: Name,
    pub encoding: Encoding,
    pub expanded: Option<Vec<PackedField>>,
}

pub enum Encoding {
    Bytes,
    Int,
    Temporal,
    Bool,
}

pub struct Selector {
    pub index: Name,
    pub template: Name,
    pub table: Name,
    pub value: Ordinal,
    pub variants: i64,
}

pub enum Ordinal {
    Fixed(i64),
    Binding(Name),
}

pub enum Proof {
    Current,
    Input { index: InputIndex, guaranteed: bool, authenticated_template: bool, prefix: Name, suffix: Name, template: Template },
    Witness { prefix: Name, suffix: Name, template: Template },
}

pub enum InputIndex {
    Single(Name),
    Range { covenant: Name, position: i64 },
}

pub enum Template {
    Binding(Name),
    Expanded { ty: Name, fields: Vec<(Name, Name)> },
}

pub struct Matched<'a, E> {
    pub next: usize,
    /// The retained expression corresponding to the authored state operand.
    pub source: Option<&'a E>,
}

#[expect(clippy::question_mark, reason = "Aeneas does not model Option's Try::branch")]
pub fn check<'a, A: Syntax>(
    a: &A,
    route: &Route,
    target: &'a [A::S],
    start: usize,
    selector_in_scope: bool,
) -> Option<Matched<'a, A::E>> {
    match &route.location {
        Location::Single(_) => scalar(a, route, target, start, None, selector_in_scope),
        Location::Range(range) => {
            let Some((next, source)) = range_count(a, range, &route.state, target, start) else { return None };
            if next >= target.len() {
                return None;
            }
            let Stmt::For { ident, start, end, max, body } = a.stmt(&target[next]) else { return None };
            if !same_name(ident, &range.position)
                || !int(a, start, 0)
                || !ident_is(a, end, &range.count)
                || !int(a, max, range.maximum)
            {
                return None;
            }
            let Some(item) = scalar(a, route, body, 0, source, selector_in_scope) else { return None };
            if item.next == body.len() { Some(Matched { next: next + 1, source }) } else { None }
        }
    }
}

fn range_count<'a, A: Syntax>(
    a: &A,
    range: &Range,
    state: &State,
    target: &'a [A::S],
    start: usize,
) -> Option<(usize, Option<&'a A::E>)> {
    if matches!(state, State::Absent) {
        return Some((start, None));
    }
    if start >= target.len() {
        return None;
    }
    let Stmt::Require(eq) = a.stmt(&target[start]) else { return None };
    let Expr::Binary(Op::Eq, actual, count) = a.expr(eq) else { return None };
    if !ident_is(a, count, &range.count) {
        return None;
    }
    let source = match state {
        State::ArrayLiteral(n) if int(a, actual, *n) => None,
        State::Array => {
            let Expr::Length(source) = a.expr(actual) else { return None };
            Some(source)
        }
        _ => return None,
    };
    Some((start + 1, source))
}

fn scalar<'a, A: Syntax>(
    a: &A,
    route: &Route,
    target: &'a [A::S],
    start: usize,
    array: Option<&A::E>,
    selector_in_scope: bool,
) -> Option<Matched<'a, A::E>> {
    if start >= target.len() {
        return None;
    }
    match &route.output {
        Output::ExactSelf => script_check(a, &target[start], start, &route.location, None),
        Output::Current(actor) => {
            let ranged = matches!(route.location, Location::Range(_));
            let has_state = !matches!(route.state, State::Absent);
            match current_script(actor.empty_self, ranged, has_state, actor.fixed.is_some()) {
                Some(Script::ActiveInput) => script_check(a, &target[start], start, &route.location, None),
                Some(Script::Fixed) => {
                    let Some(name) = &actor.fixed else { return None };
                    script_check(a, &target[start], start, &route.location, Some(name))
                }
                None => {
                    let Some(facts) = &actor.materialized else { return None };
                    materialized(a, route, facts, target, start, array, selector_in_scope)
                }
            }
        }
        Output::Foreign(facts) => materialized(a, route, facts, target, start, array, selector_in_scope),
    }
}

fn script_check<'a, A: Syntax>(
    a: &A,
    stmt: &'a A::S,
    start: usize,
    location: &Location,
    fixed: Option<&[u8]>,
) -> Option<Matched<'a, A::E>> {
    let Stmt::Require(eq) = a.stmt(stmt) else { return None };
    let Expr::Binary(Op::Eq, actual, expected) = a.expr(eq) else { return None };
    let Expr::Indexed(Read::OutputScriptPubKey, index) = a.expr(actual) else { return None };
    if output_index(a, index, location) && script(a, expected, fixed) { Some(Matched { next: start + 1, source: None }) } else { None }
}

fn script<A: Syntax>(a: &A, expr: &A::E, fixed: Option<&[u8]>) -> bool {
    match fixed {
        None => {
            let Expr::Indexed(Read::InputScriptPubKey, index) = a.expr(expr) else { return false };
            active(a, index)
        }
        Some(name) => {
            matches!(a.expr(expr), Expr::Call(cast, args) if cast == BYTE_CAST && args.len() == 1 && ident_is(a, &args[0], name))
        }
    }
}

fn active<A: Syntax>(a: &A, expr: &A::E) -> bool {
    matches!(a.expr(expr), Expr::ActiveInputIndex)
}

fn output_index<A: Syntax>(a: &A, expr: &A::E, location: &Location) -> bool {
    match location {
        Location::Single(name) => ident_is(a, expr, name),
        Location::Range(range) => match &range.index {
            RangeIndex::Current => {
                matches!(a.expr(expr), Expr::Call(name, args) if name == AUTH_OUTPUT_INDEX && args.len() == 2
                    && active(a, &args[0]) && range_position(a, &args[1], range))
            }
            RangeIndex::Observed(covenant) => {
                matches!(a.expr(expr), Expr::Call(name, args) if name == COV_OUTPUT_INDEX && args.len() == 2
                    && ident_is(a, &args[0], covenant) && range_position(a, &args[1], range))
            }
            RangeIndex::Spawned(indices) => array_item(a, expr, indices, &range.position),
        },
    }
}

fn range_position<A: Syntax>(a: &A, expr: &A::E, range: &Range) -> bool {
    if range.start == 0 {
        ident_is(a, expr, &range.position)
    } else {
        matches!(a.expr(expr), Expr::Binary(Op::Add, start, position)
            if int(a, start, range.start) && ident_is(a, position, &range.position))
    }
}

fn array_item<A: Syntax>(a: &A, expr: &A::E, array: &[u8], position: &[u8]) -> bool {
    let head = a.head(expr);
    if !matches!(head.kind, Kind::Index) || head.arity != 2 {
        return false;
    }
    let Some((_, values)) = a.child(expr, 0) else { return false };
    let Some((_, index)) = a.child(expr, 1) else { return false };
    ident_is(a, values, array) && ident_is(a, index, position)
}

#[expect(clippy::question_mark, reason = "Aeneas does not model Option's Try::branch")]
fn materialized<'a, A: Syntax>(
    a: &A,
    route: &Route,
    facts: &Materialized,
    target: &'a [A::S],
    start: usize,
    array: Option<&A::E>,
    selector_in_scope: bool,
) -> Option<Matched<'a, A::E>> {
    let layout = &facts.layout;
    if matches!(route.state, State::Absent) && layout.storage_fields != 0 {
        return None;
    }
    let Some(authored) = source_state(a, route, facts, target, start, array) else { return None };
    if layout.source_storage_identity && layout.storage_physical_identity && same_name(&layout.ty, &facts.source_type) {
        return finish(a, route, facts, target, authored, false, selector_in_scope);
    }
    let Some(value) = named_let(a, target, authored.next, &layout.binding, &layout.ty) else { return None };
    let binding: Option<&[u8]> = match route.state {
        State::Scalar | State::Array => Some(&facts.source_binding),
        _ => None,
    };
    let Some(inline) = physical_state(a, value, &layout.ty, &layout.fields, &route.state, binding) else { return None };
    let source = match authored.source {
        Some(value) => Some(value),
        None => inline,
    };
    let retained = Matched { next: authored.next + 1, source };
    finish(a, route, facts, target, retained, true, selector_in_scope)
}

#[expect(clippy::question_mark, reason = "Aeneas does not model Option's Try::branch")]
fn source_state<'a, A: Syntax>(
    a: &A,
    route: &Route,
    facts: &Materialized,
    target: &'a [A::S],
    start: usize,
    array: Option<&A::E>,
) -> Option<Matched<'a, A::E>> {
    match &route.state {
        State::Scalar => {
            let Some(value) = named_let(a, target, start, &facts.source_binding, &facts.source_type) else { return None };
            Some(Matched { next: start + 1, source: Some(value) })
        }
        State::Array => {
            let Some(value) = named_let(a, target, start, &facts.source_binding, &facts.source_type) else { return None };
            let Location::Range(range) = &route.location else { return None };
            let Some(values) = array else { return None };
            let Expr::Ident(array_name) = a.expr(values) else { return None };
            if array_item(a, value, array_name, &range.position) { Some(Matched { next: start + 1, source: None }) } else { None }
        }
        State::Absent | State::Inline => Some(Matched { next: start, source: None }),
        State::ArrayLiteral(_) => None,
    }
}

#[expect(clippy::question_mark, reason = "Aeneas does not model Option's Try::branch")]
fn finish<'a, A: Syntax>(
    a: &A,
    route: &Route,
    facts: &Materialized,
    target: &'a [A::S],
    retained: Matched<'a, A::E>,
    wrapped: bool,
    selector_in_scope: bool,
) -> Option<Matched<'a, A::E>> {
    let mut next = retained.next;
    if let Some(selector) = &facts.selector
        && !selector_in_scope
    {
        let Some(after) = selector_check(a, selector, target, next) else { return None };
        next = after;
    }
    invocation(a, route, facts, target, next, wrapped, retained.source)
}

fn invocation<'a, A: Syntax>(
    a: &A,
    route: &Route,
    facts: &Materialized,
    target: &'a [A::S],
    next: usize,
    wrapped: bool,
    mut source: Option<&'a A::E>,
) -> Option<Matched<'a, A::E>> {
    if next >= target.len() {
        return None;
    }
    let Stmt::Call(name, args) = a.stmt(&target[next]) else { return None };
    if !proof(a, name, args, &facts.proof) || !output_index(a, &args[0], &route.location) {
        return None;
    }
    if wrapped {
        if !ident_is(a, &args[1], &facts.layout.binding) {
            return None;
        }
    } else {
        match &route.state {
            State::Absent => {
                if !named_struct(a, &args[1], &facts.source_type, 0) {
                    return None;
                }
            }
            State::Inline => {
                if !is_ident(a, &args[1]) {
                    return None;
                }
                source = Some(&args[1]);
            }
            State::Scalar | State::Array => {
                if !ident_is(a, &args[1], &facts.source_binding) {
                    return None;
                }
            }
            State::ArrayLiteral(_) => return None,
        }
    }
    Some(Matched { next: next + 1, source })
}

fn named_let<'a, A: Syntax>(a: &A, stmts: &'a [A::S], i: usize, name: &[u8], ty: &[u8]) -> Option<&'a A::E> {
    if i >= stmts.len() {
        return None;
    }
    let Stmt::Let(local, _, value) = a.stmt(&stmts[i]) else { return None };
    let LocalType::Custom(actual) = a.local_type(&stmts[i]) else { return None };
    if local == name && actual == ty { value } else { None }
}

fn selector_check<A: Syntax>(a: &A, s: &Selector, target: &[A::S], i: usize) -> Option<usize> {
    if i > target.len() || target.len() - i < 4 {
        return None;
    }
    let Stmt::Let(name, _, Some(value)) = a.stmt(&target[i]) else { return None };
    let LocalType::Int = a.local_type(&target[i]) else { return None };
    if !same_name(name, &s.index) {
        return None;
    }
    let good_value = match &s.value {
        Ordinal::Fixed(n) => int(a, value, *n),
        Ordinal::Binding(name) => ident_is(a, value, name),
    };
    if !good_value
        || !selector_bound(a, &target[i + 1], &s.index, Op::Ge, 0)
        || !selector_bound(a, &target[i + 2], &s.index, Op::Lt, s.variants)
    {
        return None;
    }
    let Stmt::Let(name, _, Some(template)) = a.stmt(&target[i + 3]) else { return None };
    let LocalType::Bytes32 = a.local_type(&target[i + 3]) else { return None };
    if !same_name(name, &s.template) {
        return None;
    }
    let Expr::Call(cast, args) = a.expr(template) else { return None };
    if cast != TEMPLATE_CAST || args.len() != 1 {
        return None;
    }
    let Expr::Slice(table, start, end) = a.expr(&args[0]) else { return None };
    let Expr::Binary(Op::Add, end_offset, width) = a.expr(end) else { return None };
    if ident_is(a, table, &s.table)
        && selector_offset(a, start, &s.index)
        && selector_offset(a, end_offset, &s.index)
        && int(a, width, 32)
    {
        Some(i + 4)
    } else {
        None
    }
}

fn selector_bound<A: Syntax>(a: &A, stmt: &A::S, index: &[u8], op: Op, limit: i64) -> bool {
    let Stmt::Require(bound) = a.stmt(stmt) else { return false };
    let Expr::Binary(actual, value, n) = a.expr(bound) else { return false };
    let right_op = matches!((actual, op), (Op::Ge, Op::Ge) | (Op::Lt, Op::Lt));
    right_op && ident_is(a, value, index) && int(a, n, limit)
}

fn selector_offset<A: Syntax>(a: &A, expr: &A::E, index: &[u8]) -> bool {
    matches!(a.expr(expr), Expr::Binary(Op::Mul, i, width) if ident_is(a, i, index) && int(a, width, 32))
}

fn proof<A: Syntax>(a: &A, name: &[u8], args: &[A::E], proof: &Proof) -> bool {
    match proof {
        Proof::Current => name == CURRENT_PROOF && args.len() == 2,
        Proof::Input { index, guaranteed, authenticated_template, prefix, suffix, template } => {
            *guaranteed
                && *authenticated_template
                && name == INPUT_PROOF
                && args.len() == 6
                && input_index(a, &args[2], index)
                && ident_is(a, &args[3], prefix)
                && ident_is(a, &args[4], suffix)
                && template_value(a, &args[5], template)
        }
        Proof::Witness { prefix, suffix, template } => {
            name == WITNESS_PROOF
                && args.len() == 5
                && ident_is(a, &args[2], prefix)
                && ident_is(a, &args[3], suffix)
                && template_value(a, &args[4], template)
        }
    }
}

fn input_index<A: Syntax>(a: &A, expr: &A::E, index: &InputIndex) -> bool {
    match index {
        InputIndex::Single(name) => ident_is(a, expr, name),
        InputIndex::Range { covenant, position } => {
            matches!(a.expr(expr), Expr::Call(name, args) if name == COV_INPUT_INDEX && args.len() == 2
                && ident_is(a, &args[0], covenant) && int(a, &args[1], *position))
        }
    }
}

fn template_value<A: Syntax>(a: &A, expr: &A::E, template: &Template) -> bool {
    match template {
        Template::Binding(name) => ident_is(a, expr, name),
        Template::Expanded { ty, fields } => {
            if !named_struct(a, expr, ty, fields.len()) {
                return false;
            }
            let mut i = 0;
            while i < fields.len() && template_field(a, expr, i, &fields[i]) {
                i += 1;
            }
            i == fields.len()
        }
    }
}

fn template_field<A: Syntax>(a: &A, expr: &A::E, i: usize, field: &(Name, Name)) -> bool {
    let Some((label, value)) = a.child(expr, i) else { return false };
    same_name(label, &field.0) && ident_is(a, value, &field.1)
}

fn named_struct<A: Syntax>(a: &A, expr: &A::E, ty: &[u8], arity: usize) -> bool {
    let head = a.head(expr);
    matches!(head.kind, Kind::Struct) && head.name == ty && head.arity == arity
}

fn same_name(left: &[u8], right: &[u8]) -> bool {
    left == right
}

fn int<A: Syntax>(a: &A, expr: &A::E, value: i64) -> bool {
    matches!(a.expr(expr), Expr::Int(n) if n == value)
}

fn is_ident<A: Syntax>(a: &A, expr: &A::E) -> bool {
    matches!(a.expr(expr), Expr::Ident(_))
}

fn ident_is<A: Syntax>(a: &A, expr: &A::E, name: &[u8]) -> bool {
    matches!(a.expr(expr), Expr::Ident(actual) if actual == name)
}

fn physical_state<'a, A: Syntax>(
    a: &A,
    expr: &'a A::E,
    ty: &[u8],
    fields: &[Field],
    state: &State,
    binding: Option<&[u8]>,
) -> Option<Option<&'a A::E>> {
    if !named_struct(a, expr, ty, fields.len()) {
        return None;
    }
    physical_fields(a, expr, fields, state, binding, 0, None)
}

#[expect(clippy::question_mark, reason = "Aeneas does not model Option's Try::branch")]
fn physical_fields<'a, A: Syntax>(
    a: &A,
    expr: &'a A::E,
    fields: &[Field],
    state: &State,
    binding: Option<&[u8]>,
    i: usize,
    previous: Option<&'a A::E>,
) -> Option<Option<&'a A::E>> {
    if i == fields.len() {
        return Some(previous);
    }
    let Some(base) = physical_step(a, expr, i, &fields[i], state, binding, previous) else { return None };
    physical_fields(a, expr, fields, state, binding, i + 1, base)
}

#[expect(clippy::question_mark, reason = "Aeneas does not model Option's Try::branch")]
fn physical_step<'a, A: Syntax>(
    a: &A,
    expr: &'a A::E,
    i: usize,
    field: &Field,
    state: &State,
    binding: Option<&[u8]>,
    previous: Option<&'a A::E>,
) -> Option<Option<&'a A::E>> {
    let Some((label, value)) = a.child(expr, i) else { return None };
    if !same_name(label, &field.name) {
        return None;
    }
    let Some(base) = physical_field(a, value, &field.value, state) else { return None };
    let Some(base) = base else { return Some(previous) };
    let Expr::Ident(name) = a.expr(base) else { return None };
    if let Some(expected) = binding {
        if name != expected {
            return None;
        }
    } else if let Some(previous) = previous
        && !ident_is(a, previous, name)
    {
        return None;
    }
    Some(Some(base))
}

#[expect(clippy::question_mark, reason = "Aeneas does not model Option's Try::branch")]
fn physical_field<'a, A: Syntax>(a: &A, expr: &'a A::E, plan: &FieldValue, state: &State) -> Option<Option<&'a A::E>> {
    let valid = match plan {
        FieldValue::Copy(name) => {
            if matches!(state, State::Absent) {
                return None;
            }
            let Some(base) = field_base(a, expr, name) else { return None };
            return Some(Some(base));
        }
        FieldValue::Digest(name, fields) => {
            if matches!(state, State::Absent) {
                return None;
            }
            let Some(value) = payload_base(a, expr, fields) else { return None };
            if let Some(value) = value {
                let Some(base) = field_base(a, value, name) else { return None };
                return Some(Some(base));
            }
            true
        }
        FieldValue::ZeroTemplate => zeros(a, expr, 32),
        FieldValue::Generated(name) => ident_is(a, expr, name),
        FieldValue::TemplateTable { ty, templates } => {
            matches!(call_arg(a, expr, ty), Some(concat) if template_bytes(a, concat, templates))
        }
        FieldValue::DigestTable(table) => {
            matches!(digest_bytes(a, expr), Some(value) if ident_is(a, value, table))
        }
        FieldValue::DigestTemplates(templates) => {
            matches!(digest_bytes(a, expr), Some(concat) if template_bytes(a, concat, templates))
        }
    };
    if valid { Some(None) } else { None }
}

fn zeros<A: Syntax>(a: &A, expr: &A::E, size: usize) -> bool {
    let Expr::Array(crate::ast::Ty::FixedBytes(width), items) = a.expr(expr) else { return false };
    if width != size || items.len() != size {
        return false;
    }
    let mut i = 0;
    while i < size && zero_byte(a, &items[i]) {
        i += 1;
    }
    i == size
}

fn zero_byte<A: Syntax>(a: &A, expr: &A::E) -> bool {
    let Expr::Byte(value) = a.expr(expr) else { return false };
    value == 0
}

fn field_base<'a, A: Syntax>(a: &A, expr: &'a A::E, name: &[u8]) -> Option<&'a A::E> {
    match a.expr(expr) {
        Expr::Field(base, actual) if actual == name => Some(base),
        _ => None,
    }
}

fn call_arg<'a, A: Syntax>(a: &A, expr: &'a A::E, name: &[u8]) -> Option<&'a A::E> {
    match a.expr(expr) {
        Expr::Call(actual, args) if actual == name && args.len() == 1 => Some(&args[0]),
        _ => None,
    }
}

#[expect(clippy::question_mark, reason = "Aeneas does not model Option's Try::branch")]
fn digest_bytes<'a, A: Syntax>(a: &A, expr: &'a A::E) -> Option<&'a A::E> {
    let Some(bytes) = call_arg(a, expr, b"blake3") else { return None };
    call_arg(a, bytes, b"byte[]")
}

fn template_bytes<A: Syntax>(a: &A, mut expr: &A::E, templates: &[Name]) -> bool {
    if templates.is_empty() {
        return zeros(a, expr, 0);
    }
    let mut i = templates.len() - 1;
    while i > 0 {
        let Expr::Binary(Op::Add, left, right) = a.expr(expr) else { return false };
        if !ident_is(a, right, &templates[i]) {
            return false;
        }
        expr = left;
        i -= 1;
    }
    ident_is(a, expr, &templates[0])
}

/// Check the exact concatenation of the packed fields. All projections must
/// share the same base field path, including projections inside nested digests.
#[expect(clippy::question_mark, reason = "Aeneas does not model Option's Try::branch")]
fn payload_base<'a, A: Syntax>(a: &A, expr: &'a A::E, fields: &[PackedField]) -> Option<Option<&'a A::E>> {
    let Some(concat) = digest_bytes(a, expr) else { return None };
    if fields.is_empty() {
        return if zeros(a, concat, 0) { Some(None) } else { None };
    }
    payload_concat(a, concat, fields, fields.len() - 1)
}

#[expect(clippy::question_mark, reason = "Aeneas does not model Option's Try::branch")]
fn payload_concat<'a, A: Syntax>(a: &A, expr: &'a A::E, fields: &[PackedField], i: usize) -> Option<Option<&'a A::E>> {
    if i == 0 {
        return payload_field(a, expr, &fields[0]);
    }
    let Expr::Binary(Op::Add, left, right) = a.expr(expr) else { return None };
    let Some(last) = payload_field(a, right, &fields[i]) else { return None };
    let Some(previous) = payload_concat(a, left, fields, i - 1) else { return None };
    match (previous, last) {
        (Some(l), Some(r)) if !same_projection(a, l, r) => None,
        (None, value) => Some(value),
        (Some(l), _) => Some(Some(l)),
    }
}

#[expect(clippy::question_mark, reason = "Aeneas does not model Option's Try::branch")]
fn payload_field<'a, A: Syntax>(a: &A, value: &'a A::E, field: &PackedField) -> Option<Option<&'a A::E>> {
    let Some(raw) = unpack(a, value, &field.encoding) else { return None };
    let observed = match &field.expanded {
        None => Some(raw),
        Some(nested) => {
            let Some(projected) = payload_base(a, raw, nested) else { return None };
            projected
        }
    };
    match observed {
        None => Some(None),
        Some(observed) => {
            let Some(base) = field_base(a, observed, &field.name) else { return None };
            Some(Some(base))
        }
    }
}

#[expect(clippy::question_mark, reason = "Aeneas does not model Option's Try::branch")]
fn unpack<'a, A: Syntax>(a: &A, expr: &'a A::E, encoding: &Encoding) -> Option<&'a A::E> {
    match encoding {
        Encoding::Bytes => call_arg(a, expr, b"byte[]"),
        Encoding::Int => call_arg(a, expr, b"__as_cast_byte[8]"),
        Encoding::Temporal => {
            let Some(value) = call_arg(a, expr, b"__as_cast_byte[8]") else { return None };
            call_arg(a, value, b"int")
        }
        Encoding::Bool => {
            let Some(value) = call_arg(a, expr, b"__as_cast_byte[1]") else { return None };
            call_arg(a, value, b"__as_cast_int")
        }
    }
}

fn same_projection<A: Syntax>(a: &A, mut left: &A::E, mut right: &A::E) -> bool {
    loop {
        match (a.expr(left), a.expr(right)) {
            (Expr::Ident(l), Expr::Ident(r)) => return l == r,
            (Expr::Field(l, lf), Expr::Field(r, rf)) if lf == rf => {
                left = l;
                right = r;
            }
            _ => return false,
        }
    }
}
