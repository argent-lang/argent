//! Validate the generated functions that implement checked range indexing
//! and authored state digests.

use alloc::vec::Vec;

use crate::ast::{Cardinality, Emits, Expr, Op, Program, Sil, Ty, named, unary};
use crate::generated_names;

pub const RANGE_INDEX: &[u8] = const { generated_names::CHECKED_RANGE_INDEX.as_bytes() };
const INDEX: &[u8] = const { generated_names::RANGE_INDEX.as_bytes() };
const COUNT: &[u8] = const { generated_names::RANGE_COUNT.as_bytes() };
pub const DIGEST_PREFIX: &[u8] = const { generated_names::DIGEST_PREFIX.as_bytes() };

pub enum ReturnType {
    Int,
    Bytes32,
    Other,
}

pub enum Statement<'a, E> {
    Require(&'a E, bool),
    Return(&'a [E]),
    Other,
}

pub trait Syntax: Program {
    fn attributes_len(&self, f: &Self::Func) -> usize;
    fn returns_tuple(&self, f: &Self::Func) -> bool;
    fn returns_len(&self, f: &Self::Func) -> usize;
    fn return_type(&self, f: &Self::Func, i: usize) -> Option<ReturnType>;
    fn custom_parameter_type<'a>(&self, f: &'a Self::Func, i: usize) -> Option<&'a [u8]>;
    fn statement<'a>(&self, s: &'a Self::S) -> Statement<'a, Self::E>;
}

pub trait RangeSource: Syntax {
    type Observe;
    type Observed;
    type Spawn;
    type SpawnOutput;

    fn observes<'a>(&self, entry: &'a Self::Entry) -> &'a [Self::Observe];
    fn observed_inputs<'a>(&self, observe: &'a Self::Observe) -> &'a [Self::Observed];
    fn observed_outputs<'a>(&self, observe: &'a Self::Observe) -> &'a [Self::Observed];
    fn observed_cardinality(&self, observed: &Self::Observed) -> Cardinality;
    fn spawns<'a>(&self, entry: &'a Self::Entry) -> &'a [Self::Spawn];
    fn spawn_outputs<'a>(&self, spawn: &'a Self::Spawn) -> &'a [Self::SpawnOutput];
    fn spawned_cardinality(&self, output: &Self::SpawnOutput) -> Cardinality;
}

fn any_observed_range<A: RangeSource>(a: &A, items: &[A::Observed]) -> bool {
    let mut i = 0;
    while i < items.len() {
        if matches!(a.observed_cardinality(&items[i]), Cardinality::Range) {
            return true;
        }
        i += 1;
    }
    false
}

fn any_spawned_range<A: RangeSource>(a: &A, outputs: &[A::SpawnOutput]) -> bool {
    let mut i = 0;
    while i < outputs.len() {
        if matches!(a.spawned_cardinality(&outputs[i]), Cardinality::Range) {
            return true;
        }
        i += 1;
    }
    false
}

fn any_input_range<A: RangeSource>(a: &A, inputs: &[A::Input]) -> bool {
    let mut i = 0;
    while i < inputs.len() {
        if matches!(a.input(&inputs[i]).1, Cardinality::Range) {
            return true;
        }
        i += 1;
    }
    false
}

fn any_output_range<A: RangeSource>(a: &A, outputs: &[A::Output]) -> bool {
    let mut i = 0;
    while i < outputs.len() {
        if matches!(a.output(&outputs[i]).1, Cardinality::Range) {
            return true;
        }
        i += 1;
    }
    false
}

fn any_observe_range<A: RangeSource>(a: &A, observes: &[A::Observe]) -> bool {
    let mut i = 0;
    while i < observes.len() {
        let observe = &observes[i];
        if any_observed_range(a, a.observed_inputs(observe)) || any_observed_range(a, a.observed_outputs(observe)) {
            return true;
        }
        i += 1;
    }
    false
}

fn any_spawn_range<A: RangeSource>(a: &A, spawns: &[A::Spawn]) -> bool {
    let mut i = 0;
    while i < spawns.len() {
        if any_spawned_range(a, a.spawn_outputs(&spawns[i])) {
            return true;
        }
        i += 1;
    }
    false
}

fn entry_needs_range<A: RangeSource>(a: &A, entry: &A::Entry) -> bool {
    if any_input_range(a, a.inputs(entry)) || any_observe_range(a, a.observes(entry)) || any_spawn_range(a, a.spawns(entry)) {
        return true;
    }
    match a.emits(entry) {
        Emits::Outputs(outputs) => any_output_range(a, outputs),
        _ => false,
    }
}

pub fn needs_range<A: RangeSource>(a: &A, entries: &[A::Entry]) -> bool {
    let mut i = 0;
    while i < entries.len() {
        if entry_needs_range(a, &entries[i]) {
            return true;
        }
        i += 1;
    }
    false
}

fn plain_helper<A: Syntax>(a: &A, f: &A::Func, params: usize) -> bool {
    !a.entrypoint(f) && a.attributes_len(f) == 0 && !a.returns_tuple(f) && a.params_len(f) == params && a.returns_len(f) == 1
}

fn int_param<A: Syntax>(a: &A, f: &A::Func, position: usize, expected: &[u8]) -> bool {
    matches!(a.param(f, position), Some((name, crate::ast::Ty::Int)) if name == expected)
}

fn lower_bound<A: Syntax>(a: &A, s: &A::S) -> bool {
    let Statement::Require(e, false) = a.statement(s) else { return false };
    let Expr::Binary(Op::Ge, left, right) = a.expr(e) else { return false };
    named(a, left, INDEX) && matches!(a.expr(right), Expr::Int(0))
}

fn upper_bound<A: Syntax>(a: &A, s: &A::S) -> bool {
    let Statement::Require(e, false) = a.statement(s) else { return false };
    let Expr::Binary(Op::Lt, left, right) = a.expr(e) else { return false };
    named(a, left, INDEX) && named(a, right, COUNT)
}

fn return_value<'a, A: Syntax>(a: &A, s: &'a A::S) -> Option<&'a A::E> {
    let Statement::Return(exprs) = a.statement(s) else { return None };
    if exprs.len() == 1 { Some(&exprs[0]) } else { None }
}

/// Check the entire body, including both guards before the sole return.
pub fn range_body<A: Syntax>(a: &A, body: &[A::S]) -> bool {
    if body.len() != 3 || !lower_bound(a, &body[0]) || !upper_bound(a, &body[1]) {
        return false;
    }
    let Some(value) = return_value(a, &body[2]) else { return false };
    named(a, value, INDEX)
}

/// Recognize the exact generated declaration and body.
pub fn range_function<A: Syntax>(a: &A, f: &A::Func) -> bool {
    a.func_name(f) == RANGE_INDEX
        && plain_helper(a, f, 2)
        && int_param(a, f, 0, INDEX)
        && int_param(a, f, 1, COUNT)
        && matches!(a.return_type(f, 0), Some(ReturnType::Int))
        && range_body(a, a.body(f))
}

/// Require exactly one checked range helper if the source declares any
/// ranged interaction, including clauses with no indexed expression use.
pub fn check<A: RangeSource>(a: &A, entries: &[A::Entry], contract: &A::Contract) -> bool {
    let functions = a.funcs(contract);
    let required = needs_range(a, entries);
    match unique_function(a, functions, RANGE_INDEX) {
        Ok(None) => !required,
        Ok(Some(i)) => required && range_function(a, &functions[i]),
        Err(()) => false,
    }
}

fn unique_function<A: Program>(a: &A, functions: &[A::Func], name: &[u8]) -> Result<Option<usize>, ()> {
    let mut found = None;
    let mut i = 0;
    while i < functions.len() {
        if a.func_name(&functions[i]) == name {
            if found.is_some() {
                return Err(());
            }
            found = Some(i);
        }
        i += 1;
    }
    Ok(found)
}

pub enum Dimension {
    Scalar,
    Fixed,
    Dynamic,
}

pub struct StorageField<'a> {
    pub name: &'a [u8],
    pub type_name: &'a [u8],
    pub dimension: Dimension,
    pub actor_type: bool,
    pub virtual_slot: bool,
}

/// Read a contract-local naming table and the bound source declarations.
pub trait DigestLayout {
    type State;
    fn state_for_helper(&self, helper: &[u8]) -> Option<Self::State>;
    fn authored_type(&self, state: &Self::State) -> Option<&[u8]>;
    fn fields_len(&self, state: &Self::State) -> Option<usize>;
    fn field(&self, state: &Self::State, index: usize) -> Option<StorageField<'_>>;
    /// A missing expansion binding fails independently of a field that has
    /// no expansion declaration.
    fn expansion(&self, state: &Self::State, field: &[u8]) -> Option<Option<Self::State>>;
}

pub fn digest_name(name: &[u8]) -> bool {
    let len = DIGEST_PREFIX.len();
    name.len() >= len && &name[..len] == DIGEST_PREFIX
}

fn same_bytes(left: &[u8], right: &[u8]) -> bool {
    left == right
}

fn unpack_cast<'a, A: Sil>(a: &A, e: &'a A::E, field: &StorageField<'_>) -> Option<&'a A::E> {
    let name = field.type_name;
    match field.dimension {
        Dimension::Dynamic => None,
        Dimension::Fixed => {
            if same_bytes(name, b"byte") {
                unary(a, e, b"byte[]")
            } else {
                None
            }
        }
        Dimension::Scalar => {
            if same_bytes(name, b"int") {
                unary(a, e, b"__as_cast_byte[8]")
            } else if same_bytes(name, b"temporal") {
                let Some(inner) = unary(a, e, b"__as_cast_byte[8]") else { return None };
                unary(a, inner, b"int")
            } else if same_bytes(name, b"bool") {
                let Some(inner) = unary(a, e, b"__as_cast_byte[1]") else { return None };
                unary(a, inner, b"__as_cast_int")
            } else if field.actor_type
                || same_bytes(name, b"byte")
                || same_bytes(name, b"pubkey")
                || same_bytes(name, b"sig")
                || same_bytes(name, b"datasig")
                || same_bytes(name, b"cov_id")
                || same_bytes(name, b"p2sh")
            {
                unary(a, e, b"byte[]")
            } else {
                None
            }
        }
    }
}

fn projection<A: Sil>(a: &A, mut e: &A::E, path: &[Vec<u8>]) -> bool {
    let mut i = path.len();
    while i > 1 {
        i -= 1;
        let Expr::Field(source, name) = a.expr(e) else { return false };
        if !same_bytes(name, &path[i]) {
            return false;
        }
        e = source;
    }
    named(a, e, &path[0])
}

fn packed_field<A: Sil, D: DigestLayout>(a: &A, layout: &D, state: &D::State, index: usize, e: &A::E, path: &[Vec<u8>]) -> bool {
    let Some(field) = layout.field(state, index) else { return false };
    let Some(value) = unpack_cast(a, e, &field) else { return false };
    let Some(expansion) = layout.expansion(state, field.name) else { return false };
    match expansion {
        Some(expanded) => {
            let mut nested = path.to_vec();
            nested.push(field.name.to_vec());
            digest_payload(a, layout, &expanded, value, &nested)
        }
        None => {
            let Expr::Field(source, name) = a.expr(value) else { return false };
            !field.virtual_slot && name == field.name && projection(a, source, path)
        }
    }
}

fn digest_payload<A: Sil, D: DigestLayout>(a: &A, layout: &D, state: &D::State, e: &A::E, path: &[Vec<u8>]) -> bool {
    let Some(cast) = unary(a, e, b"blake3") else { return false };
    let Some(bytes) = unary(a, cast, b"byte[]") else { return false };
    let Some(count) = layout.fields_len(state) else { return false };
    if count == 0 {
        return matches!(a.expr(bytes), Expr::Array(Ty::FixedBytes(0), values) if values.is_empty());
    }
    digest_fields(a, layout, state, count - 1, bytes, path)
}

fn digest_fields<A: Sil, D: DigestLayout>(a: &A, layout: &D, state: &D::State, last: usize, bytes: &A::E, path: &[Vec<u8>]) -> bool {
    if last == 0 {
        return packed_field(a, layout, state, 0, bytes, path);
    }
    let Expr::Binary(Op::Add, left, right) = a.expr(bytes) else { return false };
    packed_field(a, layout, state, last, right, path) && digest_fields(a, layout, state, last - 1, left, path)
}

/// Check the exact scalar digest declaration and packed-payload expression.
pub fn digest_function<A: Syntax, D: DigestLayout>(a: &A, layout: &D, f: &A::Func) -> bool {
    let name = a.func_name(f);
    if !digest_name(name) || !plain_helper(a, f, 1) {
        return false;
    }
    let Some(ReturnType::Bytes32) = a.return_type(f, 0) else {
        return false;
    };
    let Some(state) = layout.state_for_helper(name) else { return false };
    let Some(expected_type) = layout.authored_type(&state) else { return false };
    let Some(actual_type) = a.custom_parameter_type(f, 0) else { return false };
    if actual_type != expected_type {
        return false;
    }
    let Some((parameter, _)) = a.param(f, 0) else { return false };
    let mut expected_name = name.to_vec();
    expected_name.extend_from_slice(b"_value");
    if !same_bytes(parameter, &expected_name) {
        return false;
    }
    let body = a.body(f);
    if body.len() != 1 {
        return false;
    }
    let Some(payload) = return_value(a, &body[0]) else { return false };
    digest_payload(a, layout, &state, payload, &[expected_name])
}

/// Validate every declaration in the reserved digest namespace. The entry
/// checks are responsible for linking required calls to these declarations.
pub fn check_digests<A: Syntax, D: DigestLayout>(a: &A, layout: &D, contract: &A::Contract) -> bool {
    check_digest_declarations(a, layout, a.funcs(contract))
}

fn check_digest_declarations<A: Syntax, D: DigestLayout>(a: &A, layout: &D, functions: &[A::Func]) -> bool {
    let mut i = 0;
    while i < functions.len() {
        let f = &functions[i];
        let name = a.func_name(f);
        if digest_name(name) {
            let Ok(Some(_)) = unique_function(a, functions, name) else { return false };
            if !digest_function(a, layout, f) {
                return false;
            }
        }
        i += 1;
    }
    true
}
