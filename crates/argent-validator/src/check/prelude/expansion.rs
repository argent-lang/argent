use alloc::vec::Vec;

use super::{
    LocalType, Syntax, constant, digest, initialized_field, int, local, parameter, slice, state_field, unchanged, unique_local,
};
use crate::ast::{Program, Sil, named, unary};

#[derive(Clone, Copy)]
pub enum PackedType {
    Int,
    Temporal,
    Bool,
    Byte,
    Pubkey,
    Sig,
    Datasig,
    Handle,
    FixedBytes(usize),
    Unsupported,
}

pub struct PackedField {
    pub local: Vec<u8>,
    pub ty: PackedType,
}

/// A source digest declaration and its resolved memory-state fields in source order.
pub struct Expansion {
    pub state: Vec<u8>,
    pub digest: Vec<u8>,
    pub initializer: Vec<u8>,
    pub memory: Vec<u8>,
    pub preimage: Vec<u8>,
    pub fields: Vec<PackedField>,
}

/// One claim from the entry witness plan.
pub struct ExpansionWitness {
    pub state: Vec<u8>,
    pub digest: Vec<u8>,
    pub memory: Vec<u8>,
    pub preimage: Vec<u8>,
    pub width: usize,
}

pub(super) fn start<A: Sil>(a: &A, body: &[A::S], at: usize, expansions: &[Expansion]) -> Option<usize> {
    if at > body.len() {
        return None;
    }
    if expansions.is_empty() {
        return Some(at);
    }
    let first = &expansions[0];
    let mut i = at;
    while i < body.len() {
        if digest(a, body, i, &first.preimage, &first.digest) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Match authentication and every unpack declaration starting at `at`.
pub fn expansion<A: Syntax>(
    a: &A,
    contract: &A::Contract,
    func: &A::Func,
    mut at: usize,
    source: &[Expansion],
    witnesses: &[ExpansionWitness],
) -> Option<usize> {
    let body = a.body(func);
    if at > body.len() || source.len() != witnesses.len() {
        return None;
    }
    let mut i = 0;
    while i < source.len() {
        let Some(end) = one(a, contract, func, at, &source[i], &witnesses[i]) else { return None };
        at = end;
        i += 1;
    }
    Some(at)
}

fn one<A: Syntax>(
    a: &A,
    contract: &A::Contract,
    func: &A::Func,
    at: usize,
    source: &Expansion,
    witness: &ExpansionWitness,
) -> Option<usize> {
    let preimage = &*source.preimage;
    let commitment = &*source.digest;
    let body = a.body(func);
    if preimage != &*witness.preimage
        || commitment != &*witness.digest
        || *source.state != *witness.state
        || *source.memory != *witness.memory
        || !parameter(a, func, preimage, Some(witness.width))
        || !parameter(a, func, commitment, None)
        || !state_field(a, contract, preimage, None)
        || !digest_field(a, contract, source)
        || !constant(a, contract, preimage, None, None)
        || !constant(a, contract, commitment, None, None)
        || !digest(a, body, at, preimage, commitment)
        || !unchanged(a, body, at, preimage)
        || !unchanged(a, body, at, commitment)
    {
        return None;
    }
    unpack(a, contract, func, at + 1, source, witness.width)
}

fn field_position<A: Program>(a: &A, contract: &A::Contract, name: &[u8]) -> Option<usize> {
    let mut at = None;
    let mut i = 0;
    while i < a.fields_len(contract) {
        let Some(actual) = a.field(contract, i) else { return None };
        if actual == name {
            if at.is_some() {
                return None;
            }
            at = Some(i);
        }
        i += 1;
    }
    at
}

fn digest_field<A: Syntax>(a: &A, contract: &A::Contract, source: &Expansion) -> bool {
    let Some(i) = field_position(a, contract, &source.digest) else { return false };
    initialized_field(a, contract, i, &source.initializer, 32)
}

fn unpack<A: Syntax>(a: &A, contract: &A::Contract, func: &A::Func, mut at: usize, source: &Expansion, width: usize) -> Option<usize> {
    let body = a.body(func);
    let mut offset = 0;
    let mut i = 0;
    while i < source.fields.len() {
        let field = &source.fields[i];
        let Some((len, ty)) = encoding(field.ty) else { return None };
        if len > width - offset {
            return None;
        }
        let end = offset + len;
        let Some(value) = local(a, body, at, &field.local) else { return None };
        if a.local_type(&body[at]) != ty
            || !decoded(a, value, &source.preimage, field.ty, offset, end)
            || !unique_local(a, contract, func, at, &field.local)
        {
            return None;
        }
        offset = end;
        at += 1;
        i += 1;
    }
    if offset == width { Some(at) } else { None }
}

fn encoding(source: PackedType) -> Option<(usize, LocalType)> {
    match source {
        PackedType::Int => Some((8, LocalType::Int)),
        PackedType::Temporal => Some((8, LocalType::Temporal)),
        PackedType::Bool => Some((1, LocalType::Boolean)),
        PackedType::Byte => Some((1, LocalType::Byte)),
        PackedType::Pubkey => Some((32, LocalType::Pubkey)),
        PackedType::Sig => Some((65, LocalType::Sig)),
        PackedType::Datasig => Some((64, LocalType::Datasig)),
        PackedType::Handle => Some((32, LocalType::FixedBytes(32))),
        PackedType::FixedBytes(len) => Some((len, LocalType::FixedBytes(len))),
        PackedType::Unsupported => None,
    }
}

fn decoded<A: Syntax>(a: &A, expr: &A::E, preimage: &[u8], ty: PackedType, start: usize, end: usize) -> bool {
    match ty {
        PackedType::Bool => {
            let Some(byte) = unary(a, expr, b"bool") else { return false };
            indexed(a, byte, preimage, start)
        }
        PackedType::Byte => indexed(a, expr, preimage, start),
        PackedType::Int => number(a, expr, preimage, start, end),
        PackedType::Temporal => {
            let Some(number_expr) = unary(a, expr, b"temporal") else { return false };
            number(a, number_expr, preimage, start, end)
        }
        PackedType::Pubkey | PackedType::Sig | PackedType::Datasig | PackedType::Handle | PackedType::FixedBytes(_) => {
            let crate::ast::Expr::Call(cast, args) = a.expr(expr) else { return false };
            args.len() == 1 && byte_cast(cast, end - start) && slice(a, &args[0], preimage, start, end)
        }
        PackedType::Unsupported => false,
    }
}

fn indexed<A: Syntax>(a: &A, expr: &A::E, preimage: &[u8], offset: usize) -> bool {
    let Some((source, index)) = a.index(expr) else { return false };
    named(a, source, preimage) && int(a, index, offset)
}

fn number<A: Sil>(a: &A, expr: &A::E, preimage: &[u8], start: usize, end: usize) -> bool {
    let Some(inner) = unary(a, expr, b"OpBin2Num") else { return false };
    slice(a, inner, preimage, start, end)
}

fn byte_cast(name: &[u8], width: usize) -> bool {
    let prefix: &[u8] = b"byte[";
    name.len() >= 7 && &name[..5] == prefix && name[name.len() - 1] == b']' && decimal_width(name, width)
}

fn decimal_width(name: &[u8], mut width: usize) -> bool {
    let mut end = name.len() - 1;
    let mut valid = false;
    while end > 5 {
        end -= 1;
        if name[end] != b'0' + (width % 10) as u8 {
            break;
        }
        width /= 10;
        if width == 0 {
            valid = end == 5;
            break;
        }
    }
    valid
}
