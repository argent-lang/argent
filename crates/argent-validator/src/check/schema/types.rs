//! State field types preserve their exact syntax category and array dimensions.

use super::{Active, Model, Syntax, active_alias};

#[derive(Clone, Copy)]
pub enum SilBase<'a> {
    Int,
    Temporal,
    Bool,
    String,
    Pubkey,
    Sig,
    Datasig,
    Byte,
    Custom(&'a [u8]),
    Tuple,
}

#[derive(Clone, Copy)]
pub enum Base<'a> {
    Plain(SilBase<'a>),
    Bytes32,
    Connected(usize),
}

#[derive(Clone, Copy)]
pub enum Dimension {
    Fixed(usize),
    Dynamic,
    Inferred,
    Constant,
}

#[derive(Clone, Copy)]
pub struct FieldType<'a> {
    pub base: Base<'a>,
    pub array: Option<Dimension>,
}

fn same_base(expected: SilBase<'_>, actual: SilBase<'_>) -> bool {
    match expected {
        SilBase::Int => matches!(actual, SilBase::Int),
        SilBase::Temporal => matches!(actual, SilBase::Temporal),
        SilBase::Bool => matches!(actual, SilBase::Bool),
        SilBase::String => matches!(actual, SilBase::String),
        SilBase::Pubkey => matches!(actual, SilBase::Pubkey),
        SilBase::Sig => matches!(actual, SilBase::Sig),
        SilBase::Datasig => matches!(actual, SilBase::Datasig),
        SilBase::Byte => matches!(actual, SilBase::Byte),
        SilBase::Custom(name) => matches!(actual, SilBase::Custom(other) if name == other),
        SilBase::Tuple => false,
    }
}

fn same_dim(expected: Dimension, actual: Dimension) -> bool {
    match expected {
        Dimension::Fixed(n) => matches!(actual, Dimension::Fixed(m) if n == m),
        Dimension::Dynamic => matches!(actual, Dimension::Dynamic),
        Dimension::Inferred => matches!(actual, Dimension::Inferred),
        Dimension::Constant => false,
    }
}

pub(super) fn matches_field<A: Syntax>(
    a: &A,
    model: &impl Model,
    field: &A::Field,
    name: &[u8],
    expected: FieldType<'_>,
    active: Active,
) -> bool {
    let (actual_name, actual_base, dims) = a.field(field);
    if actual_name != name {
        return false;
    }
    let (base, prefix) = match expected.base {
        Base::Plain(base) => (base, 0),
        Base::Bytes32 => {
            if dims.is_empty() {
                return false;
            }
            let dim = &dims[0];
            if !same_dim(Dimension::Fixed(32), a.dimension(dim)) {
                return false;
            }
            (SilBase::Byte, 1)
        }
        Base::Connected(index) => {
            if index >= model.source_count() {
                return false;
            }
            let name = if active_alias(model, index, active) { b"State" } else { model.source_name(index) };
            (SilBase::Custom(name), 0)
        }
    };
    if !same_base(base, actual_base) {
        return false;
    }
    match expected.array {
        None => dims.len() == prefix,
        Some(dim) => dims.len() == prefix + 1 && same_dim(dim, a.dimension(&dims[prefix])),
    }
}
