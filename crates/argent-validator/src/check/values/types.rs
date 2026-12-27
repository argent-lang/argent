//! Compare the full type payload, including tuple elements and every dimension.
use super::{Names, Site, Terms};

const ACTOR_TYPE: &[u8] = b"actor_type";
const INT: &[u8] = b"int";
const BYTE: &[u8] = b"byte";

pub enum TypeBase<'a> {
    Builtin(&'a [u8]),
    Custom(&'a [u8]),
    Tuple,
    Enum,
    NominalBytes,
}

pub enum Dimension<'a> {
    Dynamic,
    Inferred,
    Fixed(usize),
    Named(&'a [u8]),
}

pub struct DeclaredType<'a> {
    pub base: TypeBase<'a>,
    pub dimension: Option<Dimension<'a>>,
}

fn nominal(name: &[u8]) -> bool {
    super::nominal(name) || name == ACTOR_TYPE
}

fn base_matches(source: TypeBase<'_>, target: TypeBase<'_>) -> bool {
    use TypeBase::*;
    match (source, target) {
        (Builtin(l), Builtin(r)) | (Custom(l), Custom(r)) => l == r,
        (Tuple, Tuple) => true,
        (Enum, Builtin(r)) => r == INT,
        (NominalBytes, Builtin(r)) => r == BYTE,
        _ => false,
    }
}

fn dimension_matches(source: Option<Dimension<'_>>, target: Option<Dimension<'_>>) -> bool {
    use Dimension::*;
    match (source, target) {
        (None, None) | (Some(Dynamic), Some(Dynamic)) | (Some(Inferred), Some(Inferred)) => true,
        (Some(Fixed(l)), Some(Fixed(r))) => l == r,
        (Some(Named(l)), Some(Named(r))) => l == r,
        _ => false,
    }
}

pub(super) fn declared<A: Terms>(a: &A, source: DeclaredType<'_>, target: &A::Type) -> bool {
    let offset = match source.base {
        TypeBase::NominalBytes if dimension_matches(Some(Dimension::Fixed(32)), a.type_dimension(target, 0)) => 1,
        TypeBase::NominalBytes => return false,
        _ => 0,
    };
    let end = if source.dimension.is_some() { offset + 1 } else { offset };
    base_matches(source.base, a.type_base(target))
        && dimension_matches(source.dimension, a.type_dimension(target, offset))
        && a.type_dimension(target, end).is_none()
}

pub(super) fn equivalent<A: Terms, M: Names>(a: &A, model: &M, key: M::Key, source: &A::Type, site: Site, target: &A::Type) -> bool {
    let offset = if nominal_base(a.type_base(source)) { 1 } else { 0 };
    if offset == 1 && !dimension_matches(Some(Dimension::Fixed(32)), a.type_dimension(target, 0)) {
        return false;
    }
    if !equivalent_base(a, model, key, source, site, target) {
        return false;
    }
    dimensions(a, model, key, source, site, target, offset) && tuple(a, model, key, source, site, target)
}

fn nominal_base(base: TypeBase<'_>) -> bool {
    match base {
        TypeBase::Custom(name) => nominal(name),
        _ => false,
    }
}

fn equivalent_base<A: Terms, M: Names>(a: &A, model: &M, key: M::Key, source: &A::Type, site: Site, target: &A::Type) -> bool {
    match a.type_base(source) {
        TypeBase::Custom(name) => custom_base(a, model, key, name, site, target),
        base => base_matches(base, a.type_base(target)),
    }
}

fn custom_base<A: Terms, M: Names>(a: &A, model: &M, key: M::Key, name: &[u8], site: Site, target: &A::Type) -> bool {
    if nominal(name) {
        return base_matches(TypeBase::NominalBytes, a.type_base(target));
    }
    if model.enum_type(key, site) {
        return base_matches(TypeBase::Enum, a.type_base(target));
    }
    if let Some(bound) = model.state_type(key, site) {
        return base_matches(TypeBase::Custom(bound), a.type_base(target));
    }
    base_matches(TypeBase::Custom(name), a.type_base(target))
}

fn dimensions<A: Terms, M: Names>(
    a: &A,
    model: &M,
    key: M::Key,
    source: &A::Type,
    site: Site,
    target: &A::Type,
    offset: usize,
) -> bool {
    let mut i = 0;
    while dimension(a, model, key, source, site, target, (i, i + offset)) {
        i += 1;
    }
    a.type_dimension(source, i).is_none() && a.type_dimension(target, i + offset).is_none()
}

fn dimension<A: Terms, M: Names>(
    a: &A,
    model: &M,
    key: M::Key,
    source: &A::Type,
    site: Site,
    target: &A::Type,
    indices: (usize, usize),
) -> bool {
    let (l, r) = indices;
    let Some(dim) = a.type_dimension(source, l) else { return false };
    match dim {
        Dimension::Named(raw) => {
            if let Some(bound) = model.dimension(key, site, l) {
                return dimension_matches(Some(Dimension::Named(bound)), a.type_dimension(target, r));
            }
            dimension_matches(Some(Dimension::Named(raw)), a.type_dimension(target, r))
        }
        other => dimension_matches(Some(other), a.type_dimension(target, r)),
    }
}

fn tuple<A: Terms, M: Names>(a: &A, model: &M, key: M::Key, source: &A::Type, site: Site, target: &A::Type) -> bool {
    let mut i = 0;
    while member(a, model, key, source, site, target, i) {
        i += 1;
    }
    a.tuple_member(source, i).is_none() && a.tuple_member(target, i).is_none()
}

fn member<A: Terms, M: Names>(a: &A, model: &M, key: M::Key, source: &A::Type, site: Site, target: &A::Type, i: usize) -> bool {
    let Some(l) = a.tuple_member(source, i) else { return false };
    let Some(r) = a.tuple_member(target, i) else { return false };
    equivalent(a, model, key, l, site, r)
}
