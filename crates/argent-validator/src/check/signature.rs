//! Exact signatures for Argent entrypoints and their portable Sil ABI.

use alloc::vec::Vec;

pub enum Base {
    Int,
    Temporal,
    Bool,
    Text,
    Pubkey,
    Sig,
    Datasig,
    Byte,
    Named(Vec<u8>),
}

#[derive(Clone, Copy)]
pub enum Shape {
    Scalar,
    Dynamic,
    Fixed(usize),
}

pub enum AuthoredBase {
    Scalar(Base),
    ActorEnum,
    ActorHandle,
    CovenantId,
    P2sh,
    State { name: Vec<u8>, owned: bool, storage_identity: bool, physical_identity: bool },
}

pub struct AuthoredParam {
    pub name: Vec<u8>,
    pub base: AuthoredBase,
    pub shape: Shape,
}

pub enum WitnessKind {
    Template { length: bool },
    RouteFamily(usize),
    Selector,
    ObservedInputLength,
    ObservedOutputBytes,
    ObservedTemplateHash,
    SpawnIndex { ranged: bool },
    ActorType { length: bool },
    StateExpansion(usize),
    ObservedOutputField,
}

pub struct Witness {
    pub name: Vec<u8>,
    pub kind: WitnessKind,
}

pub struct Signature {
    pub name: Vec<u8>,
    pub bus: Option<Vec<u8>>,
    pub authored: Vec<AuthoredParam>,
    pub witnesses: Vec<Witness>,
}

pub struct Type {
    pub base: Base,
    /// Dimensions in declaration order, starting at the base.
    pub inner: Shape,
    pub outer: Shape,
}

pub struct Param {
    pub name: Vec<u8>,
    pub ty: Type,
}

pub struct Header<'a> {
    pub name: &'a [u8],
    pub entrypoint: bool,
    pub attributes: usize,
    pub returns: usize,
    pub returns_tuple: bool,
}

pub struct ArtifactHeader<'a> {
    pub contract: &'a [u8],
    pub entry: &'a [u8],
    /// Structural equality of the artifact and resolved dispatch schemas.
    pub dispatch_matches: bool,
}

fn ty(base: Base, inner: Shape) -> Type {
    Type { base, inner, outer: Shape::Scalar }
}

fn same_shape(lhs: Shape, rhs: Shape) -> bool {
    match (lhs, rhs) {
        (Shape::Scalar, Shape::Scalar) | (Shape::Dynamic, Shape::Dynamic) => true,
        (Shape::Fixed(lhs), Shape::Fixed(rhs)) => lhs == rhs,
        _ => false,
    }
}

fn same_name(lhs: &[u8], rhs: &[u8]) -> bool {
    lhs == rhs
}

fn same_base(lhs: &Base, rhs: &Base) -> bool {
    match (lhs, rhs) {
        (Base::Named(lhs), Base::Named(rhs)) => same_name(lhs, rhs),
        (Base::Int, Base::Int)
        | (Base::Temporal, Base::Temporal)
        | (Base::Bool, Base::Bool)
        | (Base::Text, Base::Text)
        | (Base::Pubkey, Base::Pubkey)
        | (Base::Sig, Base::Sig)
        | (Base::Datasig, Base::Datasig)
        | (Base::Byte, Base::Byte) => true,
        _ => false,
    }
}

fn same_type(lhs: &Type, rhs: &Type) -> bool {
    same_base(&lhs.base, &rhs.base) && same_shape(lhs.inner, rhs.inner) && same_shape(lhs.outer, rhs.outer)
}

fn named(base: &Base, name: &[u8]) -> bool {
    match base {
        Base::Named(actual) => same_name(actual, name),
        _ => false,
    }
}

fn check_authored(source: &AuthoredParam, target: &Param) -> bool {
    if !same_name(&source.name, &target.name) {
        return false;
    }
    match &source.base {
        AuthoredBase::Scalar(base) => {
            same_base(&target.ty.base, base) && same_shape(target.ty.inner, source.shape) && matches!(target.ty.outer, Shape::Scalar)
        }
        AuthoredBase::ActorEnum => same_type(&target.ty, &ty(Base::Int, source.shape)),
        AuthoredBase::ActorHandle | AuthoredBase::CovenantId | AuthoredBase::P2sh => {
            same_type(&target.ty, &Type { base: Base::Byte, inner: Shape::Fixed(32), outer: source.shape })
        }
        AuthoredBase::State { name, owned, storage_identity, physical_identity } => {
            if !same_shape(target.ty.inner, source.shape) || !matches!(target.ty.outer, Shape::Scalar) {
                return false;
            }
            if *owned && *storage_identity && *physical_identity {
                named(&target.ty.base, b"State")
            } else {
                named(&target.ty.base, name)
            }
        }
    }
}

fn witness_type(kind: &WitnessKind) -> Type {
    match *kind {
        WitnessKind::Template { length: true } | WitnessKind::ActorType { length: true } | WitnessKind::ObservedInputLength => {
            ty(Base::Int, Shape::Scalar)
        }
        WitnessKind::Template { length: false }
        | WitnessKind::ActorType { length: false }
        | WitnessKind::Selector
        | WitnessKind::ObservedOutputBytes => ty(Base::Byte, Shape::Dynamic),
        WitnessKind::RouteFamily(size) | WitnessKind::StateExpansion(size) => ty(Base::Byte, Shape::Fixed(size)),
        WitnessKind::ObservedTemplateHash | WitnessKind::ObservedOutputField => ty(Base::Byte, Shape::Fixed(32)),
        WitnessKind::SpawnIndex { ranged: false } => ty(Base::Int, Shape::Scalar),
        WitnessKind::SpawnIndex { ranged: true } => ty(Base::Int, Shape::Dynamic),
    }
}

fn check_witness(witness: &Witness, target: &Param) -> bool {
    same_name(&witness.name, &target.name) && same_type(&target.ty, &witness_type(&witness.kind))
}

/// Check the complete ordered witness suffix, including the artifact's copy.
fn check_witnesses(witnesses: &[Witness], params: &[Param]) -> bool {
    if witnesses.len() != params.len() {
        return false;
    }
    let mut i = 0;
    while i < witnesses.len() {
        if !check_witness(&witnesses[i], &params[i]) {
            return false;
        }
        i += 1;
    }
    true
}

fn check_authored_params(source: &[AuthoredParam], params: &[Param], offset: usize) -> bool {
    let mut i = 0;
    while i < source.len() {
        if !check_authored(&source[i], &params[offset + i]) {
            return false;
        }
        i += 1;
    }
    true
}

fn unique_names(params: &[Param]) -> bool {
    let mut i = 1;
    let mut unique = true;
    while unique && i < params.len() {
        let mut j = 0;
        while unique && j < i {
            unique = !same_name(&params[i].name, &params[j].name);
            j += 1;
        }
        i += 1;
    }
    unique
}

/// A bus occupies slot zero when present, then authored parameters are
/// followed by exactly one parameter per ordered resolved witness role.
fn check_params(source: &Signature, params: &[Param]) -> bool {
    let mut offset = 0;
    if let Some(bus) = &source.bus {
        if params.is_empty() {
            return false;
        }
        if !same_name(&params[0].name, bus) || !same_type(&params[0].ty, &ty(Base::Byte, Shape::Dynamic)) {
            return false;
        }
        offset = 1;
    }
    if params.len() - offset < source.authored.len() {
        return false;
    }
    check_authored_params(&source.authored, params, offset)
        && check_witnesses(&source.witnesses, &params[offset + source.authored.len()..])
        && unique_names(params)
}

/// Argent entry declarations have no attributes or return types.
pub fn check(source: &Signature, header: Header<'_>, params: &[Param]) -> bool {
    header.entrypoint
        && same_name(header.name, &source.name)
        && header.attributes == 0
        && header.returns == 0
        && !header.returns_tuple
        && check_params(source, params)
}

/// The portable ABI contains the whole signature. Its Argent entry metadata
/// names the same entry and repeats the witness suffix.
pub fn check_artifact(source: &Signature, contract: &[u8], header: ArtifactHeader<'_>, params: &[Param], witnesses: &[Param]) -> bool {
    same_name(header.contract, contract)
        && same_name(header.entry, &source.name)
        && header.dispatch_matches
        && check_params(source, params)
        && check_witnesses(&source.witnesses, witnesses)
}
