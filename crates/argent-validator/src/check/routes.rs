//! Connect each resolved actor selector to its emitted Sil and route table.

use alloc::vec::Vec;

use crate::ast::{Program, Source};
use crate::routes::{Slot, selector_fits};

use super::successor::ResolvedRoutes;

mod access;

pub struct ActorEnum<'a, N> {
    pub state: &'a [u8],
    pub variants: &'a [N],
}

pub struct Selector<'a, N> {
    pub name: &'a [u8],
    pub actor_enum: &'a [u8],
    pub state: &'a [u8],
    pub variants: &'a [N],
    pub fixed_actor: Option<&'a [u8]>,
}

pub struct SourceSelector<'a, N, B> {
    pub selector: Selector<'a, N>,
    pub binding: Option<B>,
}

/// Borrowed declarations and resolver facts for the selected app.
pub trait RouteModel<R> {
    type Entry: ResolvedRoutes<R>;
    type Declaration;
    type Contract;
    type Auth;
    type Name: AsRef<[u8]>;
    type ReadError;

    fn entry_count(&self) -> usize;
    fn entry_at(&self, i: usize) -> (&[u8], &Self::Entry);
    fn declaration<'e>(&self, entry: &'e Self::Entry) -> &'e Self::Declaration;
    fn selector_count(&self, entry: usize) -> usize;
    fn selector(&self, entry: usize, i: usize) -> SourceSelector<'_, Self::Name, <Self::Entry as ResolvedRoutes<R>>::Binding>;
    fn actor_enum(&self, name: &[u8]) -> Option<ActorEnum<'_, Self::Name>>;
    fn contract(&self, entry: &Self::Entry) -> Result<&Self::Contract, Self::ReadError>;
    fn authored_body(&self, entry: &Self::Entry) -> Result<&[Self::Auth], Self::ReadError>;
}

pub struct Family<'a, N> {
    pub state: &'a [u8],
    pub actors: &'a [N],
    pub table_id: &'a [u8],
}

pub struct Table<'a, Slot> {
    pub field: &'a [u8],
    pub byte_len: usize,
    pub entries: &'a [Slot],
}

pub struct FieldRole<'a, N> {
    pub name: &'a [u8],
    /// Ordered contracts for a template table. Other field roles have no list.
    pub table_contracts: Option<&'a [N]>,
}

/// Raw artifact data. Collection order comes from the artifact itself.
pub trait RouteArtifact {
    type Name: AsRef<[u8]>;
    type Entry;
    type TableSlot;
    type Role;

    /// Candidate ordinal for a name in the artifact's actor collection.
    fn actor_candidate(&self, name: &[u8]) -> usize;
    fn actor_names(&self) -> &[&[u8]];
    fn entry(&self, owner: &[u8], name: &[u8]) -> Option<&Self::Entry>;
    fn selector_count(&self, entry: &Self::Entry) -> usize;
    fn selector<'e>(&self, entry: &'e Self::Entry, i: usize) -> Selector<'e, Self::Name>;
    fn actor_enum(&self, name: &[u8]) -> Option<ActorEnum<'_, Self::Name>>;
    fn family_count(&self) -> usize;
    fn family(&self, i: usize) -> Family<'_, Self::Name>;
    fn table(&self, id: &[u8]) -> Option<Table<'_, Self::TableSlot>>;
    fn offset(&self, slot: &Self::TableSlot) -> usize;
    fn field_roles(&self, owner: &[u8]) -> &[Self::Role];
    fn field_role<'r>(&self, role: &'r Self::Role) -> FieldRole<'r, Self::Name>;
}

pub enum Error<'a, E> {
    Read(E),
    Invalid { owner: &'a [u8], entry: &'a [u8], reason: &'static str },
}

fn same_variants(source: &[impl AsRef<[u8]>], emitted: &[impl AsRef<[u8]>]) -> bool {
    if source.len() != emitted.len() {
        return false;
    }
    let mut i = 0;
    while i < source.len() {
        if source[i].as_ref() != emitted[i].as_ref() {
            return false;
        }
        i += 1;
    }
    true
}

fn same_fixed_actor(source: Option<&[u8]>, receipt: Option<&[u8]>) -> bool {
    match (source, receipt) {
        (None, None) => true,
        (Some(source), Some(receipt)) => source == receipt,
        _ => false,
    }
}

fn contains_actor(actors: &[impl AsRef<[u8]>], owner: &[u8]) -> bool {
    let mut i = 0;
    while i < actors.len() {
        if actors[i].as_ref() == owner {
            return true;
        }
        i += 1;
    }
    false
}

fn owner_family<T: RouteArtifact>(artifact: &T, owner: &[u8]) -> Option<usize> {
    let mut found = None;
    let mut i = 0;
    while i < artifact.family_count() {
        let family = artifact.family(i);
        if contains_actor(family.actors, owner) {
            if found.is_some() {
                return None;
            }
            found = Some(i);
        }
        i += 1;
    }
    found
}

fn table_contracts<'a, T: RouteArtifact>(artifact: &T, roles: &'a [T::Role], field: &[u8]) -> Option<&'a [T::Name]> {
    let mut i = 0;
    while i < roles.len() {
        let role = artifact.field_role(&roles[i]);
        if role.name == field {
            return role.table_contracts;
        }
        i += 1;
    }
    None
}

fn sil_entry<'a, A: Program>(a: &A, funcs: &'a [A::Func], name: &[u8]) -> Option<&'a A::Func> {
    let mut i = 0;
    while i < funcs.len() {
        let func = &funcs[i];
        if a.entrypoint(func) && a.func_name(func) == name {
            return Some(func);
        }
        i += 1;
    }
    None
}

fn receipt<'e, T: RouteArtifact>(artifact: &T, entry: &'e T::Entry, name: &[u8]) -> Option<Selector<'e, T::Name>> {
    let mut i = 0;
    while i < artifact.selector_count(entry) {
        let selector = artifact.selector(entry, i);
        if selector.name == name {
            return Some(selector);
        }
        i += 1;
    }
    None
}

enum EntryError<E> {
    Read(E),
    Invalid(Reason),
}

enum Reason {
    MissingSilEntry,
    MissingEntry,
    SelectorCount,
    OwnerFamily,
    MissingFamilyTable,
    MissingTableRole,
    UnknownActor,
    MissingSourceEnum,
    MissingArtifactEnum,
    MissingSelector,
    SelectorMetadata,
    SelectorAccess,
    TableOrder,
}

impl Reason {
    fn message(self) -> &'static str {
        match self {
            Self::MissingSilEntry => "missing Sil entry",
            Self::MissingEntry => "missing entry",
            Self::SelectorCount => "selector count differs from source",
            Self::OwnerFamily => "selector owner must belong to one route family",
            Self::MissingFamilyTable => "missing family table",
            Self::MissingTableRole => "selector owner does not carry the family table",
            Self::UnknownActor => "unknown actor",
            Self::MissingSourceEnum => "missing source enum",
            Self::MissingArtifactEnum => "missing artifact enum",
            Self::MissingSelector => "missing selector",
            Self::SelectorMetadata => "selector metadata differs from the source declaration",
            Self::SelectorAccess => "invalid Sil selector bounds, table slice or output binding",
            Self::TableOrder => "route table must start with the actor enum variants in declaration order",
        }
    }
}

#[derive(Clone, Copy)]
struct SelectorTable<'state, 'field, 'slots> {
    state: &'state [u8],
    field: &'field [u8],
    byte_len: usize,
    slots: &'slots [Slot],
}

fn check_entry<
    A: Source,
    P: Program<S = A::S>,
    M: RouteModel<A::Route, Declaration = A::Entry, Contract = P::Contract, Auth = A::Auth>,
    T: RouteArtifact,
>(
    a: &A,
    program: &P,
    model: &M,
    artifact: &T,
    owner: &[u8],
    entry: &M::Entry,
    entry_index: usize,
) -> Result<(), EntryError<M::ReadError>> {
    use EntryError::{Invalid, Read};

    let selector_count = model.selector_count(entry_index);
    if selector_count == 0 {
        return Ok(());
    }
    let name = a.entry_name(model.declaration(entry));
    let contract = match model.contract(entry) {
        Ok(contract) => contract,
        Err(error) => return Err(Read(error)),
    };
    let Some(sil) = sil_entry(program, program.funcs(contract), name) else { return Err(Invalid(Reason::MissingSilEntry)) };
    let Some(emitted) = artifact.entry(owner, name) else { return Err(Invalid(Reason::MissingEntry)) };
    if artifact.selector_count(emitted) != selector_count {
        return Err(Invalid(Reason::SelectorCount));
    }

    let Some(family) = owner_family(artifact, owner) else { return Err(Invalid(Reason::OwnerFamily)) };
    let family = artifact.family(family);
    let Some(table) = artifact.table(family.table_id) else { return Err(Invalid(Reason::MissingFamilyTable)) };
    let Some(contracts) = table_contracts(artifact, artifact.field_roles(owner), table.field) else {
        return Err(Invalid(Reason::MissingTableRole));
    };

    // Artifact consistency has already matched the role to its receipt.
    // Read the ordered actor names from the role and offsets from the receipt.
    let Some(slots) = table_slots(artifact, contracts, table.entries) else { return Err(Invalid(Reason::UnknownActor)) };
    let body = program.body(sil);

    let table = SelectorTable { state: family.state, field: table.field, byte_len: table.byte_len, slots: &slots };
    check_selectors(a, model, artifact, entry, entry_index, selector_count, emitted, table, body)
}

// Keep independently borrowed reader data as separate arguments across the loop.
#[allow(clippy::too_many_arguments)]
fn check_selectors<A: Source, M: RouteModel<A::Route, Auth = A::Auth>, T: RouteArtifact>(
    a: &A,
    model: &M,
    artifact: &T,
    entry: &M::Entry,
    entry_index: usize,
    selector_count: usize,
    emitted: &T::Entry,
    table: SelectorTable<'_, '_, '_>,
    body: &[A::S],
) -> Result<(), EntryError<M::ReadError>> {
    let mut i = 0;
    while i < selector_count {
        if let Err(error) = check_selector(a, model, artifact, entry, entry_index, i, emitted, table, body) {
            return Err(error);
        }
        i += 1;
    }
    Ok(())
}

fn table_slots<T: RouteArtifact>(artifact: &T, contracts: &[T::Name], entries: &[T::TableSlot]) -> Option<Vec<Slot>> {
    let mut slots = Vec::new();
    let mut i = 0;
    while i < contracts.len() && i < entries.len() {
        let Some(actor) = checked_actor_id(artifact, contracts[i].as_ref()) else { return None };
        slots.push(Slot { actor, offset: artifact.offset(&entries[i]) });
        i += 1;
    }
    Some(slots)
}

// Keep independently borrowed reader data as separate arguments across the loop.
#[allow(clippy::too_many_arguments)]
fn check_selector<A: Source, M: RouteModel<A::Route, Auth = A::Auth>, T: RouteArtifact>(
    a: &A,
    model: &M,
    artifact: &T,
    entry: &M::Entry,
    entry_index: usize,
    selector_index: usize,
    emitted: &T::Entry,
    table: SelectorTable<'_, '_, '_>,
    body: &[A::S],
) -> Result<(), EntryError<M::ReadError>> {
    use EntryError::{Invalid, Read};

    let SourceSelector { selector, binding } = model.selector(entry_index, selector_index);
    let Some(source) = model.actor_enum(selector.actor_enum) else { return Err(Invalid(Reason::MissingSourceEnum)) };
    let Some(declaration) = artifact.actor_enum(selector.actor_enum) else { return Err(Invalid(Reason::MissingArtifactEnum)) };
    let Some(receipt) = receipt(artifact, emitted, selector.name) else { return Err(Invalid(Reason::MissingSelector)) };
    if source.state != table.state
        || source.state != declaration.state
        || source.state != receipt.state
        || !same_variants(source.variants, selector.variants)
        || !same_variants(source.variants, declaration.variants)
        || !same_variants(source.variants, receipt.variants)
        || selector.actor_enum != receipt.actor_enum
        || !same_fixed_actor(selector.fixed_actor, receipt.fixed_actor)
    {
        return Err(Invalid(Reason::SelectorMetadata));
    }
    let authored = match model.authored_body(entry) {
        Ok(body) => body,
        Err(error) => return Err(Read(error)),
    };
    if !access::check(a, entry, selector, binding, table.field, authored, body) {
        return Err(Invalid(Reason::SelectorAccess));
    }
    let Some(variants) = actor_ordinals(artifact, source.variants) else { return Err(Invalid(Reason::UnknownActor)) };
    if !selector_fits(&variants, table.slots, table.byte_len) {
        return Err(Invalid(Reason::TableOrder));
    }
    Ok(())
}

fn actor_ordinals<T: RouteArtifact>(artifact: &T, variants: &[impl AsRef<[u8]>]) -> Option<Vec<usize>> {
    let mut ordinals = Vec::new();
    let mut i = 0;
    while i < variants.len() {
        let Some(actor) = checked_actor_id(artifact, variants[i].as_ref()) else { return None };
        ordinals.push(actor);
        i += 1;
    }
    Some(ordinals)
}

fn checked_actor_id<T: RouteArtifact>(artifact: &T, name: &[u8]) -> Option<usize> {
    let index = artifact.actor_candidate(name);
    let names = artifact.actor_names();
    if index < names.len() && names[index] == name { Some(index) } else { None }
}

fn check_entries<
    A: Source,
    P: Program<S = A::S>,
    M: RouteModel<A::Route, Declaration = A::Entry, Contract = P::Contract, Auth = A::Auth>,
    T: RouteArtifact,
>(
    a: &A,
    program: &P,
    model: &M,
    artifact: &T,
) -> Result<(), (usize, EntryError<M::ReadError>)> {
    let mut i = 0;
    while i < model.entry_count() {
        let (owner, entry) = model.entry_at(i);
        if let Err(error) = check_entry(a, program, model, artifact, owner, entry, i) {
            return Err((i, error));
        }
        i += 1;
    }
    Ok(())
}

/// Family membership is a set. Every selector, including a fixed choice,
/// requires the table to start with the enum variants in declaration order.
pub fn check<
    'a,
    A: Source,
    P: Program<S = A::S>,
    M: RouteModel<A::Route, Declaration = A::Entry, Contract = P::Contract, Auth = A::Auth>,
    T: RouteArtifact,
>(
    a: &A,
    program: &P,
    model: &'a M,
    artifact: &T,
) -> Result<(), Error<'a, M::ReadError>>
where
    A::Entry: 'a,
    M::Entry: 'a,
{
    match check_entries(a, program, model, artifact) {
        Ok(()) => Ok(()),
        Err((_, EntryError::Read(error))) => Err(Error::Read(error)),
        Err((i, EntryError::Invalid(reason))) => {
            let (owner, entry) = model.entry_at(i);
            Err(Error::Invalid { owner, entry: a.entry_name(model.declaration(entry)), reason: reason.message() })
        }
    }
}
