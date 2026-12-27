//! Connect each resolved actor selector to its emitted Sil and route table.

use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use crate::ast::{Program, Source};
use crate::check::successor::ResolvedRoutes;
use crate::routes::{Slot, selector_fits};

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
pub trait RouteModel<'a, A: Source + Program> {
    type Entry: ResolvedRoutes<A::Route> + 'a;
    type Name: AsRef<[u8]>;
    type ReadError;

    fn entries(&'a self) -> impl Iterator<Item = (&'a [u8], &'a Self::Entry)>;
    fn declaration<'e>(&self, entry: &'e Self::Entry) -> &'e A::Entry;
    fn selectors<'e>(
        &self,
        entry: &'e Self::Entry,
    ) -> impl ExactSizeIterator<Item = SourceSelector<'e, Self::Name, <Self::Entry as ResolvedRoutes<A::Route>>::Binding>>
    where
        Self::Name: 'e;
    fn actor_enum(&self, name: &[u8]) -> Option<ActorEnum<'_, Self::Name>>;
    fn contract(&'a self, entry: &Self::Entry) -> Result<&'a A::Contract, Self::ReadError>;
    fn authored_body(&'a self, entry: &Self::Entry) -> Result<&'a [A::Auth], Self::ReadError>;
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

    fn actor_names(&self) -> impl Iterator<Item = &[u8]>;
    fn entry(&self, owner: &[u8], name: &[u8]) -> Option<&Self::Entry>;
    fn selectors<'e>(&self, entry: &'e Self::Entry) -> impl ExactSizeIterator<Item = Selector<'e, Self::Name>>
    where
        Self::Name: 'e;
    fn actor_enum(&self, name: &[u8]) -> Option<ActorEnum<'_, Self::Name>>;
    fn families(&self) -> impl Iterator<Item = Family<'_, Self::Name>>;
    fn table(&self, id: &[u8]) -> Option<Table<'_, Self::TableSlot>>;
    fn offset(&self, slot: &Self::TableSlot) -> usize;
    fn field_roles(&self, owner: &[u8]) -> impl Iterator<Item = FieldRole<'_, Self::Name>>;
}

pub enum Error<'a, E> {
    Read(E),
    Invalid { owner: &'a [u8], entry: &'a [u8], reason: &'static str },
}

fn same_variants(source: &[impl AsRef<[u8]>], emitted: &[impl AsRef<[u8]>]) -> bool {
    source.iter().map(AsRef::as_ref).eq(emitted.iter().map(AsRef::as_ref))
}

/// Family membership is a set. Every selector, including a fixed choice,
/// requires the table to start with the enum variants in declaration order.
pub fn check<'a, A, M, T>(a: &A, model: &'a M, artifact: &T) -> Result<(), Error<'a, M::ReadError>>
where
    A: Source<Entry: 'a, Auth: 'a> + Program<Contract: 'a>,
    M: RouteModel<'a, A>,
    T: RouteArtifact,
{
    let ids = artifact.actor_names().enumerate().map(|(i, name)| (name, i)).collect::<BTreeMap<_, _>>();
    for (owner, entry) in model.entries() {
        let selectors = model.selectors(entry);
        if selectors.len() == 0 {
            continue;
        }
        let name = a.entry_name(model.declaration(entry));
        let error = |reason| Error::Invalid { owner, entry: name, reason };
        let contract = model.contract(entry).map_err(Error::Read)?;
        let sil =
            a.funcs(contract).iter().find(|f| a.entrypoint(f) && a.func_name(f) == name).ok_or_else(|| error("missing Sil entry"))?;
        let emitted = artifact.entry(owner, name).ok_or_else(|| error("missing entry"))?;
        if artifact.selectors(emitted).len() != selectors.len() {
            return Err(error("selector count differs from source"));
        }

        let mut families = artifact.families().filter(|family| family.actors.iter().any(|name| name.as_ref() == owner));
        let (Some(family), None) = (families.next(), families.next()) else {
            return Err(error("selector owner must belong to one route family"));
        };
        let table = artifact.table(family.table_id).ok_or_else(|| error("missing family table"))?;
        let contracts = artifact
            .field_roles(owner)
            .find(|role| role.name == table.field)
            .and_then(|role| role.table_contracts)
            .ok_or_else(|| error("selector owner does not carry the family table"))?;

        // Artifact consistency has already matched the role to its receipt.
        // Read the ordered actor names from the role and offsets from the receipt.
        let id = |actor: &[u8]| ids.get(actor).copied().ok_or_else(|| error("unknown actor"));
        let slots = contracts
            .iter()
            .zip(table.entries)
            .map(|(name, slot)| Ok(Slot { actor: id(name.as_ref())?, offset: artifact.offset(slot) }))
            .collect::<Result<Vec<_>, _>>()?;

        for SourceSelector { selector, binding } in selectors {
            let source = model.actor_enum(selector.actor_enum).ok_or_else(|| error("missing source enum"))?;
            let declaration = artifact.actor_enum(selector.actor_enum).ok_or_else(|| error("missing artifact enum"))?;
            let receipt = artifact.selectors(emitted).find(|s| s.name == selector.name).ok_or_else(|| error("missing selector"))?;
            if source.state != family.state
                || source.state != declaration.state
                || source.state != receipt.state
                || !same_variants(source.variants, selector.variants)
                || !same_variants(source.variants, declaration.variants)
                || !same_variants(source.variants, receipt.variants)
                || selector.actor_enum != receipt.actor_enum
                || selector.fixed_actor != receipt.fixed_actor
            {
                return Err(error("selector metadata differs from the source declaration"));
            }
            let authored = model.authored_body(entry).map_err(Error::Read)?;
            if !access::check(a, entry, &selector, binding, table.field, authored, a.body(sil)) {
                return Err(error("invalid Sil selector bounds, table slice or output binding"));
            }
            let variants = source.variants.iter().map(|name| id(name.as_ref())).collect::<Result<Vec<_>, _>>()?;
            if !selector_fits(&variants, &slots, table.byte_len) {
                return Err(error("route table must start with the actor enum variants in declaration order"));
            }
        }
    }
    Ok(())
}
