//! Borrow route metadata from the completed artifact.

use argent_validator::check::routes::{ActorEnum, Family, FieldRole, RouteArtifact, Selector, Table};

use crate::artifact::{ArgentArtifact, EntryArtifact, RouteTemplateTableEntryArtifact, RuntimeFieldRoleArtifact};

pub(super) struct ArtifactRoutes<'a>(pub(super) &'a ArgentArtifact);

impl RouteArtifact for ArtifactRoutes<'_> {
    type Name = String;
    type Entry = EntryArtifact;
    type TableSlot = RouteTemplateTableEntryArtifact;

    fn actor_names(&self) -> impl Iterator<Item = &[u8]> {
        self.0.actors.keys().map(String::as_bytes)
    }

    fn entry(&self, owner: &[u8], name: &[u8]) -> Option<&EntryArtifact> {
        self.0.actors.get(str::from_utf8(owner).ok()?)?.entry(str::from_utf8(name).ok()?)
    }

    fn selectors<'e>(&self, entry: &'e EntryArtifact) -> impl ExactSizeIterator<Item = Selector<'e, String>>
    where
        Self::Name: 'e,
    {
        entry.template_selectors.iter().map(|s| Selector {
            name: s.name.as_bytes(),
            actor_enum: s.actor_enum.as_bytes(),
            state: s.state.as_bytes(),
            variants: &s.variants,
            fixed_actor: s.fixed_actor.as_deref().map(str::as_bytes),
        })
    }

    fn actor_enum(&self, name: &[u8]) -> Option<ActorEnum<'_, String>> {
        let enumeration = self.0.actor_enums.get(str::from_utf8(name).ok()?)?;
        Some(ActorEnum { state: enumeration.state.as_bytes(), variants: &enumeration.variants })
    }

    fn families(&self) -> impl Iterator<Item = Family<'_, String>> {
        self.0.template_plan.route_families.values().map(|f| Family {
            state: f.state.as_bytes(),
            actors: &f.actors,
            table_id: f.table_id.as_bytes(),
        })
    }

    fn table(&self, id: &[u8]) -> Option<Table<'_, Self::TableSlot>> {
        let table = self.0.template_plan.route_tables.get(str::from_utf8(id).ok()?)?;
        Some(Table { field: table.field.as_bytes(), byte_len: table.byte_len, entries: &table.entries })
    }

    fn offset(&self, slot: &Self::TableSlot) -> usize {
        slot.offset
    }

    fn field_roles(&self, owner: &[u8]) -> impl Iterator<Item = FieldRole<'_, String>> {
        str::from_utf8(owner)
            .ok()
            .and_then(|owner| self.0.template_plan.runtime_states.get(owner))
            .into_iter()
            .flat_map(|state| &state.field_roles)
            .map(|field| FieldRole {
                name: field.name.as_bytes(),
                table_contracts: match &field.role {
                    RuntimeFieldRoleArtifact::TemplateTable { contracts } => Some(contracts),
                    _ => None,
                },
            })
    }
}
