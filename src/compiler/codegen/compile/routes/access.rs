//! Borrow route metadata from the completed artifact.

use argent_validator::check::routes::{ActorEnum, Family, FieldRole, RouteArtifact, Selector, Table};

use crate::artifact::{
    ArgentArtifact, EntryArtifact, RouteTemplateFamilyArtifact, RouteTemplateTableEntryArtifact, RuntimeFieldRoleArtifact,
    RuntimeFieldRolePlanArtifact,
};

pub(super) struct ArtifactRoutes<'a> {
    artifact: &'a ArgentArtifact,
    actor_names: Vec<&'a [u8]>,
    families: Vec<&'a RouteTemplateFamilyArtifact>,
}

impl<'a> ArtifactRoutes<'a> {
    pub(super) fn new(artifact: &'a ArgentArtifact) -> Self {
        Self {
            artifact,
            actor_names: artifact.actors.keys().map(|name| name.as_bytes()).collect(),
            families: artifact.template_plan.route_families.values().collect(),
        }
    }
}

impl RouteArtifact for ArtifactRoutes<'_> {
    type Name = String;
    type Entry = EntryArtifact;
    type TableSlot = RouteTemplateTableEntryArtifact;
    type Role = RuntimeFieldRolePlanArtifact;

    fn actor_candidate(&self, name: &[u8]) -> usize {
        self.actor_names.binary_search(&name).unwrap_or(self.actor_names.len())
    }

    fn actor_names(&self) -> &[&[u8]] {
        &self.actor_names
    }

    fn entry(&self, owner: &[u8], name: &[u8]) -> Option<&EntryArtifact> {
        self.artifact.actors.get(str::from_utf8(owner).ok()?)?.entry(str::from_utf8(name).ok()?)
    }

    fn selector_count(&self, entry: &EntryArtifact) -> usize {
        entry.template_selectors.len()
    }

    fn selector<'e>(&self, entry: &'e EntryArtifact, i: usize) -> Selector<'e, String> {
        let s = &entry.template_selectors[i];
        Selector {
            name: s.name.as_bytes(),
            actor_enum: s.actor_enum.as_bytes(),
            state: s.state.as_bytes(),
            variants: &s.variants,
            fixed_actor: s.fixed_actor.as_deref().map(str::as_bytes),
        }
    }

    fn actor_enum(&self, name: &[u8]) -> Option<ActorEnum<'_, String>> {
        let enumeration = self.artifact.actor_enums.get(str::from_utf8(name).ok()?)?;
        Some(ActorEnum { state: enumeration.state.as_bytes(), variants: &enumeration.variants })
    }

    fn family_count(&self) -> usize {
        self.families.len()
    }

    fn family(&self, i: usize) -> Family<'_, String> {
        let f = self.families[i];
        Family { state: f.state.as_bytes(), actors: &f.actors, table_id: f.table_id.as_bytes() }
    }

    fn table(&self, id: &[u8]) -> Option<Table<'_, Self::TableSlot>> {
        let table = self.artifact.template_plan.route_tables.get(str::from_utf8(id).ok()?)?;
        Some(Table { field: table.field.as_bytes(), byte_len: table.byte_len, entries: &table.entries })
    }

    fn offset(&self, slot: &Self::TableSlot) -> usize {
        slot.offset
    }

    fn field_roles(&self, owner: &[u8]) -> &[Self::Role] {
        str::from_utf8(owner)
            .ok()
            .and_then(|owner| self.artifact.template_plan.runtime_states.get(owner))
            .map(|state| state.field_roles.as_slice())
            .unwrap_or_default()
    }

    fn field_role<'r>(&self, field: &'r Self::Role) -> FieldRole<'r, String> {
        FieldRole {
            name: field.name.as_bytes(),
            table_contracts: match &field.role {
                RuntimeFieldRoleArtifact::TemplateTable { contracts } => Some(contracts),
                _ => None,
            },
        }
    }
}
