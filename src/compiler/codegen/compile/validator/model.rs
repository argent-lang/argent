//! Direct lookups into the selected program and its resolution tables.
use crate::compiler::codegen::sil::hidden_actor_suffix;
use crate::compiler::model::{AppCompilationContext, EntryModel};
use crate::compiler::syntax::{
    EntryDecl,
    node::{DeclId, EntryId},
};
use crate::error::{ArgentError, Result};
use argent_validator::check::{App, Model, roles::Issue};

impl<'i> Model for AppCompilationContext<'i> {
    type Id = DeclId;
    type Error = ArgentError;
    type Entry = EntryDecl;
    type EntryModel = EntryModel<'i>;
    fn app(&self) -> App<'_> {
        App { name: self.app_name.as_bytes(), open_lineage: self.open_lineage, actor_count: self.app_actors.iter().count() }
    }

    fn actor(&self, index: usize) -> Option<(DeclId, &str)> {
        self.app_actors.iter_with_ids().nth(index)
    }

    fn actor_name(&self, id: DeclId) -> Option<&[u8]> {
        self.app_actors.name(id).map(str::as_bytes)
    }

    fn display_name(&self, id: DeclId) -> Option<&[u8]> {
        self.types.display_names.get(&id).map(String::as_bytes)
    }

    fn declaration(&self, id: DeclId) -> Result<(&[u8], usize)> {
        let actor = self.actor_by_decl(id)?;
        Ok((actor.name.as_bytes(), actor.implements.len()))
    }

    fn entries(&self, id: DeclId) -> Result<&[EntryDecl]> {
        Ok(&self.actor_by_decl(id)?.entries)
    }

    fn resolved(&self, actor: DeclId, index: usize) -> Result<&Self::EntryModel> {
        self.entry_model_by_id(EntryId { actor, index })
    }

    fn entry_id(&self, entry: &Self::EntryModel) -> (DeclId, usize) {
        (entry.id.actor, entry.id.index)
    }

    fn consume_target(&self, owner: DeclId, entry: usize, consume: usize) -> Option<DeclId> {
        self.resolution.bindings(owner).entry_consume_targets.get(&(entry, consume)).copied()
    }

    fn physical_fields(&self, id: DeclId) -> Result<usize> {
        Ok(self.state_lowering_by_id(id)?.active().physical().fields().len())
    }

    fn actor_suffix(&self, name: &[u8]) -> Vec<u8> {
        hidden_actor_suffix(str::from_utf8(name).expect("actor name from the declaration table")).into_bytes()
    }

    fn has_bus(&self) -> bool {
        self.dispatch.has_bus
    }

    fn delegate(&self, id: DeclId, index: usize) -> Option<(&[u8], &[u8])> {
        let entry = self.leader_for(id).get(index)?;
        Some((entry.actor.as_bytes(), entry.entry.as_bytes()))
    }
}
pub(super) fn diagnostic(model: &AppCompilationContext<'_>, issue: Issue<ArgentError>) -> ArgentError {
    match issue {
        Issue::Lookup(error) => error,
        Issue::MissingActor => ArgentError::new("translation validation failed: missing selected actor"),
        Issue::Outside => ArgentError::new("translation validation failed: delegate leader outside selected app"),
        Issue::Bus => ArgentError::new("translation validation failed: dispatch bus disagrees with implements clauses"),
        Issue::References(i) => {
            let name = model.app_actors.iter().nth(i).map(String::as_str).unwrap_or("?");
            ArgentError::new(format!("translation validation failed for actor `{name}`: leader role disagrees with delegate bindings"))
        }
        Issue::Leader(i, index) => {
            let Some((id, name)) = model.app_actors.iter_with_ids().nth(i) else {
                return ArgentError::new("missing selected actor");
            };
            let entry =
                model.actor_by_decl(id).ok().and_then(|actor| actor.entries.get(index)).map(|e| e.name.as_str()).unwrap_or("?");
            ArgentError::new(format!("translation validation failed for `{name}::{entry}`: expected one bound leader"))
        }
    }
}
