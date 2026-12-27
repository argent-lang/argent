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

#[cfg(test)]
use super::{CompiledActors, SourceSet, default_route_planner};

#[test]
fn planner_roles_must_match_the_selected_declarations() {
    let source = include_str!("../../../../../tests/fixtures/runtime/context_static_actor_spawn/app.ag");
    let sources = SourceSet::discover_inline("roles.ag".into(), source.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let original = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let compiled = CompiledActors::from_model(&original)?;
            let mut model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            super::check(&model, &compiled)?;

            // The same retained contracts must fail if the planner changed its mind.
            model.dispatch.has_bus = true;
            assert!(super::check(&model, &compiled).unwrap_err().to_string().contains("dispatch bus disagrees"));
            model.dispatch.has_bus = false;
            let leader = model.types.names["Launcher"];
            let refs = model.leader_for.get_mut(&leader).unwrap();
            refs.push(refs[0].clone());
            assert!(super::check(&model, &compiled).unwrap_err().to_string().contains("leader role disagrees"));
            model.leader_for.clear();
            assert!(super::check(&model, &compiled).unwrap_err().to_string().contains("leader role disagrees"));
            Ok(())
        })
        .unwrap();
}

#[test]
fn a_source_entry_must_have_one_matching_entrypoint() {
    let source = include_str!("../../../../../tests/fixtures/runtime/context_static_actor_spawn/app.ag");
    let sources = SourceSet::discover_inline("matching.ag".into(), source.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let mut compiled = CompiledActors::from_model(&model)?;
            let id = model.types.names["Child"];
            let functions = &mut compiled.contracts.get_mut(&id).unwrap().contract.functions;
            let discard = functions.iter().position(|f| f.entrypoint && f.name == "discard").unwrap();
            let other = functions.iter().position(|f| f.entrypoint && f.name == "return_to_launcher").unwrap();
            let mut helper = functions[discard].clone();
            helper.entrypoint = false;
            functions.push(helper);
            super::check(&model, &compiled)?;

            // Same number of entrypoints. The first match alone would be ambiguous.
            let functions = &mut compiled.contracts.get_mut(&id).unwrap().contract.functions;
            functions[other] = functions[discard].clone();
            let failure = super::check(&model, &compiled).unwrap_err().to_string();
            assert!(failure.contains("Child::discard") && failure.contains("exactly one matching"), "{failure}");
            Ok(())
        })
        .unwrap();
}
