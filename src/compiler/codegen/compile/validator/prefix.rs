//! Project source facts for the mandatory entry prologue.

use argent_validator::check::{
    Error, matching,
    prefix::{self, Plan},
    prelude::{Expansion, Family},
};
use silverscript_lang::ast::{ContractAst, FunctionAst};

use crate::compiler::model::{AppCompilationContext, ConstResolver, EntryModel};
use crate::compiler::syntax::node::DeclId;
use crate::error::{ArgentError, Result};

use super::{
    CompiledActors, Reader, current, diagnostic, observe,
    prelude::{self, expansion, templates},
};

pub(super) struct AppFacts {
    families: Vec<Family>,
    consts: ConstResolver,
}

impl AppFacts {
    pub(super) fn new(model: &AppCompilationContext<'_>) -> Result<Self> {
        Ok(Self {
            families: templates::families(model)?,
            consts: ConstResolver::from_resolved(model.resolution, &model.types.display_names),
        })
    }

    pub(super) fn actor<'a>(
        &'a self,
        model: &AppCompilationContext<'_>,
        id: DeclId,
        contract: &ContractAst<'_>,
    ) -> Result<ActorFacts<'a>> {
        let name = model.app_actors.name(id).ok_or_else(|| ArgentError::new("missing selected actor"))?;
        prelude::check_routes(model, id, name, contract, &self.families)?;
        Ok(ActorFacts { app: self, expansions: expansion::source(model, id)? })
    }
}

pub(super) struct ActorFacts<'a> {
    app: &'a AppFacts,
    expansions: Vec<Expansion>,
}

/// Return the first retained statement after the prologue of the matched entry.
pub(super) fn entry_end(
    model: &AppCompilationContext<'_>,
    entry: &EntryModel<'_>,
    target: &FunctionAst<'_>,
    contract: &ContractAst<'_>,
    facts: &ActorFacts<'_>,
) -> Result<usize> {
    let plan = Plan {
        families: &facts.app.families,
        templates: &templates::read(model, entry.id)?,
        current: &current::facts(model, entry)?,
        observations: &observe::groups(model, entry, &facts.app.consts)?,
        expansions: &facts.expansions,
        witnesses: &expansion::witnesses(model.witness_plan_by_id(entry.id)?),
    };
    let reader = Reader::default();
    prefix::check(&reader, &reader, &reader, &reader, model, entry, target, contract, &plan).map_err(|error| diagnostic(model, error))
}

pub(super) fn check(model: &AppCompilationContext<'_>, actors: &CompiledActors<'_>) -> Result<()> {
    let facts = AppFacts::new(model)?;
    for (id, _) in model.app_actors.iter_with_ids() {
        check_actor(model, id, actors.contract(id)?, &facts)?;
    }
    Ok(())
}

pub(super) fn check_actor(model: &AppCompilationContext<'_>, id: DeclId, contract: &ContractAst<'_>, facts: &AppFacts) -> Result<()> {
    let facts = facts.actor(model, id, contract)?;
    let reader = Reader::default();
    for entry in model.actor_models[&id].entries() {
        let index = matching::unique(&reader, contract, entry.source().name.as_bytes())
            .ok_or_else(|| diagnostic(model, Error::Entry(id, entry.id.index, "expected exactly one matching Sil entry")))?;
        let target = &contract.functions[index];
        let start = entry_end(model, entry, target, contract, &facts)?;
        if !super::body::entry_at(model, entry, target, start)? {
            return Err(diagnostic(model, Error::Entry(id, entry.id.index, "authored entry body differs from retained Sil")));
        }
    }
    Ok(())
}
