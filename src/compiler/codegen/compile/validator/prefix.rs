//! Project source facts for the mandatory entry prologue.

use argent_validator::check::{complete::Prelude, prelude::Family};
use silverscript_lang::ast::ContractAst;

use crate::compiler::model::{AppCompilationContext, ConstResolver, EntryModel};
use crate::compiler::syntax::node::DeclId;
use crate::error::{ArgentError, Result};

use super::{
    current, observe,
    prelude::{self, expansion, templates},
};

pub(super) struct AppFacts {
    pub(super) families: Vec<Family>,
    consts: ConstResolver,
}

impl AppFacts {
    pub(super) fn new(model: &AppCompilationContext<'_>) -> Result<Self> {
        Ok(Self {
            families: templates::families(model)?,
            consts: ConstResolver::from_resolved(model.resolution, &model.types.display_names),
        })
    }

    pub(super) fn check_routes(&self, model: &AppCompilationContext<'_>, id: DeclId, contract: &ContractAst<'_>) -> Result<()> {
        let name = model.app_actors.name(id).ok_or_else(|| ArgentError::new("missing selected actor"))?;
        prelude::check_routes(model, id, name, contract, &self.families)
    }

    pub(super) fn entry(&self, model: &AppCompilationContext<'_>, entry: &EntryModel<'_>) -> Result<Prelude> {
        Ok(Prelude {
            templates: templates::read(model, entry.id)?,
            current: current::facts(model, entry)?,
            observations: observe::groups(model, entry, &self.consts)?,
            witnesses: expansion::witnesses(model.witness_plan_by_id(entry.id)?),
        })
    }
}

#[cfg(test)]
pub(super) use super::complete::tests::check_actor;
#[cfg(test)]
pub(super) use tests::entry_end;

#[cfg(test)]
mod tests {
    use argent_validator::check::{
        prefix::{self, Plan},
        prelude::Expansion,
    };
    use silverscript_lang::ast::FunctionAst;

    use super::*;
    use crate::compiler::codegen::compile::validator::{Reader, diagnostic};

    impl AppFacts {
        pub(in crate::compiler::codegen::compile::validator) fn actor<'a>(
            &'a self,
            model: &AppCompilationContext<'_>,
            id: DeclId,
            contract: &ContractAst<'_>,
        ) -> Result<ActorFacts<'a>> {
            self.check_routes(model, id, contract)?;
            Ok(ActorFacts { app: self, expansions: expansion::source(model, id)? })
        }
    }

    pub(in crate::compiler::codegen::compile::validator) struct ActorFacts<'a> {
        app: &'a AppFacts,
        expansions: Vec<Expansion>,
    }

    /// Return the first retained statement after the prologue of the matched entry.
    pub(in crate::compiler::codegen::compile::validator) fn entry_end(
        model: &AppCompilationContext<'_>,
        entry: &EntryModel<'_>,
        target: &FunctionAst<'_>,
        contract: &ContractAst<'_>,
        facts: &ActorFacts<'_>,
    ) -> Result<usize> {
        let prelude = facts.app.entry(model, entry)?;
        let plan = Plan {
            families: &facts.app.families,
            templates: &prelude.templates,
            current: &prelude.current,
            observations: &prelude.observations,
            expansions: &facts.expansions,
            witnesses: &prelude.witnesses,
        };
        let reader = Reader::default();
        prefix::check(&reader, &reader, &reader, &reader, model, entry, target, contract, &plan)
            .map_err(|error| diagnostic(model, error))
    }
}
