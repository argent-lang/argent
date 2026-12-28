//! Bridge from the compiler to the validator. The reader implementations
//! expose the original AST, source bindings and layouts. The validator owns
//! entry matching, obligation selection, and every guard check.

use super::CompiledActors;
use crate::compiler::model::AppCompilationContext;
use crate::compiler::syntax::node::DeclId;
use crate::error::{ArgentError, Result};
use argent_validator::check::{self, Error};
use reader::Reader;
use silverscript_lang::ast::ContractAst;

impl<'i> check::Contracts<ContractAst<'i>, DeclId, ArgentError> for CompiledActors<'i> {
    fn contract(&self, id: DeclId) -> Result<&ContractAst<'i>> {
        self.contract(id)
    }
}

pub(super) fn check(model: &AppCompilationContext<'_>, actors: &CompiledActors<'_>) -> Result<()> {
    check::program(&Reader::default(), model, actors).map_err(|error| diagnostic(model, error))?;
    helpers::check(model, actors)?;
    signature::check(model, actors)?;
    for (id, _) in model.app_actors.iter_with_ids() {
        shell::check(model, id, actors.contract(id)?)?;
        schema::check(model, id, actors.contract(id)?)?;
        inventory::check_actor(model, id, actors.contract(id)?)?;
    }
    check::codec::program(&Reader::default(), model, actors).map_err(|error| diagnostic(model, error))?;
    complete::check(model, actors)?;
    transport::check(model)?;
    check::values::check(&Reader::default(), &Reader::default(), model, actors).map_err(|error| diagnostic(model, error))?;
    check::functions::check(&Reader::default(), model, actors).map_err(|error| diagnostic(model, error))
}

fn diagnostic(model: &AppCompilationContext<'_>, error: Error<DeclId, ArgentError>) -> ArgentError {
    match error {
        Error::Lookup(error) => error,
        Error::App(why) => ArgentError::new(format!("translation validation failed: {why}")),
        Error::Role(issue) => model::diagnostic(model, issue),
        Error::Actor(id, why) => {
            let name = model.app_actors.name(id).unwrap_or("?");
            ArgentError::new(format!("translation validation failed for actor `{name}`: {why}"))
        }
        Error::Entry(id, index, why) => {
            let name = model.app_actors.name(id).unwrap_or("?");
            let entry =
                model.actor_by_decl(id).ok().and_then(|actor| actor.entries.get(index)).map(|e| e.name.as_str()).unwrap_or("?");
            ArgentError::new(format!("translation validation failed for `{name}::{entry}`: {why}"))
        }
    }
}

mod access;
pub(in crate::compiler::codegen) mod backend;
mod bind;
mod body;
mod bus;
mod codec;
mod complete;
mod constants;
mod current;
mod destinations;
mod evidence;
mod functions;
mod helpers;
mod inventory;
mod leader;
mod linked;
mod model;
mod observe;
mod prefix;
mod prelude;
pub(crate) mod reader;
mod schema;
mod shell;
mod signature;
mod spawn;
mod structs;
mod successor;
mod terms;
mod transition;
mod transport;
mod values;
mod witness;

#[cfg(test)]
mod tests;

impl CompiledActors<'_> {
    pub(in crate::compiler::codegen) fn check_artifact_layout(
        model: &AppCompilationContext<'_>,
        artifact: &crate::artifact::Artifact,
    ) -> Result<()> {
        shell::check_artifact(model, artifact)
    }
}

impl CompiledActors<'_> {
    pub(in crate::compiler::codegen) fn check_constants(
        &self,
        model: &AppCompilationContext<'_>,
        artifact: &crate::artifact::Artifact,
    ) -> Result<()> {
        constants::check(model, self, artifact)
    }
}
