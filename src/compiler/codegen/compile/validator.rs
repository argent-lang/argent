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
    check::program(&Reader::default(), model, actors).map_err(|error| diagnostic(model, error))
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

#[cfg(test)]
fn check_actor(model: &AppCompilationContext<'_>, id: DeclId, sil: &ContractAst<'_>) -> Result<()> {
    check::actor(&Reader::default(), model, id, sil).map_err(|error| diagnostic(model, error))
}

#[cfg(test)]
use {
    crate::compiler::{loader::SourceSet, model::default_route_planner},
    silverscript_lang::ast::parse_contract_ast,
    std::path::PathBuf,
};

mod bus;
#[cfg(test)]
mod delegate;
#[cfg(test)]
mod expression;
#[cfg(test)]
mod groups;
mod model;
#[cfg(test)]
mod outputs;
#[cfg(test)]
mod peers;
pub(crate) mod reader;
#[cfg(test)]
mod rule5;
mod successor;
