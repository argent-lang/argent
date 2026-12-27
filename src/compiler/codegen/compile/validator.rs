//! Bridge from the compiler to the validator. The reader implementations
//! expose the original AST, source bindings and layouts. The validator owns
//! entry matching, obligation selection, and every guard check.

use super::CompiledActors;
use crate::compiler::model::AppCompilationContext;
use crate::error::{ArgentError, Result};
use argent_validator::check::{self, Error};
use reader::Reader;

pub(super) fn check(model: &AppCompilationContext<'_>, actors: &CompiledActors<'_>) -> Result<()> {
    check::program(&Reader::default(), model, |id| actors.contract(id)).map_err(|error| diagnostic(model, error))
}

fn diagnostic(model: &AppCompilationContext<'_>, error: Error<'_, ArgentError>) -> ArgentError {
    match error {
        Error::Lookup(error) => error,
        Error::App(why) => ArgentError::new(format!("translation validation failed: {why}")),
        Error::Role(issue) => model::diagnostic(model, issue),
        Error::Actor(actor, why) => {
            ArgentError::new(format!("translation validation failed for actor `{}`: {why}", String::from_utf8_lossy(actor)))
        }
        Error::Entry(actor, entry, why) => ArgentError::new(format!(
            "translation validation failed for `{}::{}`: {why}",
            String::from_utf8_lossy(actor),
            String::from_utf8_lossy(entry)
        )),
    }
}

#[cfg(test)]
fn check_actor(model: &AppCompilationContext<'_>, id: DeclId, sil: &ContractAst<'_>) -> Result<()> {
    check::actor(&Reader::default(), model, id, sil).map_err(|error| diagnostic(model, error))
}

#[cfg(test)]
use {
    crate::compiler::{loader::SourceSet, model::default_route_planner, syntax::node::DeclId},
    silverscript_lang::ast::{ContractAst, parse_contract_ast},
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
