use super::{AppCompilationContext, CompiledActors, ContractAst, DeclId, Reader, Result, check, diagnostic};
use crate::compiler::{
    loader::SourceSet,
    model::{EntryModel, default_route_planner},
};
use silverscript_lang::ast::{FunctionAst, parse_contract_ast};
use std::path::PathBuf;

fn check_actor(model: &AppCompilationContext<'_>, id: DeclId, sil: &ContractAst<'_>) -> Result<()> {
    check::actor(&Reader::default(), model, id, sil).map_err(|error| diagnostic(model, error))
}

mod access;
mod backend;
mod bind;
mod body;
mod bus;
mod codec;
mod constants;
mod current;
mod delegate;
mod destinations;
mod expression;
mod functions;
mod groups;
mod helpers;
mod inventory;
mod leader;
mod linked;
mod model;
mod observe;
mod outputs;
mod peers;
mod prefix;
mod prelude;
mod rule5;
mod schema;
mod signature;
mod spawn;
mod successor;
mod transition;
mod transport;
mod values;
mod witness;
