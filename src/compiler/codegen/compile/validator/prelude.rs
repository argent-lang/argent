//! Project the retained nodes, resolved source declarations and layout facts
//! used by the prelude validator.

use argent_validator::ast::Ty;
use argent_validator::check::{matching, prelude};
use prelude::{Family, LocalType, Syntax};
use silverscript_lang::ast::{self as sil, ExprKind, Statement, TypeBase};

use super::{CompiledActors, Reader};
use crate::compiler::model::AppCompilationContext;
use crate::compiler::syntax::node::DeclId;
use crate::error::{ArgentError, Result};

mod expansion;
mod templates;

impl Syntax for Reader<'_> {
    fn local_type(&self, stmt: &Self::S) -> LocalType {
        let Statement::VariableDefinition { type_ref, .. } = stmt else { return LocalType::Other };
        match (&type_ref.base, type_ref.array_dims.as_slice()) {
            (TypeBase::Int, []) => LocalType::Int,
            (TypeBase::Temporal, []) => LocalType::Temporal,
            (TypeBase::Bool, []) => LocalType::Boolean,
            (TypeBase::Byte, []) => LocalType::Byte,
            (TypeBase::Pubkey, []) => LocalType::Pubkey,
            (TypeBase::Sig, []) => LocalType::Sig,
            (TypeBase::Datasig, []) => LocalType::Datasig,
            (TypeBase::Byte, [sil::ArrayDim::Fixed(len)]) => LocalType::FixedBytes(*len),
            _ => LocalType::Other,
        }
    }

    fn index<'a>(&self, expr: &'a Self::E) -> Option<(&'a Self::E, &'a Self::E)> {
        let ExprKind::ArrayIndex { source, index } = &expr.kind else { return None };
        Some((source, index))
    }

    fn field_type(&self, contract: &Self::Contract, at: usize) -> Ty {
        contract.fields.get(at).map(|field| byte_type(&field.type_ref)).unwrap_or(Ty::Other)
    }

    fn field_value<'a>(&self, contract: &'a Self::Contract, at: usize) -> Option<&'a Self::E> {
        Some(&contract.fields.get(at)?.expr)
    }

    fn constructor_type(&self, contract: &Self::Contract, at: usize) -> Ty {
        contract.params.get(at).map(|param| byte_type(&param.type_ref)).unwrap_or(Ty::Other)
    }
}

fn byte_type(ty: &sil::TypeRef) -> Ty {
    match (&ty.base, ty.array_dims.as_slice()) {
        (TypeBase::Byte, [sil::ArrayDim::Fixed(width)]) => Ty::FixedBytes(*width),
        _ => Ty::Other,
    }
}

pub(super) fn check(model: &AppCompilationContext<'_>, actors: &CompiledActors<'_>) -> Result<()> {
    let families = templates::families(model)?;
    for (id, name) in model.app_actors.iter_with_ids() {
        actor(model, id, name, actors.contract(id)?, &families)?;
    }
    Ok(())
}

#[cfg(test)]
pub(super) fn check_actor(model: &AppCompilationContext<'_>, id: DeclId, contract: &sil::ContractAst<'_>) -> Result<()> {
    let name = model.app_actors.name(id).ok_or_else(|| ArgentError::new("missing selected actor"))?;
    actor(model, id, name, contract, &templates::families(model)?)
}

fn actor(
    model: &AppCompilationContext<'_>,
    id: DeclId,
    owner: &str,
    contract: &sil::ContractAst<'_>,
    families: &[Family],
) -> Result<()> {
    let reader = Reader::default();
    let actor = model.actor_by_decl(id)?;
    let cut = templates::cut(model, id)?;
    if !prelude::route_prefix(&reader, contract, owner.as_bytes(), &cut, families) {
        return Err(ArgentError::new(format!("translation validation failed for `{}`: route field prefix", actor.name)));
    }
    let expansions = expansion::source(model, id)?;
    for entry in model.actor_models[&id].entries() {
        let name = &entry.source().name;
        let Some(index) = matching::unique(&reader, contract, name.as_bytes()) else {
            return Err(ArgentError::new(format!("translation validation failed for `{}::{name}`: missing unique entry", actor.name)));
        };
        let func = &contract.functions[index];
        let data = templates::read(model, entry.id)?;
        let witnesses = expansion::witnesses(model.witness_plan_by_id(entry.id)?);
        let serves = model.dispatch.serves.contains_key(&entry.id);
        let leader_guard = serves && model.needs_dispatch_leader_guard(entry.id)?;
        let start = prelude::dispatch_end(model.dispatch.has_bus, serves, leader_guard);
        prelude::check(&reader, contract, func, start, families, &data, &expansions, &witnesses).map_err(|issue| {
            let reason = match issue {
                prelude::Error::Templates => "entry template prelude",
                prelude::Error::Expansion => "authenticated state expansion prelude",
            };
            ArgentError::new(format!("translation validation failed for `{}::{name}`: {reason}", actor.name))
        })?;
    }
    Ok(())
}
