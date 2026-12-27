//! Project the retained nodes, resolved source declarations and layout facts
//! used by the prelude validator.

use argent_validator::ast::Ty;
use argent_validator::check::prelude;
use prelude::{Family, LocalType, Syntax};
use silverscript_lang::ast::{self as sil, ExprKind, Statement, TypeBase};

use super::Reader;
use crate::compiler::model::AppCompilationContext;
use crate::compiler::syntax::node::DeclId;
use crate::error::{ArgentError, Result};

pub(super) mod expansion;
pub(super) mod templates;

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

#[cfg(test)]
pub(super) fn check_actor(model: &AppCompilationContext<'_>, id: DeclId, contract: &sil::ContractAst<'_>) -> Result<()> {
    super::prefix::check_actor(model, id, contract, &super::prefix::AppFacts::new(model)?)
}

pub(super) fn check_routes(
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
    Ok(())
}
