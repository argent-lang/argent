//! Borrow retained expression roots and read resolved function names.

use argent_validator::check::{Error, Model, functions::Functions, inventory};
use argent_validator::generated_names::DISPATCH_READER_PREFIX;
use silverscript_lang::ast::{ContractAst, Expr, FunctionAst, Statement};

use crate::compiler::{model::AppCompilationContext, model::dispatch::DispatchTarget, syntax::node::DeclId};
use crate::error::Result;

use super::{Reader, diagnostic};

impl<'i> inventory::Syntax for Reader<'i> {
    fn statements<'a>(&self, f: &'a FunctionAst<'i>) -> &'a [Statement<'i>] {
        &f.body
    }

    fn statement_call<'a>(&self, s: &'a Statement<'i>) -> Option<(&'a [u8], usize)> {
        match s {
            Statement::FunctionCall { name, args, .. }
            | Statement::FunctionCallAssign { name, args, .. }
            | Statement::StateFunctionCallAssign { name, args, .. } => Some((name.as_bytes(), args.len())),
            _ => None,
        }
    }

    fn constant_initializer<'a>(&self, c: &'a ContractAst<'i>, i: usize) -> Option<&'a Expr<'i>> {
        Some(&c.constants.get(i)?.expr)
    }

    fn field_initializer<'a>(&self, c: &'a ContractAst<'i>, i: usize) -> Option<&'a Expr<'i>> {
        Some(&c.fields.get(i)?.expr)
    }

    fn attribute_argument<'a>(&self, f: &'a FunctionAst<'i>, attribute: usize, i: usize) -> Option<&'a Expr<'i>> {
        Some(&f.attributes.get(attribute)?.args.get(i)?.expr)
    }
}

pub(super) fn check_actor(model: &AppCompilationContext<'_>, id: DeclId, sil: &ContractAst<'_>) -> Result<()> {
    let entries = model.entries(id)?;
    let authored = (0..model.count(id)?).map(|index| Ok(model.function(id, index)?.name.to_vec())).collect::<Result<Vec<_>>>()?;
    let dispatch = model
        .dispatch
        .called_methods(id)
        .into_iter()
        .map(|(key, target)| {
            let suffix = match target {
                DispatchTarget::CovenantId => "",
                DispatchTarget::P2shInput => "_p2sh",
            };
            format!("{DISPATCH_READER_PREFIX}{}_{}_{}{suffix}", key.0.module.index(), key.0.index, key.1).into_bytes()
        })
        .collect::<Vec<_>>();
    if !inventory::check(&Reader::default(), sil, entries, &authored, &dispatch) {
        return Err(diagnostic(model, Error::Actor(id, "unexpected or missing Sil function or state digest reference")));
    }
    Ok(())
}
