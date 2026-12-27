//! Read spawn declarations, source bounds and the extra Sil node fields.

use argent_validator::ast::Cardinality;
use argent_validator::check::spawn::{self, Bounds, Extra, Syntax};
use silverscript_lang::ast::{Expr, ExprKind, Statement, UnaryOp};

use super::{AppCompilationContext, CompiledActors, Reader, Result};
use crate::compiler::model::{CovenantGroupId, EntryModel};
use crate::compiler::syntax::{self, EntryDecl, SpawnDecl, SpawnOutputDecl};
use crate::error::ArgentError;

impl<'i> Syntax for Reader<'i> {
    type Spawn = SpawnDecl;
    type SpawnOutput = SpawnOutputDecl;

    fn spawns<'a>(&self, entry: &'a EntryDecl) -> &'a [SpawnDecl] {
        &entry.spawns
    }

    fn spawn<'a>(&self, spawn: &'a SpawnDecl) -> (&'a [u8], &'a [u8], &'a [SpawnOutputDecl]) {
        (spawn.name.as_bytes(), spawn.covenant.as_bytes(), &spawn.outputs)
    }

    fn spawn_output<'a>(&self, output: &'a SpawnOutputDecl) -> (&'a [u8], Cardinality) {
        let cardinality = match output.cardinality {
            syntax::Cardinality::One => Cardinality::One,
            syntax::Cardinality::Range { .. } => Cardinality::Range,
        };
        (output.name.as_bytes(), cardinality)
    }

    fn extra<'a>(&self, expr: &'a Expr<'i>) -> Extra<'a, Expr<'i>> {
        match &expr.kind {
            ExprKind::Unary { op: UnaryOp::Neg, expr } => Extra::Neg(expr),
            ExprKind::ArrayIndex { source, index, .. } => Extra::Index(source, index),
            ExprKind::Ternary { condition, then_expr, else_expr, .. } => Extra::Ternary(condition, then_expr, else_expr),
            ExprKind::String(value) => Extra::String(value.as_bytes()),
            _ => Extra::Other,
        }
    }

    fn assignment<'a>(&self, stmt: &'a Statement<'i>) -> Option<(&'a [u8], &'a Expr<'i>)> {
        match stmt {
            Statement::Assign { name, expr, .. } => Some((name.as_bytes(), expr)),
            _ => None,
        }
    }
}

impl Bounds for EntryModel<'_> {
    fn spawn_bounds(&self, group: usize, output: usize) -> Option<(&[u8], i64, i64)> {
        let output = self.group(CovenantGroupId::Genesis(group))?.outputs().get(output)?;
        let (minimum, maximum) = output.cardinality().range_bounds()?;
        Some((output.handle().as_bytes(), minimum, maximum))
    }
}

pub(super) fn check(model: &AppCompilationContext<'_>, actors: &CompiledActors<'_>) -> Result<()> {
    let reader = Reader::default();
    for (actor, entry) in model.entries_in_app_order() {
        let contract = actors.contract(entry.id.actor)?;
        let name = entry.source().name.as_bytes();
        let Some(position) = argent_validator::check::matching::unique(&reader, contract, name) else {
            return Err(ArgentError::new("translation validation could not locate the spawn entry"));
        };
        if !spawn::check(&reader, entry.source(), entry, &contract.functions[position]) {
            return Err(ArgentError::new(format!(
                "translation validation failed for `{}::{}`: mismatched spawn prelude",
                actor.name,
                entry.source().name
            )));
        }
    }
    Ok(())
}
