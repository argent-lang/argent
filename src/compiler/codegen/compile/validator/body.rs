//! Read resolved entry syntax and invoke the ordered body validator.

use argent_validator::{
    ast::{Emits, Source as _},
    check::{
        body::{self, Authored, Route, Source},
        codec::Serve,
        complete::Body,
    },
};
use silverscript_lang::ast::{Expr, Statement};

use crate::compiler::{
    model::{AppCompilationContext, CovenantGroupId, EntryModel, InteractionId},
    syntax::{AuthoredEntryRoute, AuthoredEntryStatement, AuthoredSuccessor},
};
use crate::error::Result;

use super::{Reader, bind::BindingReader, codec, transition, values::BodyKey};

pub(super) struct EntrySource<'m, 'i> {
    model: &'m AppCompilationContext<'i>,
    entry: &'m EntryModel<'i>,
}

impl<'i> Source<Statement<'i>, Expr<'i>> for EntrySource<'_, 'i> {
    type Authored = AuthoredEntryStatement<'i>;
    type Route = AuthoredEntryRoute<'i>;

    fn authored<'a>(&self, statement: &'a Self::Authored) -> Authored<'a, Statement<'i>, Expr<'i>, Self::Authored, Self::Route> {
        match statement {
            AuthoredEntryStatement::Sil(stmt) => Authored::Sil(stmt),
            AuthoredEntryStatement::Block { statements, .. } => Authored::Block(statements),
            AuthoredEntryStatement::If { condition, then_branch, else_branch, .. } => {
                Authored::If(condition, then_branch, else_branch.as_deref())
            }
            AuthoredEntryStatement::Become { routes, .. } => Authored::Become(routes),
            AuthoredEntryStatement::ForeignBecome { routes, .. } => Authored::ForeignBecome(routes),
            AuthoredEntryStatement::Serve { prefix, answer, .. } => Authored::Serve(prefix, answer),
            AuthoredEntryStatement::UnsafeBecome { output, .. } => Authored::Unchecked(output.as_bytes()),
        }
    }

    fn route<'a>(&self, route: &'a Self::Route) -> Option<Route<'a, Expr<'i>>> {
        let facts = transition::facts(self.model, self.entry, route)?;
        let state = match &route.successor {
            AuthoredSuccessor::Constructed { state, .. } => state.as_deref(),
            AuthoredSuccessor::SelfRef { .. } => None,
        };
        Some(Route { facts: facts.route, selector: facts.selector.map(|id| id.index), state })
    }

    fn current_output(&self, route: &Self::Route) -> Option<usize> {
        match self.entry.route_output(route.id) {
            Some((CovenantGroupId::Current, InteractionId::CurrentOutput(index))) => Some(index),
            _ => None,
        }
    }

    fn serve(&self, position: usize, statement: &Self::Authored) -> Option<Serve> {
        codec::serve(self.model, self.entry.id, position, statement)
    }

    fn unchecked(&self) -> Option<&[u8]> {
        match Reader::default().emits(self.entry.source()) {
            Emits::Dynamic(handle) => Some(handle),
            _ => None,
        }
    }
}

pub(super) type EntryBody<'m, 'i> =
    Body<Reader<'i>, Reader<'i>, Reader<'i>, BindingReader<'m, 'i>, Reader<'i>, EntrySource<'m, 'i>, BodyKey>;

pub(super) fn facts<'m, 'i>(model: &'m AppCompilationContext<'i>, entry: &'m EntryModel<'i>) -> Result<EntryBody<'m, 'i>> {
    let readers = body::Readers {
        syntax: Reader::default(),
        values: Reader::default(),
        transitions: Reader::default(),
        bindings: BindingReader::new(model, entry.id),
        codec: Reader::default(),
        source: EntrySource { model, entry },
    };
    Ok(Body { readers, key: BodyKey::entry(entry.id), environment: super::access::environment(model, entry.id)? })
}

#[cfg(test)]
pub(super) fn entry_at<'i>(
    model: &AppCompilationContext<'i>,
    entry: &EntryModel<'i>,
    target: &silverscript_lang::ast::FunctionAst<'i>,
    start: usize,
) -> Result<bool> {
    if !super::destinations::entry(model, entry)? {
        return Ok(false);
    }
    let facts = facts(model, entry)?;
    let mut scope = argent_validator::check::values::Scope::entry(facts.environment);
    Ok(body::check(&facts.readers, model, facts.key, &mut scope, model.resolution.entry_body(entry.id)?, target, start))
}
