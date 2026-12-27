//! Read resolved entry syntax and invoke the ordered body validator.

use argent_validator::{
    ast::{Emits, Source as _},
    check::{
        body::{self, Authored, Route, Source},
        codec::Serve,
        values::Scope,
    },
};
use silverscript_lang::ast::{Expr, FunctionAst, Statement};

use crate::compiler::{
    model::{AppCompilationContext, EntryModel},
    syntax::{AuthoredEntryRoute, AuthoredEntryStatement, AuthoredSuccessor},
};
use crate::error::Result;

use super::{Reader, bind::BindingReader, codec, transition, values::BodyKey};

struct EntrySource<'m, 'i> {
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

pub(super) fn entry_at<'i>(
    model: &AppCompilationContext<'i>,
    entry: &EntryModel<'i>,
    target: &FunctionAst<'i>,
    start: usize,
) -> Result<bool> {
    if !super::destinations::entry(model, entry)? {
        return Ok(false);
    }
    let mut scope = Scope::entry(super::access::environment(model, entry.id)?);
    let readers = body::Readers {
        syntax: Reader::default(),
        values: Reader::default(),
        transitions: Reader::default(),
        bindings: BindingReader::new(model, entry.id),
        codec: Reader::default(),
        source: EntrySource { model, entry },
    };
    Ok(body::check(&readers, model, BodyKey::entry(entry.id), &mut scope, model.resolution.entry_body(entry.id)?, target, start))
}
