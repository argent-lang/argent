//! Read source binding, layout and Sil syntax for the direct successor check.

use argent_validator::check::successor::{ResolvedRoute, ResolvedRoutes, Successor, Syntax, Target};
use silverscript_lang::ast::{ContractAst, Statement};

use super::reader::Reader;

use crate::compiler::model::{BoundRouteActor, EntryModel, ResolvedSuccessor};
use crate::compiler::resolve::LocalId;
use crate::compiler::syntax::node::DeclId;
use crate::compiler::syntax::{AuthoredEntryRoute, AuthoredSuccessor};

impl ResolvedRoutes<AuthoredEntryRoute<'_>> for EntryModel<'_> {
    type Actor = DeclId;
    type Binding = LocalId;

    fn owner(&self) -> DeclId {
        self.id.actor
    }

    fn resolved(&self, route: &AuthoredEntryRoute<'_>) -> Option<ResolvedRoute<'_, DeclId, LocalId>> {
        let route = self.route(route.id)?;
        let target = match &route.successor {
            ResolvedSuccessor::ExactSelf => None,
            ResolvedSuccessor::Constructed { bound, .. } => bound.as_ref().map(|bound| match bound.actor_target {
                BoundRouteActor::Fixed(id) => Target::Fixed(id),
                BoundRouteActor::Local(id) => Target::Local(id),
                BoundRouteActor::Linked(_) | BoundRouteActor::Selector(_) | BoundRouteActor::Expression(_) => Target::Other,
            }),
        };
        Some(ResolvedRoute { output: route.output.as_bytes(), target })
    }
}

impl Syntax for Reader<'_> {
    type Segment = String;

    fn output_path<'a>(&self, route: &'a AuthoredEntryRoute<'_>) -> &'a [String] {
        &route.output.segments
    }

    fn successor(&self, route: &AuthoredEntryRoute<'_>) -> Successor {
        match &route.successor {
            AuthoredSuccessor::SelfRef { .. } => Successor::SelfRef,
            AuthoredSuccessor::Constructed { many, .. } => Successor::Constructed { many: *many },
        }
    }

    fn constant_type(&self, sil: &ContractAst<'_>, index: usize) -> Option<Vec<u8>> {
        Some(sil.constants.get(index)?.type_ref.type_name().into_bytes())
    }

    fn local_type(&self, stmt: &Statement<'_>) -> Option<Vec<u8>> {
        let Statement::VariableDefinition { type_ref, .. } = stmt else { return None };
        Some(type_ref.type_name().into_bytes())
    }
}
