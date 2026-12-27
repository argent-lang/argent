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

#[test]
fn direct_successor_needs_the_expected_check_on_the_declared_output() {
    use super::{AppCompilationContext, CompiledActors, PathBuf, SourceSet, default_route_planner, parse_contract_ast};
    let verify = |source: &str, actor: &str, edits: &[(&str, &str)]| {
        let sources = SourceSet::discover_inline(PathBuf::from("outputs.ag"), source.to_owned()).unwrap();
        sources
            .with_resolved(|program| {
                let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
                let compiled = CompiledActors::from_model(&model)?;
                let id = model.types.names[actor];
                let original = compiled.format_actor(id)?;
                super::check_actor(&model, id, &parse_contract_ast(&original).unwrap())?;
                for &(from, to) in edits {
                    let changed = original.replacen(from, to, 1);
                    assert_ne!(original, changed, "mutation missed {from}");
                    let error = super::check_actor(&model, id, &parse_contract_ast(&changed).unwrap()).unwrap_err();
                    assert!(error.message.contains("successor"), "{error}");
                }
                Ok(())
            })
            .unwrap();
    };
    let counter = include_str!("../../../../../tests/fixtures/emit/single_actor_self_consume/app.ag");
    let current = "validateOutputState(gen__next_output_idx, next_state);";
    verify(
        counter,
        "Counter",
        &[
            (current, ""),
            (current, "if (false) { validateOutputState(gen__next_output_idx, next_state); }"),
            (current, "validateOutputState(0, next_state);"),
        ],
    );
    let same = "actor Wallet { entry renew() emits next: Wallet { require(next.value == self.value); become next <- self; } } app Test { actor Wallet; }";
    verify(same, "Wallet", &[("tx.inputs[this.activeInputIndex].scriptPubKey", "tx.inputs[0].scriptPubKey")]);
    verify(
        include_str!("../../../../../tests/fixtures/runtime/context_fixed_actor_scripts/app.ag"),
        "Controller",
        &[("byte[](gen__note_fixed_spk)", "byte[](gen__other_fixed_spk)")],
    );
    verify(
        include_str!("../../../../../examples/route_state_bodies.ag"),
        "Archive",
        &[("gen__pawn_template\n", "gen__knight_template\n")],
    );
    verify(
        include_str!("../../../../../tests/fixtures/emit/input_template_route_reuse/app.ag"),
        "Controller",
        &[("validateOutputStateWithInputTemplate(", "wrongProof(")],
    );
}
