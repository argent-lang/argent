use super::{AppCompilationContext, CompiledActors, PathBuf, SourceSet, check_actor, default_route_planner, parse_contract_ast};

#[test]
fn direct_successor_needs_the_expected_check_on_the_declared_output() {
    let verify = |source: &str, actor: &str, edits: &[(&str, &str)]| {
        let sources = SourceSet::discover_inline(PathBuf::from("outputs.ag"), source.to_owned()).unwrap();
        sources
            .with_resolved(|program| {
                let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
                let compiled = CompiledActors::from_model(&model)?;
                let id = model.types.names[actor];
                let original = compiled.format_actor(id)?;
                check_actor(&model, id, &parse_contract_ast(&original).unwrap())?;
                for &(from, to) in edits {
                    let changed = original.replacen(from, to, 1);
                    assert_ne!(original, changed, "mutation missed {from}");
                    let error = check_actor(&model, id, &parse_contract_ast(&changed).unwrap()).unwrap_err();
                    assert!(error.message.contains("successor"), "{error}");
                }
                Ok(())
            })
            .unwrap();
    };
    let counter = include_str!("../../../../../../tests/fixtures/emit/single_actor_self_consume/app.ag");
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
        include_str!("../../../../../../tests/fixtures/runtime/context_fixed_actor_scripts/app.ag"),
        "Controller",
        &[("byte[](gen__note_fixed_spk)", "byte[](gen__other_fixed_spk)")],
    );
    verify(
        include_str!("../../../../../../examples/route_state_bodies.ag"),
        "Archive",
        &[("gen__pawn_template\n", "gen__knight_template\n")],
    );
    verify(
        include_str!("../../../../../../tests/fixtures/emit/input_template_route_reuse/app.ag"),
        "Controller",
        &[("validateOutputStateWithInputTemplate(", "wrongProof(")],
    );
}
