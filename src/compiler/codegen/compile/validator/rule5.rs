#[test]
fn rule_5_translation() {
    use super::{AppCompilationContext, CompiledActors, PathBuf, SourceSet, check_actor, default_route_planner, parse_contract_ast};

    let source = include_str!("../../../../../tests/fixtures/emit/single_actor_self_consume/app.ag");
    let sources = SourceSet::discover_inline(PathBuf::from("app.ag"), source.to_string()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let compiled = CompiledActors::from_model(&model)?;
            let id = model.types.names["Counter"];
            // Check the exact AST handed to SilverScript, including the independent hold entry.
            check_actor(&model, id, compiled.contract(id)?)?;
            let original = compiled.format_actor(id)?;
            check_actor(&model, id, &parse_contract_ast(&original).unwrap())?;
            let guard = "require(OpCovOutputCount(gen__cov_id) == OpAuthOutputCount(this.activeInputIndex));";
            for (label, from, to) in [
                ("missing", guard, ""),
                ("reassigned", guard, "if (true) { gen__cov_id = OpInputCovenantId(0); } require(OpCovOutputCount(gen__cov_id) == OpAuthOutputCount(this.activeInputIndex));"),
                ("missing entry", "entry hold", "function hold"),
                ("wrong binding", "OpInputCovenantId(this.activeInputIndex)", "OpInputCovenantId(0)"),
                ("wrong authorizer", guard, "require(OpCovOutputCount(gen__cov_id) == OpAuthOutputCount(0));"),
                (
                    "conditional",
                    guard,
                    "if (false) { require(OpCovOutputCount(gen__cov_id) == OpAuthOutputCount(this.activeInputIndex)); }",
                ),
                ("wrong entry", "entry merge()", "entry renamed()"),
            ] {
                let changed = original.replacen(from, to, 1);
                assert_ne!(original, changed);
                let target = parse_contract_ast(&changed).unwrap();
                assert!(check_actor(&model, id, &target).is_err(), "accepted {label}");
            }
            Ok(())
        })
        .unwrap();
}
