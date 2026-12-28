use super::{AppCompilationContext, CompiledActors, SourceSet, default_route_planner};

#[test]
fn planner_roles_must_match_the_selected_declarations() {
    let source = include_str!("../../../../../../tests/fixtures/runtime/context_static_actor_spawn/app.ag");
    let sources = SourceSet::discover_inline("roles.ag".into(), source.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let original = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let compiled = CompiledActors::from_model(&original)?;
            let mut model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            super::check(&model, &compiled)?;

            // The same retained contracts must fail if the planner changed its mind.
            model.dispatch.has_bus = true;
            assert!(super::check(&model, &compiled).unwrap_err().to_string().contains("dispatch bus disagrees"));
            model.dispatch.has_bus = false;
            let leader = model.types.names["Launcher"];
            let refs = model.leader_for.get_mut(&leader).unwrap();
            refs.push(refs[0].clone());
            assert!(super::check(&model, &compiled).unwrap_err().to_string().contains("leader role disagrees"));
            model.leader_for.clear();
            assert!(super::check(&model, &compiled).unwrap_err().to_string().contains("leader role disagrees"));
            Ok(())
        })
        .unwrap();
}

#[test]
fn a_source_entry_must_have_one_matching_entrypoint() {
    let source = include_str!("../../../../../../tests/fixtures/runtime/context_static_actor_spawn/app.ag");
    let sources = SourceSet::discover_inline("matching.ag".into(), source.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let mut compiled = CompiledActors::from_model(&model)?;
            let id = model.types.names["Child"];
            let functions = &mut compiled.contracts.get_mut(&id).unwrap().contract.functions;
            let discard = functions.iter().position(|f| f.entrypoint && f.name == "discard").unwrap();
            let other = functions.iter().position(|f| f.entrypoint && f.name == "return_to_launcher").unwrap();
            let mut helper = functions[discard].clone();
            helper.entrypoint = false;
            functions.push(helper);
            // An ordinary function is invisible to entry matching. The separate
            // function inventory must still reject the unclaimed declaration.
            super::check_actor(&model, id, compiled.contract(id)?)?;
            let failure = super::check(&model, &compiled).unwrap_err().to_string();
            assert!(failure.contains("unexpected or missing Sil function"), "{failure}");

            // Same number of entrypoints. The first match alone would be ambiguous.
            let functions = &mut compiled.contracts.get_mut(&id).unwrap().contract.functions;
            functions.pop();
            functions[other] = functions[discard].clone();
            let failure = super::check(&model, &compiled).unwrap_err().to_string();
            assert!(failure.contains("Child::discard") && failure.contains("exactly one matching"), "{failure}");
            Ok(())
        })
        .unwrap();
}
