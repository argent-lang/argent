use super::{AppCompilationContext, CompiledActors, SourceSet, default_route_planner};
use crate::artifact::{Artifact, HiddenParamPurposeArtifact as Purpose, HiddenParamSubjectArtifact as Subject, HiddenParamUsage};

const OPTIONAL: &str = r#"
    state CounterState { int count; }
    actor Counter owns CounterState {
        entry current(bool finish) emits next: Counter | Finished {
            unrestricted(next.value);
            CounterState updated = { count: count + 1 };
            if (finish) { become next <- Finished(updated); }
            else { become next <- Counter(updated); }
        }
        entry advance(bool finish) consumes { peers: Finished[0..=1], } emits next: Counter | Finished {
            unrestricted(next.value);
            CounterState updated = { count: count + 1 };
            if (finish) { become next <- Finished(updated); }
            else { become next <- Counter(updated); }
        }
    }
    actor Finished owns CounterState { entry close() emits none { require(count > 0); } }
    app Test { actor Counter; actor Finished; }
"#;

fn hidden<'a>(artifact: &'a mut Artifact, entry: &str) -> &'a mut [crate::artifact::HiddenParamArtifact] {
    &mut artifact.argent.actors.get_mut("Counter").unwrap().entries.get_mut(entry).unwrap().hidden_params
}

fn rejects(model: &AppCompilationContext<'_>, mut artifact: Artifact) {
    artifact.id = artifact.computed_id_hex().unwrap();
    artifact.check_consistency().unwrap();
    CompiledActors::check_artifact_signatures(model, &artifact).unwrap();
    let error = CompiledActors::check_artifact_witnesses(model, &artifact).unwrap_err();
    assert!(error.to_string().contains("witness"), "{error}");
}

#[test]
fn witness_usage_follows_optional_inputs_and_current_routes_per_entry() {
    let mut artifact = crate::compile_inline("optional.ag", OPTIONAL).unwrap();
    let sources = SourceSet::discover_inline("optional.ag".into(), OPTIONAL.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            CompiledActors::check_artifact_witnesses(&model, &artifact)?;
            let current = hidden(&mut artifact, "current").to_vec();
            let advance = hidden(&mut artifact, "advance");
            assert_eq!(advance.len(), 2);
            assert_eq!(current.len(), 2);
            for (current, advance) in current.iter().zip(advance) {
                assert_eq!(current.recipe_id, advance.recipe_id);
                assert_eq!(current.usage, HiddenParamUsage::CurrentOutputsOnly);
                assert_eq!(advance.usage, HiddenParamUsage::General);
            }

            let mut changed = artifact.clone();
            for parameter in hidden(&mut changed, "advance") {
                parameter.usage = HiddenParamUsage::CurrentOutputsOnly;
            }
            rejects(&model, changed);

            let mut changed = artifact.clone();
            for parameter in hidden(&mut changed, "current") {
                parameter.usage = HiddenParamUsage::General;
            }
            rejects(&model, changed);

            let mut changed = artifact.clone();
            for entry in ["advance", "current"] {
                for parameter in hidden(&mut changed, entry) {
                    parameter.purpose = match parameter.purpose {
                        Purpose::TemplatePrefixBytes => Purpose::TemplateSuffixBytes,
                        Purpose::TemplateSuffixBytes => Purpose::TemplatePrefixBytes,
                        other => panic!("unexpected purpose {other:?}"),
                    };
                }
            }
            for parameter in hidden(&mut changed, "advance").to_vec() {
                changed.argent.template_plan.witness_recipes.get_mut(&parameter.recipe_id).unwrap().purpose = parameter.purpose;
            }
            rejects(&model, changed);

            let mut changed = artifact.clone();
            let counter_receipt =
                changed.argent.template_plan.templates.iter().find(|(_, receipt)| receipt.actor == "Counter").unwrap().0.clone();
            let wrong_subject = Subject::Actor { actor: "Counter".to_owned() };
            for entry in ["advance", "current"] {
                for parameter in hidden(&mut changed, entry) {
                    parameter.subject = wrong_subject.clone();
                }
            }
            for parameter in hidden(&mut changed, "advance").to_vec() {
                let recipe = changed.argent.template_plan.witness_recipes.get_mut(&parameter.recipe_id).unwrap();
                recipe.subject = wrong_subject.clone();
                recipe.template_id = Some(counter_receipt.clone());
            }
            rejects(&model, changed);

            let mut changed = artifact.clone();
            let (id, recipe) = changed.argent.template_plan.witness_recipes.first_key_value().unwrap();
            changed.argent.template_plan.witness_recipes.insert(format!("{id}/unused"), recipe.clone());
            rejects(&model, changed);
            Ok(())
        })
        .unwrap();
}

#[test]
fn witness_recipes_cannot_add_a_proof_to_a_table_argument() {
    let source = include_str!("../../../../../../examples/route_state_bodies.ag");
    let artifact = crate::compile_inline("families.ag", source).unwrap();
    let sources = SourceSet::discover_inline("families.ag".into(), source.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            CompiledActors::check_artifact_witnesses(&model, &artifact)?;

            let mut changed = artifact.clone();
            let plan = &mut changed.argent.template_plan;
            let proof = plan.route_proofs.keys().next().unwrap().clone();
            let recipe_id =
                plan.witness_recipes.iter().find(|(_, recipe)| recipe.purpose == Purpose::RouteFamilyTable).unwrap().0.clone();
            for actor in changed.argent.actors.values_mut() {
                for entry in actor.entries.values_mut() {
                    for parameter in &mut entry.hidden_params {
                        if parameter.recipe_id == recipe_id {
                            parameter.route_proof_id = Some(proof.clone());
                        }
                    }
                }
            }
            plan.witness_recipes.get_mut(&recipe_id).unwrap().route_proof_id = Some(proof);
            rejects(&model, changed);
            Ok(())
        })
        .unwrap();
}
