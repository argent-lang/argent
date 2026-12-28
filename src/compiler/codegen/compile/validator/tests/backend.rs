use std::collections::BTreeMap;

use crate::artifact::{ActorTypeHandleArtifact, Artifact};
use crate::compiler::codegen::{
    abi::sil_abi_artifact,
    artifact::{TemplatePlanDraft, emit_artifact_compiled},
};

use super::super::backend::check;
use super::{AppCompilationContext, CompiledActors, SourceSet, default_route_planner};

const COUNTER: &str = r#"
    state Count { int count; }
    actor Counter owns Count {
        entry inspect() emits none { require(count > 1); }
    }
    app CounterApp { actor Counter; }
"#;

#[test]
fn backend_rejects_a_consistent_artifact_from_another_build() {
    let wrong = crate::compile_inline("counter.ag", COUNTER.replace("count > 1", "count > 2")).unwrap();
    wrong.check_consistency().unwrap();

    SourceSet::discover_inline("counter.ag".into(), COUNTER.to_owned())
        .unwrap()
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let actors = CompiledActors::from_model(&model)?;
            let (abi, bases) = sil_abi_artifact(&model, &actors)?;
            let draft = TemplatePlanDraft::new(&model, &abi.contracts)?;
            let requests = draft.context_requests(&model)?;
            let contexts = BTreeMap::new();
            assert!(requests.is_empty());
            let valid = emit_artifact_compiled(&program, &model, abi, draft, &requests, &contexts)?;
            check(&model, &bases, &requests, &contexts, &valid)?;

            let error = check(&model, &bases, &requests, &contexts, &wrong).unwrap_err().to_string();
            assert!(error.contains("Counter") && error.contains("base script"), "{error}");

            // State bytes are outside the template hash. A different valid
            // placeholder must still fail the exact base bytecode check.
            let mut wrong_state = valid.clone();
            let compiled = &mut wrong_state.sil_abi.contracts.get_mut("Counter").unwrap().compiled;
            assert_ne!(compiled.state_span.len, 0);
            compiled.bytecode[compiled.state_span.offset + compiled.state_span.len - 1] ^= 1;
            wrong_state.id = wrong_state.computed_id_hex().unwrap();
            wrong_state.check_consistency().unwrap();
            let error = check(&model, &bases, &requests, &contexts, &wrong_state).unwrap_err().to_string();
            assert!(error.contains("base script"), "{error}");

            let rejects = |mutate: fn(&mut Artifact), reason: &str| {
                let mut altered = valid.clone();
                mutate(&mut altered);
                let error = check(&model, &bases, &requests, &contexts, &altered).unwrap_err().to_string();
                assert!(error.contains(reason), "{error}");
            };
            rejects(
                |artifact| artifact.sil_abi.contracts.get_mut("Counter").unwrap().compiled.state_span.offset = usize::MAX,
                "base script",
            );
            rejects(
                |artifact| {
                    let contract = artifact.sil_abi.contracts.remove("Counter").unwrap();
                    artifact.sil_abi.contracts.insert("Other".to_owned(), contract);
                },
                "base script",
            );
            rejects(|artifact| artifact.argent.actors.get_mut("Counter").unwrap().abi.contract = "Other".to_owned(), "actor identity");
            rejects(
                |artifact| artifact.sil_abi.contracts.get_mut("Counter").unwrap().source_path = "sil/Other.sil".to_owned(),
                "actor identity",
            );
            rejects(
                |artifact| {
                    artifact.argent.template_plan.templates.values_mut().next().unwrap().actor_type_handle.template.hash[0] ^= 1
                },
                "context script",
            );
            Ok(())
        })
        .unwrap();
}

const SPAWN: &str = include_str!("../../../../../../tests/fixtures/runtime/context_static_actor_spawn/app.ag");

fn launcher_handle(artifact: &Artifact) -> &ActorTypeHandleArtifact {
    &artifact.argent.template_plan.templates.values().find(|receipt| receipt.actor == "Launcher").unwrap().actor_type_handle
}

#[test]
fn backend_binds_the_exact_concrete_context_projection() {
    let original = SPAWN.replace("entry discard() emits none {}", "entry discard() emits none { require(amount > 1); }");
    let changed = original.replace("amount > 1", "amount > 2");
    let wrong = crate::compile_inline("spawn.ag", &changed).unwrap();
    wrong.check_consistency().unwrap();

    SourceSet::discover_inline("spawn.ag".into(), original)
        .unwrap()
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let actors = CompiledActors::from_model(&model)?;
            let (abi, bases) = sil_abi_artifact(&model, &actors)?;
            let draft = TemplatePlanDraft::new(&model, &abi.contracts)?;
            let requests = draft.context_requests(&model)?;
            let mut contexts = requests
                .iter()
                .map(|(id, request)| Ok((*id, actors.compile_context(*id, &request.args)?)))
                .collect::<crate::error::Result<BTreeMap<_, _>>>()?;
            let valid = emit_artifact_compiled(&program, &model, abi, draft, &requests, &contexts)?;
            check(&model, &bases, &requests, &contexts, &valid)?;

            let launcher = model.types.names["Launcher"];
            assert!(contexts.contains_key(&launcher));
            assert_eq!(valid.sil_abi.contract("Launcher"), wrong.sil_abi.contract("Launcher"));
            assert_ne!(launcher_handle(&valid).template.prefix, launcher_handle(&wrong).template.prefix);
            let error = check(&model, &bases, &requests, &contexts, &wrong).unwrap_err().to_string();
            assert!(error.contains("Launcher") && error.contains("context script"), "{error}");

            let mut altered = valid.clone();
            let receipt = altered.argent.template_plan.templates.values_mut().find(|receipt| receipt.actor == "Launcher").unwrap();
            let template = &mut receipt.actor_type_handle.template;
            template.prefix.pop().unwrap();
            template.hash = silverscript_lang::template::template_hash(&template.prefix, &template.suffix);
            let error = check(&model, &bases, &requests, &contexts, &altered).unwrap_err().to_string();
            assert!(error.contains("context script"), "{error}");

            let mut misplaced = contexts.remove(&launcher).unwrap();
            let error = check(&model, &bases, &requests, &contexts, &valid).unwrap_err().to_string();
            assert!(error.contains("context script"), "{error}");

            misplaced.contract_name = "Child".to_owned();
            contexts.insert(launcher, misplaced);
            let error = check(&model, &bases, &requests, &contexts, &valid).unwrap_err().to_string();
            assert!(error.contains("context script"), "{error}");
            Ok(())
        })
        .unwrap();
}
