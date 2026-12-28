use std::collections::BTreeMap;
use std::path::Path;

use super::{AppCompilationContext, check};
use crate::artifact::{ActorTargetArtifact, Artifact, CardinalityArtifact, CovenantIdSourceArtifact, EmitArtifact, EntryArtifact};
use crate::compiler::loader::{SourceSet, plan_app_graph};
use crate::compiler::model::{default_route_planner, link::LinkedDependency};

fn with_inline(source: &str, test: impl FnOnce(&AppCompilationContext<'_>, &Artifact)) {
    let label = "artifact-interactions.ag";
    let artifact = crate::compile_inline(label, source).expect("source compiles through artifact validation");
    let sources = SourceSet::discover_inline(label.into(), source.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            check(&model, &artifact)?;
            test(&model, &artifact);
            Ok(())
        })
        .unwrap();
}

fn rejects(
    model: &AppCompilationContext<'_>,
    valid: &Artifact,
    actor: &str,
    entry: &str,
    section: &str,
    edit: impl FnOnce(&mut EntryArtifact),
) {
    let mut artifact = valid.clone();
    edit(artifact.argent.actors.get_mut(actor).unwrap().entries.get_mut(entry).unwrap());
    let error = check(model, &artifact).expect_err("modified interaction metadata must be rejected");
    assert!(error.to_string().contains(&format!("`{actor}::{entry}`: artifact {section} differs")), "{error}");
}

#[test]
fn current_covenant_checks_range_bounds_and_actor_names() {
    let source = include_str!("../../../../../tests/fixtures/emit/entry_range_inputs_outputs/app.ag");
    with_inline(source, |model, artifact| {
        let rejects = |section, edit: fn(&mut EntryArtifact)| rejects(model, artifact, "Batch", "rebalance", section, edit);
        rejects("consumes", |entry| {
            entry.consumes[0].cardinality = CardinalityArtifact::Range { minimum: 0, maximum: 3 };
        });
        rejects("consumes", |entry| entry.consumes[0].actor = "Batch".into());
        rejects("consumes", |entry| entry.consumes.clear());
        rejects("emits", |entry| {
            let EmitArtifact::Outputs { outputs } = &mut entry.emits else { panic!("expected outputs") };
            outputs[0].cardinality = CardinalityArtifact::One;
        });
        rejects("emits", |entry| {
            let EmitArtifact::Outputs { outputs } = &mut entry.emits else { panic!("expected outputs") };
            outputs[0].actors.push("Batch".into());
        });
    });
}

#[test]
fn current_covenant_checks_order_and_dynamic_script_identity() {
    let source = include_str!("../../../../../tests/fixtures/emit/entry_range_inputs/app.ag");
    with_inline(source, |model, artifact| {
        rejects(model, artifact, "Batch", "inspect", "consumes", |entry| entry.consumes.swap(0, 2));
    });
    let source = include_str!("../../../../../tests/fixtures/emit/entry_range_outputs/app.ag");
    with_inline(source, |model, artifact| {
        rejects(model, artifact, "Batch", "distribute", "emits", |entry| {
            let EmitArtifact::Outputs { outputs } = &mut entry.emits else { panic!("expected outputs") };
            outputs.swap(0, 2);
        });
    });
    let source = include_str!("../../../../../examples/route_state_body_choice.ag");
    with_inline(source, |model, artifact| {
        for (actor, entry) in [("Lobby", "open_or_watch"), ("Mux", "choose")] {
            rejects(model, artifact, actor, entry, "emits", |entry| {
                let EmitArtifact::Outputs { outputs } = &mut entry.emits else { panic!("expected outputs") };
                outputs[0].actors.swap(0, 1);
            });
        }
    });
    let source = include_str!("../../../../../examples/open_lineage/vault_v1.ag");
    with_inline(source, |model, artifact| {
        rejects(model, artifact, "Vault", "upgrade", "emits", |entry| {
            entry.emits = EmitArtifact::DynamicScript { name: "different".into() };
        });
        rejects(model, artifact, "Vault", "upgrade", "emits", |entry| entry.emits = EmitArtifact::None);
        rejects(model, artifact, "Vault", "rotate", "emits", |entry| {
            entry.emits = EmitArtifact::DynamicScript { name: "next".into() };
        });
    });
}

#[test]
fn foreign_covenants_check_group_membership_order_targets_and_bounds() {
    with_inline(
        r#"
        state ObserverState { int epoch; }
        state SeedState { int amount; }
        actor Observer owns ObserverState {
            entry inspect(cov_id left_id, cov_id right_id)
            observes left by left_id { inputs { seed: Seed } }
            observes right by right_id { inputs { seed: Seed } }
            emits none { require(true); }
        }
        actor Seed owns SeedState { entry hold() emits none { require(amount >= 0); } }
        app Test { actor Observer; actor Seed; }
        "#,
        |model, artifact| {
            rejects(model, artifact, "Observer", "inspect", "observe group 0", |entry| entry.observes.swap(0, 1));
        },
    );
    let source = include_str!("../../../../../tests/fixtures/runtime/context_open_ranges/app.ag");
    with_inline(source, |model, artifact| {
        let rejects = |entry, section, edit: fn(&mut EntryArtifact)| rejects(model, artifact, "Observer", entry, section, edit);
        rejects("inspect", "observe group count", |entry| entry.observes.clear());
        rejects("inspect", "observe group 0", |entry| entry.observes[0].inputs.swap(0, 1));
        rejects("inspect", "observe group 0", |entry| {
            let group = &mut entry.observes[0];
            group.inputs.push(group.outputs.pop().unwrap());
        });
        rejects("inspect", "observe group 0", |entry| {
            entry.observes[0].covenant_id_source = CovenantIdSourceArtifact::StateField { field: "other_id".into() };
        });
        rejects("inspect", "observe group 0", |entry| entry.observes[0].covenant_expr = "self.other_id".into());
        rejects("inspect", "observe group 0", |entry| {
            entry.observes[0].inputs[0].target = ActorTargetArtifact::StaticActor { app: "OtherApp".into(), actor: "Seed".into() };
        });
        rejects("infer", "observe group 0", |entry| {
            entry.observes[0].outputs[0].target = ActorTargetArtifact::DynamicActor { state: "ArchiveState".into() };
        });
        rejects("infer", "observe group 0", |entry| {
            entry.observes[0].inputs[1].cardinality = CardinalityArtifact::Range { minimum: 0, maximum: 2 };
        });
        rejects("launch", "spawn group count", |entry| {
            entry.spawns.pop();
        });
        rejects("launch", "spawn group 0", |entry| entry.spawns.swap(0, 1));
        rejects("launch", "spawn group 0", |entry| entry.spawns[0].outputs.swap(0, 1));
        rejects("launch", "spawn group 0", |entry| {
            let promoted = entry.spawns[1].outputs.pop().unwrap();
            entry.spawns[0].outputs.push(promoted);
        });
        rejects("launch", "spawn group 0", |entry| entry.spawns[0].covenant = "second_id".into());
        rejects("launch", "spawn group 0", |entry| {
            entry.spawns[0].outputs[0].cardinality = CardinalityArtifact::Range { minimum: 0, maximum: 1 };
        });
        rejects("launch", "spawn group 0", |entry| {
            entry.spawns[0].outputs[1].target = Some(ActorTargetArtifact::StaticActor { app: "Test".into(), actor: "Seed".into() });
        });
        rejects("observe_and_launch", "spawn group 0", |entry| entry.spawns[0].outputs[0].actor = "item_type".into());
        rejects("observe_and_launch", "spawn group 0", |entry| entry.spawns[0].outputs[0].state = "ArchiveState".into());
    });
}

#[test]
fn linked_targets_check_both_portable_identity_and_spawn_spelling() {
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/runtime/context_static_linked_spawn/launcher.ag");
    let scratch = tempfile::tempdir().unwrap();
    let valid = crate::build_file_bundle(&source, scratch.path()).expect("linked source compiles through artifact validation");
    SourceSet::discover_file(&source)
        .unwrap()
        .with_resolved(|program| {
            let graph = plan_app_graph(program, "LauncherApp")?;
            let [dependency, primary] = graph.units() else { panic!("expected one linked app") };
            let dependency = graph.program_for(dependency);
            let dependency =
                AppCompilationContext::from_resolved(&dependency, Some("ChildApp"), &Default::default(), &default_route_planner)?;
            let linked = LinkedDependency { artifact: valid.app("ChildApp").unwrap(), origins: &dependency.declaration_origins };
            let program = graph.program_for(primary);
            let model = AppCompilationContext::from_resolved(
                &program,
                Some("LauncherApp"),
                &BTreeMap::from([("ChildApp".into(), linked)]),
                &default_route_planner,
            )?;
            let artifact = valid.primary();
            check(&model, artifact)?;
            let rejects = |section, edit: fn(&mut EntryArtifact)| rejects(&model, artifact, "Launcher", "launch", section, edit);
            rejects("observe group 0", |entry| {
                entry.observes[0].covenant_id_source = CovenantIdSourceArtifact::EntryArgument { index: 1 };
            });
            rejects("observe group 0", |entry| {
                entry.observes[0].inputs[0].target =
                    ActorTargetArtifact::StaticActor { app: "LauncherApp".into(), actor: "Child".into() };
            });
            rejects("spawn group 0", |entry| entry.spawns[0].outputs[0].target = None);
            rejects("spawn group 0", |entry| {
                entry.spawns[0].outputs[0].target =
                    Some(ActorTargetArtifact::StaticActor { app: "ChildApp".into(), actor: "Sibling".into() });
            });
            rejects("spawn group 0", |entry| entry.spawns[0].outputs[0].actor = "child::ChildApp::Child".into());
            Ok(())
        })
        .unwrap();
}
