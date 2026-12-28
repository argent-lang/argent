use super::{AppCompilationContext, PathBuf, SourceSet, default_route_planner};
use crate::compiler::{
    codegen::compile::validator::destinations,
    model::{ClauseActorTypeRef, CovenantGroupId, InteractionId},
    syntax::{body::RouteId, node::EntryId},
};
use crate::error::Result;

fn with_model(source: &str, app: Option<&str>, check: impl FnOnce(&mut AppCompilationContext<'_>) -> Result<()>) {
    let source = SourceSet::discover_inline(PathBuf::from("destinations.ag"), source.to_owned()).unwrap();
    source
        .with_resolved(|program| {
            let mut model = AppCompilationContext::from_resolved(&program, app, &Default::default(), &default_route_planner)?;
            check(&mut model)
        })
        .unwrap();
}

const BRANCH: &str = "
    state Payload { int amount; }
    actor enum Choices { Alpha; Beta; }
    actor Hub owns Payload {
        entry route(bool pick_static, Choices first, Choices second, Payload payload)
        emits { left: Choices, right: Choices } {
            unrestricted(left.value);
            unrestricted(right.value);
            if (pick_static) {
                become { left <- Alpha(payload), right <- Beta(payload) };
            } else {
                become { left <- first(payload), right <- second(payload) };
            }
        }
    }
    actor Alpha owns Payload { entry hold() emits none { require(amount > 0); } }
    actor Beta owns Payload { entry hold() emits none { require(amount >= 0); } }
    app Test { actor Hub; actor Alpha; actor Beta; }
";

fn mutant(
    source: &str,
    app: Option<&str>,
    actor: &str,
    from: &str,
    to: &str,
    inspect: impl FnOnce(&AppCompilationContext<'_>, &AppCompilationContext<'_>, EntryId),
) {
    let changed = source.replacen(from, to, 1);
    assert_ne!(source, changed);
    with_model(source, app, |original| {
        with_model(&changed, app, |replacement| {
            let id = EntryId { actor: original.types.names[actor], index: 0 };
            assert!(destinations::entry(original, original.entry_model_by_id(id)?)?);
            assert!(destinations::entry(replacement, replacement.entry_model_by_id(id)?)?);
            inspect(original, replacement, id);
            assert!(!destinations::entry(original, replacement.entry_model_by_id(id)?)?, "accepted {from} → {to}");
            Ok(())
        });
        Ok(())
    });
}

#[test]
fn swaps_two_same_layout_output_mappings_in_one_branch() {
    let source = BRANCH.replace("right <- Beta(payload)", "right <- Alpha(payload)");
    mutant(
        &source,
        None,
        "Hub",
        "left <- Alpha(payload), right <- Alpha(payload)",
        "right <- Alpha(payload), left <- Alpha(payload)",
        |original, replacement, id| {
            let original = original.entry_model_by_id(id).unwrap();
            let replacement = replacement.entry_model_by_id(id).unwrap();
            let left = Some((CovenantGroupId::Current, InteractionId::CurrentOutput(0)));
            let right = Some((CovenantGroupId::Current, InteractionId::CurrentOutput(1)));
            assert_eq!(original.route_output(RouteId(0)), left);
            assert_eq!(original.route_output(RouteId(1)), right);
            assert_eq!(replacement.route_output(RouteId(0)), right);
            assert_eq!(replacement.route_output(RouteId(1)), left);
        },
    );
}

#[test]
fn rejects_a_different_static_actor_selector_or_exact_self_successor() {
    mutant(BRANCH, None, "Hub", "left <- Alpha(payload)", "left <- Beta(payload)", |_, _, _| {});
    mutant(BRANCH, None, "Hub", "left <- first(payload)", "left <- second(payload)", |_, _, _| {});
    mutant(
        "actor Wallet { entry renew() emits next: Wallet { unrestricted(next.value); become next <- self; } } app Test { actor Wallet; }",
        None,
        "Wallet",
        "next <- self",
        "next <- Wallet()",
        |_, _, _| {},
    );
}

const MULTIPLE_SPAWNS: &str = include_str!("../../../../../../tests/fixtures/runtime/context_multiple_genesis_spawns/app.ag");
const OPEN_RANGES: &str = include_str!("../../../../../../tests/fixtures/runtime/context_open_ranges/app.ag");
const SPAWN_RANGES: &str = include_str!("../../../../../../tests/fixtures/emit/spawn_ranges/app.ag");

#[test]
fn rejects_foreign_output_swaps_with_identical_actor_types() {
    mutant(
        MULTIPLE_SPAWNS,
        Some("ControllerApp"),
        "Controller",
        "left <- self.pair_type(first_left),\n            right <- self.pair_type(first_right)",
        "right <- self.pair_type(first_left),\n            left <- self.pair_type(first_right)",
        |original, replacement, id| {
            let original = original.entry_model_by_id(id).unwrap();
            let replacement = replacement.entry_model_by_id(id).unwrap();
            assert_eq!(original.route_output(RouteId(0)), replacement.route_output(RouteId(1)));
            assert_eq!(original.route_output(RouteId(1)), replacement.route_output(RouteId(0)));
        },
    );
}

#[test]
fn rejects_foreign_group_swaps_with_identical_labels() {
    let changed = MULTIPLE_SPAWNS
        .replace("require first_pair.outputs", "require swap_tmp.outputs")
        .replace("require third_pair.outputs", "require first_pair.outputs")
        .replace("require swap_tmp.outputs", "require third_pair.outputs");
    mutant(MULTIPLE_SPAWNS, Some("ControllerApp"), "Controller", MULTIPLE_SPAWNS, &changed, |original, replacement, id| {
        let original = original.entry_model_by_id(id).unwrap();
        let replacement = replacement.entry_model_by_id(id).unwrap();
        let left_in_first = Some((CovenantGroupId::Genesis(0), InteractionId::SpawnedOutput { spawn: 0, output: 0 }));
        let left_in_third = Some((CovenantGroupId::Genesis(2), InteractionId::SpawnedOutput { spawn: 2, output: 0 }));
        assert_eq!(original.route_output(RouteId(0)), left_in_first);
        assert_eq!(replacement.route_output(RouteId(0)), left_in_third);
    });
}

#[test]
fn rejects_a_different_spawn_actor_type_with_the_same_state() {
    let source = OPEN_RANGES.replace(
        "entry launch(actor_type<ItemState> chosen,",
        "entry launch(actor_type<ItemState> chosen, actor_type<ItemState> alternate,",
    );
    with_model(&source, None, |model| {
        let id = model
            .entries_in_app_order()
            .find(|(actor, entry)| actor.name == "Observer" && entry.source().name == "launch")
            .unwrap()
            .1
            .id;
        assert!(destinations::entry(model, model.entry_model_by_id(id)?)?);
        let witness = &mut model.witness_plans.get_mut(&id).unwrap().spawn_outputs[0];
        let Some(ClauseActorTypeRef::EntryArgument { index, name, .. }) = &mut witness.source else {
            panic!("expected a spawned actor type argument");
        };
        assert_eq!((*index, name.as_str()), (0, "chosen"));
        *index = 1;
        *name = "alternate".into();
        assert!(!destinations::entry(model, model.entry_model_by_id(id)?)?);
        Ok(())
    });
}

#[test]
fn rejects_a_different_fixed_selector_ordinal() {
    let source = BRANCH
        .replace("if (pick_static) {", "Choices fixed = Choices::Alpha;\n            if (pick_static) {")
        .replace("left <- first(payload)", "left <- fixed(payload)");
    mutant(&source, None, "Hub", "Choices fixed = Choices::Alpha", "Choices fixed = Choices::Beta", |a, b, id| {
        assert_eq!(a.entry_model_by_id(id).unwrap().template_selectors()["fixed"].fixed_index, Some(0));
        assert_eq!(b.entry_model_by_id(id).unwrap().template_selectors()["fixed"].fixed_index, Some(1));
    });
}

#[test]
fn accepts_reassigned_and_indexed_selector_locals() {
    for initializer in ["Choices::Alpha; fixed = Choices::Beta", "Choices[1]"] {
        let source = BRANCH
            .replace("if (pick_static) {", &format!("Choices fixed = {initializer};\n            if (pick_static) {{"))
            .replace("left <- first(payload)", "left <- fixed(payload)");
        with_model(&source, None, |model| {
            let id = EntryId { actor: model.types.names["Hub"], index: 0 };
            let entry = model.entry_model_by_id(id)?;
            assert_eq!(entry.template_selectors()["fixed"].fixed_index, None);
            assert!(destinations::entry(model, entry)?);
            Ok(())
        });
    }
}

#[test]
fn rejects_a_different_resolved_range_maximum() {
    let source = format!("const int MAX = 2;\n{}", SPAWN_RANGES.replace("Item[0..=2]", "Item[0..=MAX]"));
    mutant(&source, None, "Launcher", "const int MAX = 2", "const int MAX = 3", |_, _, _| {});
}

#[test]
fn accepts_existing_current_observed_and_spawned_routes() {
    let fixtures = [
        (include_str!("../../../../../../examples/route_state_body_choice.ag"), None),
        (include_str!("../../../../../../examples/toy_chess/app.ag"), None),
        (include_str!("../../../../../../tests/fixtures/emit/in_app_observe_routes/app.ag"), None),
        (include_str!("../../../../../../tests/fixtures/emit/open_observed_actor_binding/app.ag"), None),
        (include_str!("../../../../../../tests/fixtures/emit/open_observed_state_handle/app.ag"), None),
        (include_str!("../../../../../../tests/fixtures/emit/observed_input_output_ranges/app.ag"), None),
        (SPAWN_RANGES, None),
        (OPEN_RANGES, None),
        (MULTIPLE_SPAWNS, Some("ControllerApp")),
        (MULTIPLE_SPAWNS, Some("PairApp")),
    ];
    for (source, app) in fixtures {
        with_model(source, app, |model| {
            for (actor, entry) in model.entries_in_app_order() {
                assert!(destinations::entry(model, entry)?, "{}::{}", actor.name, entry.source().name);
            }
            Ok(())
        });
    }
}
