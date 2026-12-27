use argent_validator::check::observe;

use super::super::observe::groups;
use super::{AppCompilationContext, CompiledActors, PathBuf, Reader, SourceSet, default_route_planner, parse_contract_ast};
use crate::compiler::model::ConstResolver;

fn verify_fixture(source: &str, mutations: &[(&str, &str, &str)]) {
    let sources = SourceSet::discover_inline(PathBuf::from("observations.ag"), source.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let compiled = CompiledActors::from_model(&model)?;
            let reader = Reader::default();
            let singleton = model.app_actors.iter().count() == 1;
            let consts = ConstResolver::from_resolved(model.resolution, &model.types.display_names);
            for (_, entry) in model.entries_in_app_order() {
                let target = &compiled.contract(entry.id.actor)?.functions;
                let target = target.iter().find(|f| f.entrypoint && f.name == entry.source().name).unwrap();
                let groups = groups(&model, entry, &consts)?;
                let (start, end) =
                    observe::locate(&reader, &groups, &target.body, singleton).expect("accepted unmodified observation section");
                assert_eq!(observe::check(&reader, &groups, &target.body, start, singleton), Some(end));
                assert_eq!(observe::check(&reader, &groups, &target.body[..end], start, singleton), Some(end));
                if !groups.is_empty() {
                    assert_eq!(observe::check(&reader, &groups, &target.body, start + 1, singleton), None);
                    assert_eq!(observe::check(&reader, &groups, &target.body[..end - 1], start, singleton), None);
                }
                for &(_, from, to) in mutations.iter().filter(|(name, ..)| *name == entry.source().name) {
                    let formatted = compiled.format_actor(entry.id.actor)?;
                    let original = formatted
                        .lines()
                        .filter(|line| !line.trim_start().starts_with("//"))
                        .flat_map(str::split_whitespace)
                        .collect::<Vec<_>>()
                        .join(" ");
                    let (header, body) = original.split_at(original.find(&format!("entry {}(", entry.source().name)).unwrap());
                    assert!(body.contains(from), "mutation missed {from} in {}", entry.source().name);
                    let changed = format!("{header}{}", body.replacen(from, to, 1));
                    let contract = parse_contract_ast(&changed).unwrap();
                    let mutated = contract.functions.iter().find(|f| f.entrypoint && f.name == entry.source().name).unwrap();
                    assert_eq!(observe::locate(&reader, &groups, &mutated.body, singleton), None, "accepted {from} -> {to}");
                }
            }
            Ok(())
        })
        .unwrap();
}

#[test]
fn singleton_observations_are_contiguous_and_use_the_declared_covenants() {
    let source = r#"
        state LocalState { cov_id prior; }
        actor Local owns LocalState {
            entry inspect(cov_id id)
            observes first by self.prior { inputs { source: Local, } }
            observes second by id { inputs { remote: Local, } }
            emits none {
                require(first.inputs.source.value > second.inputs.remote.value);
            }
        }
        app Test { actor Local; }
    "#;
    let first = "byte[32] gen__first_cov_id = prior;";
    let second = "byte[32] gen__second_cov_id = id;";
    let count = "require(OpCovInputCount(gen__first_cov_id) == 1);";
    verify_fixture(
        source,
        &[
            ("inspect", first, "byte[32] gen__first_cov_id = id;"),
            ("inspect", first, "prior = id; byte[32] gen__first_cov_id = prior;"),
            ("inspect", first, "id = prior; byte[32] gen__first_cov_id = prior;"),
            ("inspect", second, "require(true); byte[32] gen__second_cov_id = id;"),
            ("inspect", count, ""),
            ("inspect", count, "if (false) { require(OpCovInputCount(gen__first_cov_id) == 1); }"),
            ("inspect", "OpCovOutputCount(gen__first_cov_id) == 0", "OpCovOutputCount(gen__first_cov_id) == 1"),
            ("inspect", "readInputState(gen__first_source_input_idx)", "readInputState(this.activeInputIndex)"),
        ],
    );
}

#[test]
fn fixed_observation_ranges_check_every_slot_and_cache_write() {
    verify_fixture(
        include_str!("../../../../../../tests/fixtures/emit/observed_input_output_ranges/app.ag"),
        &[
            ("inspect", "OpCovInputCount(gen__remote_cov_id) - 2", "OpCovInputCount(gen__remote_cov_id) - 1"),
            ("inspect", "OpCovOutputCount(gen__remote_cov_id) - 2", "OpCovInputCount(gen__remote_cov_id) - 2"),
            ("inspect", "gen__0_observed_1_assets_count >= 1", "gen__0_observed_1_assets_count >= 0"),
            ("inspect", "gen__0_observed_output_1_assets_output_count <= 3", "gen__0_observed_output_1_assets_output_count <= 4"),
            ("inspect", "gen__0_observed_1_assets_count, 2", "gen__0_observed_1_assets_count, 1"),
            ("inspect", "1 + gen__0_observed_1_assets_position", "2 + gen__0_observed_1_assets_position"),
            ("inspect", "OpCovInputCount(gen__remote_cov_id) - 1", "1"),
            ("inspect", "OpCovOutputCount(gen__remote_cov_id) - 1", "1"),
            (
                "inspect",
                "AssetState[] gen__0_observed_1_assets_authored_states;",
                "MarkerState[] gen__0_observed_1_assets_authored_states;",
            ),
            ("inspect", "amount: gen__0_observed_1_assets_state.amount", "amount: 1"),
            ("inspect", "gen__asset_suffix_len, gen__asset_template", "gen__asset_prefix_len, gen__asset_template"),
            ("inspect", "gen__asset_suffix_len, gen__asset_template", "gen__asset_suffix_len, gen__marker_template"),
            (
                "inspect",
                "byte[32] gen__remote_cov_id = asset_id;",
                "gen__asset_prefix_len = 0; byte[32] gen__remote_cov_id = asset_id;",
            ),
            ("inspect_optional", "gen__asset_prefix.length", "gen__asset_suffix.length"),
        ],
    );
}

#[test]
fn open_observation_reads_the_bound_template_and_lengths() {
    verify_fixture(
        include_str!("../../../../../../tests/fixtures/runtime/context_open_ranges/app.ag"),
        &[
            (
                "inspect",
                "gen__actor_type_self_item_type_suffix_len, item_type",
                "gen__actor_type_self_item_type_suffix_len, remote_id",
            ),
            ("infer", "byte[32] observed_item = gen__remote_observed_item_template;", ""),
            ("infer", "byte[32] observed_item = gen__remote_observed_item_template;", "byte[32] observed_item = item_type;"),
            ("infer", "gen__remote_observed_item_suffix_len, observed_item", "gen__remote_observed_item_suffix_len, item_type"),
        ],
    );
    verify_fixture(
        r#"
            state Item { int amount; }
            actor Observer {
                entry inspect(cov_id id, actor_type<Item> chosen)
                observes remote by id { inputs { item: chosen, } }
                emits none { require(remote.inputs.item.amount > 0); }
            }
            app Test { actor Observer; }
        "#,
        &[("inspect", "gen__actor_type_arg_chosen_suffix_len, chosen", "gen__actor_type_arg_chosen_suffix_len, id")],
    );
}

#[test]
fn inferred_actor_used_by_two_outputs_is_materialized_once() {
    let source = include_str!("../../../../../../tests/fixtures/emit/open_observed_actor_binding/app.ag")
        .replace("agent: observed_agent,", "left: observed_agent, right: observed_agent,")
        .replace("agent <- observed_agent(next_state),", "left <- observed_agent(next_state), right <- observed_agent(next_state),");
    let binding = "byte[32] observed_agent = gen__remote_observed_agent_template;";
    let duplicate = format!("{binding} {binding}");
    verify_fixture(&source, &[("advance", binding, &duplicate)]);
}

#[test]
fn named_bounds_and_partial_range_cache_follow_source_layout() {
    let source = r#"
        const int LOW = 1;
        const int HIGH = LOW + 2;
        state Capsule { virtual info; int amount; }
        state Detail { int sequence; }
        state Expanded expands Capsule { info: Detail; }
        actor Member owns Expanded {
            entry stop() emits none { require(amount > 0); }
        }
        actor Observer {
            entry inspect(cov_id id)
            observes remote by id { inputs { items: Member[LOW..=HIGH], } }
            emits none { require(remote.inputs.items[0].amount > 0); }
        }
        app Test { actor Member; actor Observer; }
    "#;
    verify_fixture(
        source,
        &[
            ("inspect", "gen__0_observed_0_items_count <= 3", "gen__0_observed_0_items_count <= 2"),
            ("inspect", "int[] gen__0_observed_0_items_amount_values;", "bool[] gen__0_observed_0_items_amount_values;"),
            ("inspect", "gen__0_observed_0_items_state.amount", "1"),
        ],
    );
}
