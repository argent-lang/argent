use super::{
    AppCompilationContext, CompiledActors, FunctionAst, PathBuf, Reader, SourceSet, default_route_planner, parse_contract_ast,
};
use argent_validator::check::spawn;

const RANGES: &str = include_str!("../../../../../../tests/fixtures/emit/spawn_ranges/app.ag");
const RANGES_SIL: &str = include_str!("../../../../../../tests/fixtures/emit/spawn_ranges/Launcher.sil");
const SINGLETONS: &str = include_str!("../../../../../../examples/spawns.ag");

fn exercise(
    source: &str,
    actor_name: &str,
    mutation_sil: Option<&str>,
    mutations: &[(&str, &str, &str)],
    cursors: &[(&str, usize, usize)],
) {
    let sources = SourceSet::discover_inline(PathBuf::from("spawn.ag"), source.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let compiled = CompiledActors::from_model(&model)?;
            let (id, _) = model.app_actors.iter_with_ids().find(|(_, actor)| *actor == actor_name).unwrap();
            let reader = Reader::default();
            let check = |target: &FunctionAst<'_>| {
                let (_, entry) =
                    model.entries_in_app_order().find(|(_, e)| e.id.actor == id && e.source().name == target.name).unwrap();
                spawn::check(&reader, entry.source(), entry, target)
            };
            let sil = compiled.format_actor(id)?;
            let reparsed = parse_contract_ast(&sil).unwrap();
            let mutation_sil = mutation_sil.unwrap_or(&sil);
            let baseline = parse_contract_ast(mutation_sil).unwrap();
            for contract in [compiled.contract(id)?, &reparsed, &baseline] {
                for target in contract.functions.iter().filter(|f| f.entrypoint) {
                    assert!(check(target), "rejected {} in {sil}", target.name);
                }
                for &(name, start, end) in cursors {
                    let target = contract.functions.iter().find(|f| f.name == name && f.entrypoint).unwrap();
                    let (_, entry) = model.entries_in_app_order().find(|(_, e)| e.id.actor == id && e.source().name == name).unwrap();
                    assert_eq!(spawn::match_at(&reader, entry.source(), entry, &target.body, start), Some(end));
                    assert_eq!(spawn::match_at(&reader, entry.source(), entry, &target.body[..end - 1], start), None);
                    assert_eq!(spawn::match_at(&reader, entry.source(), entry, &target.body, start + 1), None);
                }
            }
            for &(entry, from, to) in mutations {
                assert!(mutation_sil.contains(from), "missing control syntax {from}");
                let changed = mutation_sil.replacen(from, to, 1);
                let contract = parse_contract_ast(&changed).unwrap();
                let target = contract.functions.iter().find(|f| f.name == entry && f.entrypoint).unwrap();
                assert!(!check(target), "accepted `{from}` replaced by `{to}`");
            }
            Ok(())
        })
        .unwrap();
}

#[test]
fn spawn_singleton_records_match_source_order_and_exact_serialization() {
    exercise(
        SINGLETONS,
        "Controller",
        None,
        &[
            ("launch", "OpOutpointTxId(this.activeInputIndex)", "OpOutpointTxId(0)"),
            ("launch", "OpOutpointIndex(this.activeInputIndex)", "OpOutpointIndex(0)"),
            ("launch", "as byte[8].slice(0, 4)", "as byte[8].slice(0, 5)"),
            ("launch", "2 as byte[8]", "1 as byte[8]"),
            ("launch", "gen__new_pair_left_output_idx as byte[8]", "gen__new_pair_right_output_idx as byte[8]"),
            ("launch", "tx.outputs[gen__new_pair_left_output_idx].value", "tx.outputs[gen__new_pair_right_output_idx].value"),
            ("launch", "byte[2](0x0000)", "byte[2](0x0001)"),
            ("launch", "35 as byte[8]", "36 as byte[8]"),
            (
                "launch",
                "OpTxOutputSpkSubstr(gen__new_pair_left_output_idx, 2, 37)",
                "OpTxOutputSpkSubstr(gen__new_pair_left_output_idx, 0, 37)",
            ),
            (
                "launch",
                "OpTxOutputSpkSubstr(gen__new_pair_left_output_idx, 2, 37)",
                "OpTxOutputSpkSubstr(gen__new_pair_right_output_idx, 2, 37)",
            ),
            ("launch", "byte[](\"CovenantID\")", "byte[](\"CovenantId\")"),
            ("launch", "OpOutputCovenantId(gen__new_pair_left_output_idx)", "OpOutputCovenantId(gen__new_pair_right_output_idx)"),
        ],
        &[],
    );
}

#[test]
fn spawn_range_prelude_validates_every_contiguous_statement() {
    let source = format!("const int MIN = 1; const int MAX = 3;\n{}", RANGES.replace("Item[1..=3]", "Item[MIN..=MAX]"));
    exercise(
        &source,
        "Launcher",
        Some(RANGES_SIL),
        &[
            ("launch", "gen__0_spawned_output_0_items_output_indices.length;", "gen__1_spawned_output_1_items_output_indices.length;"),
            ("launch", "require(gen__0_spawned_output_0_items_output_count >= 0);", ""),
            ("launch", "gen__0_spawned_output_0_items_output_count <= 2", "gen__0_spawned_output_0_items_output_count <= 3"),
            ("launch", "gen__leading_genesis_previous_index = -1;", "gen__leading_genesis_previous_index = 0;"),
            ("launch", "gen__0_spawned_output_0_items_output_position, 0,", "gen__0_spawned_output_0_items_output_position, 1,"),
            ("launch", "gen__0_spawned_output_0_items_output_count, 2)", "gen__0_spawned_output_0_items_output_count, 3)"),
            ("launch", "indices[gen__0_spawned_output_0_items_output_position];", "indices[0];"),
            (
                "launch",
                "gen__leading_genesis_previous_index < gen__0_spawned_output_0_items_output_idx",
                "gen__leading_genesis_previous_index <= gen__0_spawned_output_0_items_output_idx",
            ),
            (
                "launch",
                "gen__leading_genesis_preimage = gen__leading_genesis_preimage +",
                "gen__leading_genesis_preimage = gen__leading_genesis_preimage + gen__leading_genesis_preimage +",
            ),
            ("launch", "gen__leading_genesis_previous_index = gen__0_spawned_output_0_items_output_idx;", ""),
            ("launch", ": gen__leading_tail_output_idx;", ": gen__mixed_head_output_idx;"),
            (
                "launch",
                "require(OpOutputCovenantId(gen__leading_genesis_first_index) == leading_id);",
                "if (true) { require(OpOutputCovenantId(gen__leading_genesis_first_index) == leading_id); }",
            ),
            (
                "launch",
                "int gen__1_spawned_output_1_items_output_count =",
                "require(true); int gen__1_spawned_output_1_items_output_count =",
            ),
            (
                "launch",
                "gen__mixed_genesis_first_index = gen__mixed_head_output_idx;",
                "gen__mixed_genesis_first_index = gen__mixed_tail_output_idx;",
            ),
            ("launch", "require(gen__leading_genesis_first_index < gen__mixed_genesis_first_index);", ""),
            ("launch_only", "gen__0_spawned_output_0_items_output_count >= 1", "gen__0_spawned_output_0_items_output_count >= 0"),
            (
                "launch_only",
                "gen__batch_genesis_first_index = gen__0_spawned_output_0_items_output_indices[0];",
                "gen__batch_genesis_first_index = gen__0_spawned_output_0_items_output_indices[1];",
            ),
        ],
        &[("launch", 2, 30), ("launch_only", 1, 10)],
    );
}

#[test]
fn spawn_checks_are_mandatory_for_retained_contracts() {
    use silverscript_lang::ast::{ExprKind, Statement};

    let sources = SourceSet::discover_inline(PathBuf::from("spawn.ag"), RANGES.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let mut compiled = CompiledActors::from_model(&model)?;
            let (id, _) = model.app_actors.iter_with_ids().find(|(_, actor)| *actor == "Launcher").unwrap();
            let contract = &mut compiled.contracts.get_mut(&id).unwrap().contract;
            let target = contract.functions.iter_mut().find(|f| f.name == "launch_only").unwrap();
            let expr = target
                .body
                .iter_mut()
                .find_map(|statement| match statement {
                    Statement::VariableDefinition { name, expr, .. } if name == "gen__batch_genesis_first_index" => expr.as_mut(),
                    _ => None,
                })
                .unwrap();
            let ExprKind::ArrayIndex { index, .. } = &mut expr.kind else { panic!("expected range element") };
            index.kind = ExprKind::Int(1);
            let error = super::super::check(&model, &compiled).unwrap_err();
            assert!(error.to_string().contains("Launcher::launch_only"));
            assert!(error.to_string().contains("mismatched spawn prelude"));
            Ok(())
        })
        .unwrap();
}
