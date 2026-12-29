use super::{AppCompilationContext, CompiledActors, Reader, SourceSet, default_route_planner, parse_contract_ast};
use crate::compiler::model::TemplateWitnessSource;
use argent_validator::check::prelude::{Alias, Imported, Target, Template, TemplatePlan, templates};

const EXPANSION: &str = include_str!("../../../../../../tests/fixtures/emit/state_expansion/app.ag");
const ROUTES: &str = include_str!("../../../../../../examples/route_state_bodies.ag");
const CHESS: &str = include_str!("../../../../../../examples/toy_chess/app.ag");

fn exercise(source: &str, actor: &str, reason: &str, edits: &[(&str, &str)]) {
    let sources = SourceSet::discover_inline("prelude.ag".into(), source.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let compiled = CompiledActors::from_model(&model)?;
            let id = model.types.names[actor];
            let original = compiled.format_actor(id)?;
            let check = |sil| super::super::prelude::check_actor(&model, id, sil);
            check(compiled.contract(id)?)?;
            check(&parse_contract_ast(&original).unwrap())?;
            for (from, to) in edits {
                let edited = original.replacen(from, to, 1);
                assert_ne!(original, edited, "mutation missed {from}");
                let sil = parse_contract_ast(&edited).unwrap();
                let Err(error) = super::super::prelude::check_actor(&model, id, &sil) else {
                    panic!("accepted {from} -> {to}");
                };
                assert!(error.message.contains(reason), "{from}: {error}");
            }
            Ok(())
        })
        .unwrap();
}

#[test]
fn generated_prefix_preserves_incoming_arguments_and_fields() {
    use argent_validator::check::prelude::incoming;

    for (statement, preserves) in [
        ("int scratch = count + amount;", true),
        ("count = 1;", false),
        ("amount = 1;", false),
        ("if (true) { count = 1; }", false),
        ("if (true) { amount = 1; }", false),
        ("gen__state = 1;", false),
        ("gen__argument = 1;", false),
    ] {
        let source = format!(
            r#"
            contract Probe(int initial) {{
                int count = initial;
                int gen__state = initial;
                entry run(int amount, int gen__argument) {{
                    require(amount >= 0);
                    {statement}
                }}
            }}
            "#,
        );
        let contract = parse_contract_ast(&source).unwrap();
        let target = &contract.functions[0];
        let reader = Reader::default();
        assert!(incoming(&reader, &contract, target, &target.body, 1), "suffix: {statement}");
        assert_eq!(incoming(&reader, &contract, target, &target.body, 2), preserves, "prefix: {statement}");
        assert!(!incoming(&reader, &contract, target, &target.body, target.body.len() + 1), "past end");
    }
}

#[test]
fn entry_prefix_rejects_a_parameter_shadowed_by_an_output_local() {
    use super::super::prefix::{AppFacts, entry_end};
    use silverscript_lang::ast::{ExprKind, Statement};

    let source = include_str!("../../../../../../tests/fixtures/runtime/displaced_counter/app.ag");
    let sources = SourceSet::discover_inline("counter.ag".into(), source.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let (_, entry) = model.entries_in_app_order().find(|(_, entry)| entry.source().name == "bump").unwrap();
            let compiled = CompiledActors::from_model(&model)?;
            let contract = compiled.contract(entry.id.actor)?;
            let target = contract.functions.iter().find(|function| function.entrypoint && function.name == "bump").unwrap();
            let app = AppFacts::new(&model)?;
            let facts = app.actor(&model, entry.id.actor, contract)?;
            let end = entry_end(&model, entry, target, contract, &facts)?;
            let index_name = target.body[..end]
                .iter()
                .find_map(|statement| match statement {
                    Statement::VariableDefinition { name, expr: Some(expr), .. }
                        if matches!(&expr.kind, ExprKind::Call { name, .. } if name == "OpAuthOutputIdx") => Some(name.clone()),
                    _ => None,
                })
                .expect("authorized output index declaration");

            // Change only the retained parameter. All prefix statements stay intact.
            let mut collision = target.clone();
            collision.params[0].name = index_name;
            let error = entry_end(&model, entry, &collision, contract, &facts).unwrap_err();
            assert_eq!(error.message, "translation validation failed for `Foo::bump`: entry prelude overwrites an incoming binding");
            Ok(())
        })
        .unwrap();
}

#[test]
fn prelude_expansion_authenticates_and_unpacks_the_source_state() {
    exercise(
        EXPANSION,
        "Forager",
        "authenticated state expansion prelude",
        &[
            ("blake3(byte[](gen__strategy_forager_strategy_preimage))", "sha256(byte[](gen__strategy_forager_strategy_preimage))"),
            (" == strategy);", " == energy);"),
            ("strategy = init_strategy;", "strategy = energy;"),
            ("byte[8] gen__strategy_forager_strategy_preimage", "byte[9] gen__strategy_forager_strategy_preimage"),
            ("gen__strategy_forager_strategy_preimage.slice(0, 8)", "gen__strategy_forager_strategy_preimage.slice(1, 8)"),
            ("int gen__strategy_hunger", "int gen__strategy_wrong"),
            ("require(energy > 0);", "if (true) { gen__strategy_hunger = 0; } require(energy > 0);"),
            (
                "require(blake3(byte[](gen__strategy_forager_strategy_preimage)) == strategy);",
                "if (true) { require(blake3(byte[](gen__strategy_forager_strategy_preimage)) == strategy); }",
            ),
            ("require(blake3(byte[](gen__strategy_forager_strategy_preimage)) == strategy);", ""),
        ],
    );
}

#[test]
fn prelude_expansion_preserves_every_packed_field_shape() {
    let source = r#"
        state Backing { virtual first; virtual second; int nonce; }
        state First {
            byte small;
            bool flag;
            int count;
            temporal expiry;
            byte[3] payload;
            pubkey public_key;
            sig signature;
            datasig data_signature;
            cov_id covenant;
            p2sh script_hash;
            actor_type<Backing> handle;
        }
        state Second { int total; }
        state Expanded expands Backing { first: First; second: Second; }
        actor A owns Expanded {
            entry inspect() emits none { require(first.count >= 0 && second.total >= 0); }
        }
        app Test { actor A; }
    "#;
    exercise(
        source,
        "A",
        "authenticated state expansion prelude",
        &[
            ("gen__first_first_preimage[0]", "gen__first_first_preimage[1]"),
            ("bool(gen__first_first_preimage[1])", "bool(gen__first_first_preimage[0])"),
            ("gen__first_first_preimage.slice(2, 10)", "gen__first_first_preimage.slice(2, 11)"),
            ("temporal(OpBin2Num(", "int(OpBin2Num("),
            ("pubkey gen__first_public_key", "byte[32] gen__first_public_key"),
            ("sig gen__first_signature", "byte[65] gen__first_signature"),
            ("datasig gen__first_data_signature", "byte[64] gen__first_data_signature"),
            ("gen__first_first_preimage.slice(246, 278)", "gen__first_first_preimage.slice(214, 246)"),
            ("gen__second_second_preimage.slice(0, 8)", "gen__first_first_preimage.slice(0, 8)"),
        ],
    );
}

#[test]
fn prelude_opened_and_carried_tables_have_exact_providers_and_offsets() {
    exercise(
        ROUTES,
        "Archive",
        "entry template prelude",
        &[
            (" == gen__mux_routes_digest);", " == gen__mux_template);"),
            ("byte[64] gen__mux_routes\n    )", "byte[63] gen__mux_routes\n    )"),
            ("gen__mux_routes.slice(0, 32)", "gen__mux_routes.slice(32, 64)"),
            ("gen__mux_routes.slice(0, 32)", "gen__other_routes.slice(0, 32)"),
            ("require(blake3(byte[](gen__mux_routes)) == gen__mux_routes_digest);", ""),
        ],
    );
    exercise(CHESS, "Mux", "entry template prelude", &[("gen__mux_routes.slice(32, 64)", "gen__mux_routes.slice(0, 32)")]);
    exercise(
        ROUTES,
        "Archive",
        "route field prefix",
        &[("gen__mux_routes_digest = gen__init_mux_routes_digest", "gen__mux_routes_digest = gen__init_mux_template")],
    );
}

#[test]
fn prelude_checks_the_current_lengths_and_fixed_script_aliases() {
    let source = include_str!("../../../../../../tests/fixtures/emit/single_actor_self_consume/app.ag");
    let source = source.replace("app Test {", "actor Other { entry idle() emits none {} } app Test { actor Other;");
    exercise(
        &source,
        "Counter",
        "entry template prelude",
        &[("int(gen__const_counter_prefix_len)", "int(gen__const_counter_suffix_len)")],
    );
    let source = include_str!("../../../../../../tests/fixtures/runtime/context_fixed_actor_scripts/app.ag");
    exercise(
        source,
        "Controller",
        "entry template prelude",
        &[("gen__note_fixed_spk = gen__note_fixed_spk_const", "gen__note_fixed_spk = gen__other_fixed_spk_const")],
    );
}

#[test]
fn prelude_witness_plan_cannot_redirect_a_slice_to_the_wrong_actor() {
    let sources = SourceSet::discover_inline("routes.ag".into(), ROUTES.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let mut model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let actor = model.types.names["Archive"];
            let original = CompiledActors::from_model(&model)?.format_actor(actor)?;
            let edited = original.replace("gen__mux_routes.slice(0, 32)", "gen__mux_routes.slice(32, 64)");
            assert_ne!(original, edited);
            let plan = model.witness_plans.iter_mut().find(|(id, _)| id.actor == actor).unwrap().1;
            let offset = plan
                .templates
                .iter_mut()
                .find_map(|template| match &mut template.source {
                    TemplateWitnessSource::FamilyTable { offset, .. } if template.actor == "Pawn" => Some(offset),
                    _ => None,
                })
                .unwrap();
            assert_eq!(*offset, 0);
            *offset = 32;
            let sil = parse_contract_ast(&edited).unwrap();
            let error = super::super::prelude::check_actor(&model, actor, &sil).unwrap_err();
            assert!(error.message.contains("entry template prelude"), "{error}");
            Ok(())
        })
        .unwrap();
}

#[test]
fn prelude_imported_template_must_bind_the_linked_hash() {
    let code = "contract A() { byte[32] constant gen__dependency_remote_template_const = byte[32](0x1212121212121212121212121212121212121212121212121212121212121212);
        entry run() { byte[32] gen__dependency_remote_template = gen__dependency_remote_template_const; require(true); } }";
    let mut plan = TemplatePlan {
        owner_state: b"AState".to_vec(),
        targets: vec![Target {
            actor: b"Dependency::Remote".to_vec(),
            linked: true,
            current: false,
            read: true,
            write: false,
            transition: None,
        }],
        openings: vec![],
        templates: vec![Template {
            actor: b"Dependency::Remote".to_vec(),
            witness_actor: b"Dependency::Remote".to_vec(),
            local: b"gen__dependency_remote_template".to_vec(),
            slot: None,
        }],
        imported: vec![Imported {
            actor: b"Dependency::Remote".to_vec(),
            alias: Alias {
                local: b"gen__dependency_remote_template".to_vec(),
                constant: b"gen__dependency_remote_template_const".to_vec(),
                value: Some(vec![0x12; 32]),
            },
        }],
        fixed: vec![],
        current_lengths: ["prefix", "suffix"].map(|part| Alias {
            local: format!("gen__a_{part}_len").into_bytes(),
            constant: format!("gen__const_a_{part}_len").into_bytes(),
            value: None,
        }),
    };
    let sil = parse_contract_ast(code).unwrap();
    let check = |plan: &TemplatePlan| templates(&Reader::default(), &sil, &sil.functions[0], 0, &[], plan);
    assert_eq!(check(&plan), Some(1));
    plan.imported[0].alias.value.as_mut().unwrap()[31] = 0x13;
    assert_eq!(check(&plan), None);
}
