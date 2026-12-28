use super::{AppCompilationContext, CompiledActors, PathBuf, SourceSet, default_route_planner, parse_contract_ast};
use crate::compiler::codegen::compile::validator::schema;

fn verify(source: &str, actor: &str, expected: &str, edits: &[(&str, &str)]) {
    let sources = SourceSet::discover_inline(PathBuf::from("schema.ag"), source.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let id = model.types.names[actor];
            schema::check(&model, id, &parse_contract_ast(expected).unwrap())
                .unwrap_or_else(|error| panic!("hand-written schema for {actor}: {error}"));

            CompiledActors::from_model(&model)?;

            for &(from, to) in edits {
                let edited = expected.replacen(from, to, 1);
                assert_ne!(expected, edited, "mutation missed {from}");
                let error = schema::check(&model, id, &parse_contract_ast(&edited).unwrap()).unwrap_err();
                assert!(error.message.contains("state struct schema mismatch"), "{error}");
            }
            Ok(())
        })
        .unwrap();
}

#[test]
fn schema_checks_authored_omissions_and_connected_types() {
    let source = r#"
        state Capsule { int nonce; virtual detail; }
        state Details { int count; }
        state Expanded expands Capsule { detail: Details; }
        state Hidden { virtual slot; }
        state Nested { Details direct; }
        state Primitives { temporal time; p2sh dest; byte[3] marker; bool ready; }

        actor Vault owns Expanded {
            entry hold() emits none { require(nonce >= 0); }
        }

        actor Reader owns Details {
            entry inspect(Expanded value) consumes { vault: Vault, } emits next: Reader {
                require(value.detail.count >= 0);
                require(vault.nonce >= 0);
                unrestricted(next.value);
                become next <- self;
            }
        }

        actor Audit owns Details {
            entry inspect(Expanded value) emits none { require(value.detail.count >= 0); }
        }

        app Test { actor Vault; actor Reader; actor Audit; }
    "#;
    let expected = r#"
        contract Probe() {
            struct Expanded { int nonce; State detail; }
            struct Capsule { int nonce; }
            struct Nested { State direct; }
            struct Primitives { temporal time; byte[32] dest; byte[3] marker; bool ready; }
        }
    "#;
    verify(
        source,
        "Audit",
        expected,
        &[
            ("State detail;", "Details detail;"),
            ("State detail;", "State[1] detail;"),
            ("State detail;", "State changed;"),
            ("State direct;", "Details direct;"),
            ("byte[32] dest;", "pubkey dest;"),
            ("byte[3] marker;", "byte[2] marker;"),
            ("byte[3] marker;", "byte[] marker;"),
            ("temporal time;", "int time;"),
            ("struct Capsule {", "struct Hidden { byte[32] slot; } struct Capsule {"),
            ("struct Capsule {", "struct Details { int count; } struct Capsule {"),
            ("struct Capsule {", "struct Capsule { byte[32] detail;"),
            ("struct Expanded {", "struct Another {"),
            ("int nonce;", ""),
        ],
    );
    let physical = r#"
        contract Probe() {
            struct Expanded { int nonce; Details detail; }
            struct Details { int count; }
            struct Capsule { int nonce; }
            struct Nested { Details direct; }
            struct Primitives { temporal time; byte[32] dest; byte[3] marker; bool ready; }
            struct Gen__PhysicalExpanded { int nonce; byte[32] detail; }
        }
    "#;
    verify(
        source,
        "Reader",
        physical,
        &[
            ("Gen__PhysicalExpanded", "Gen__PhysicalCapsule"),
            ("byte[32] detail;", "State detail;"),
            ("byte[32] detail;", "byte[31] detail;"),
            ("Details detail;", "State detail;"),
        ],
    );
}

#[test]
fn schema_checks_order_and_generated_physical_fields() {
    let source = include_str!("../../../../../../tests/fixtures/emit/in_app_observe_routes/app.ag");
    let expected = include_str!("../../../../../../tests/fixtures/emit/in_app_observe_routes/Local.sil");
    verify(
        source,
        "Local",
        expected,
        &[
            ("struct Gen__ForeignState {", "struct Gen__TargetState {"),
            ("byte[32] gen__target_template;", "byte[31] gen__target_template;"),
            ("byte[32] gen__target_template;", "byte[32] gen__other_template;"),
            ("byte[32] gen__target_template;", ""),
            ("byte[32] gen__target_template;\n        int amount;", "int amount;\n        byte[32] gen__target_template;"),
        ],
    );

    let sources = SourceSet::discover_inline(PathBuf::from("schema.ag"), source.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let id = model.types.names["Local"];
            let original = parse_contract_ast(expected).unwrap();
            let mut swapped = original.clone();
            swapped.structs.swap(0, 1);
            assert!(schema::check(&model, id, &swapped).is_err());

            let mut omitted = original.clone();
            omitted.structs.pop().unwrap();
            assert!(schema::check(&model, id, &omitted).is_err());

            let mut duplicated = original;
            duplicated.structs.push(duplicated.structs.last().unwrap().clone());
            assert!(schema::check(&model, id, &duplicated).is_err());
            Ok(())
        })
        .unwrap();
}
