use super::{
    AppCompilationContext, CompiledActors, ContractAst, DeclId, PathBuf, SourceSet, default_route_planner, parse_contract_ast,
};
use crate::compiler::codegen::compile::validator::{helpers, inventory::check_actor};
use silverscript_lang::ast::{Expr, format_contract_ast};

fn fixture(source: &str, actor: &str, test: impl Fn(&AppCompilationContext<'_>, DeclId, &ContractAst<'_>)) {
    let sources = SourceSet::discover_inline(PathBuf::from("inventory.ag"), source.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let compiled = CompiledActors::from_model(&model)?;
            let (id, _) = model.app_actors.iter_with_ids().find(|(_, name)| *name == actor).unwrap();
            let sil = compiled.contract(id)?;
            check_actor(&model, id, sil)?;
            test(&model, id, sil);
            Ok(())
        })
        .unwrap();
}

fn index(sil: &ContractAst<'_>, name: &str) -> usize {
    sil.functions.iter().position(|f| f.name == name).unwrap_or_else(|| panic!("missing {name}"))
}

#[test]
fn function_inventory_rejects_extra_missing_and_shadowing_declarations() {
    fixture(
        r#"
            fn twice(int n) -> int { return n + n; }
            actor Counter {
                fn next(int n) -> int { return n + 1; }
                entry verify(int n) emits none { require(twice(next(n)) > 0); }
            }
            app Test { actor Counter; }
        "#,
        "Counter",
        |model, id, sil| {
            let entry = index(sil, "verify");
            let actor_helper = index(sil, "next");

            let mut extra = sil.clone();
            let mut added = extra.functions[actor_helper].clone();
            added.name = "arbitrary_helper".to_owned();
            extra.functions.push(added);
            assert!(check_actor(model, id, &extra).is_err());

            extra.functions.last_mut().unwrap().name = "verify".to_owned();
            assert!(check_actor(model, id, &extra).is_err());
            extra.functions.last_mut().unwrap().name = "next".to_owned();
            assert!(check_actor(model, id, &extra).is_err());

            let mut missing = sil.clone();
            missing.functions.remove(entry);
            assert!(check_actor(model, id, &missing).is_err());
            let mut missing = sil.clone();
            missing.functions.remove(actor_helper);
            assert!(check_actor(model, id, &missing).is_err());
        },
    );
}

#[test]
fn function_inventory_requires_the_clause_range_helper() {
    let source = include_str!("../../../../../../tests/fixtures/emit/entry_range_outputs/app.ag")
        .replace("require(next[i].value >= 0);", "unrestricted(next[i].value);");
    fixture(&source, "Batch", |model, id, sil| {
        assert_eq!(format_contract_ast(sil).matches("gen__checked_range_index(").count(), 1);
        let mut missing = sil.clone();
        missing.functions.remove(index(sil, "gen__checked_range_index"));
        assert!(check_actor(model, id, &missing).is_err());
    });
}

#[test]
fn function_inventory_matches_both_dispatch_reader_targets() {
    fixture(
        r#"
            interface Wire { fn ready() -> bool; }
            actor Service implements Wire {
                entry ready() emits none { serve Wire::ready as || => true; }
            }
            state CallerState { cov_id service; }
            actor Caller owns CallerState {
                entry read(int index) emits none {
                    p2sh_input input = bind_input(Service, index);
                    require(Wire::ready(service));
                    require(Wire::ready(input));
                }
            }
            app Test { actor Service; actor Caller; }
        "#,
        "Caller",
        |model, id, sil| {
            let readers = sil
                .functions
                .iter()
                .enumerate()
                .filter(|(_, f)| f.name.starts_with("gen__dispatch_read_"))
                .map(|(i, _)| i)
                .collect::<Vec<_>>();
            assert_eq!(readers.len(), 2);
            for reader in readers {
                let mut missing = sil.clone();
                missing.functions.remove(reader);
                assert!(check_actor(model, id, &missing).is_err());

                let mut changed = sil.clone();
                changed.functions[reader].name.push_str("_unknown");
                assert!(check_actor(model, id, &changed).is_err());
            }
        },
    );
}

#[test]
fn function_inventory_finds_digest_of_a_ranged_input_snapshot() {
    let source = include_str!("../../../../../../tests/fixtures/emit/observed_input_output_ranges/app.ag")
        .replace("require(remote.inputs.assets[0].amount > 0);", "require(digest(state(remote.inputs.assets[0])).length == 32);");
    fixture(&source, "Observer", |model, id, sil| {
        let mut missing = sil.clone();
        missing.functions.remove(index(sil, "gen__digest_AssetState"));
        assert!(check_actor(model, id, &missing).is_err());
    });
}

#[test]
fn function_inventory_links_digest_calls_and_rejects_unused_valid_helpers() {
    fixture(
        r#"
            state Capsule { int nonce; virtual detail; }
            state Details { int count; }
            state Expanded expands Capsule { detail: Details; }
            fn snapshot(Expanded value) -> Expanded { return value; }
            actor Vault owns Expanded {
                entry verify(Expanded value, byte[32] expected) emits none {
                    require(digest(state(self)) == expected);
                    require(digest(value) == expected);
                    if (value.nonce > 0) {
                        require(digest(snapshot(value)) == expected);
                        require(digest(snapshot(value)).length == 32);
                    }
                }
            }
            app Test { actor Vault; }
        "#,
        "Vault",
        |model, id, sil| {
            let helper = index(sil, "gen__digest_Expanded");
            assert!(!sil.functions.iter().any(|f| f.name == "gen__digest_Details"));
            let printed = format_contract_ast(sil);
            let reparsed = parse_contract_ast(&printed).unwrap();
            check_actor(model, id, &reparsed).unwrap();

            let mut missing = sil.clone();
            missing.functions.remove(helper);
            assert!(check_actor(model, id, &missing).is_err());

            let mut duplicate = sil.clone();
            duplicate.functions.push(sil.functions[helper].clone());
            assert!(check_actor(model, id, &duplicate).is_err());

            let donor = parse_contract_ast(
                r#"
                contract Donor() {
                    function gen__digest_Details(Details gen__digest_Details_value): byte[32] {
                        return blake3(byte[](gen__digest_Details_value.count as byte[8]));
                    }
                }
                "#,
            )
            .unwrap();
            let mut extra = sil.clone();
            extra.functions.push(donor.functions[0].clone());
            helpers::check_actor(model, id, &extra).unwrap();
            assert!(check_actor(model, id, &extra).is_err());

            let mut unused = sil.clone();
            unused.functions[index(sil, "verify")].body.clear();
            assert!(check_actor(model, id, &unused).is_err());

            let mut dangling = sil.clone();
            dangling.fields[0].expr = Expr::call("gen__digest_Missing", vec![Expr::identifier("value")]);
            assert!(check_actor(model, id, &dangling).is_err());
        },
    );
}

#[test]
fn function_inventory_finds_digest_in_a_transition_expansion_operand() {
    fixture(
        r#"
            state Capsule { int nonce; virtual detail; }
            state Details { byte[32] commitment; }
            state Expanded expands Capsule { detail: Details; }
            fn snapshot(Expanded value) -> Expanded { return value; }
            actor Vault owns Expanded {
                entry advance(Expanded value) emits next: Vault {
                    unrestricted(next.value);
                    become next <- Vault(Expanded {
                        nonce: value.nonce + 1,
                        detail: Details { commitment: digest(snapshot(value)) },
                    });
                }
            }
            app Test { actor Vault; }
        "#,
        "Vault",
        |model, id, sil| {
            let mut missing = sil.clone();
            missing.functions.remove(index(sil, "gen__digest_Expanded"));
            assert!(!sil.functions.iter().any(|f| f.name == "gen__digest_Details"));
            assert!(check_actor(model, id, &missing).is_err());
        },
    );
}
