use super::{AppCompilationContext, CompiledActors, ContractAst, FunctionAst, PathBuf, Reader, SourceSet, default_route_planner};
use crate::compiler::codegen::compile::validator::helpers::check_actor;
use crate::compiler::syntax::EmitSpec;
use crate::compiler::syntax::node::DeclId;
use argent_validator::check::helpers::{RANGE_INDEX, digest_name, needs_range};
use silverscript_lang::ast::{ArrayDim, BinaryOp, Expr, ExprKind, Statement, TypeBase, parse_contract_ast};

fn fixture(source: &str, actor: &str, apply: impl Fn(&AppCompilationContext<'_>, DeclId, &ContractAst<'_>)) {
    let sources = SourceSet::discover_inline(PathBuf::from("helpers.ag"), source.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let compiled = CompiledActors::from_model(&model)?;
            let (id, _) = model.app_actors.iter_with_ids().find(|(_, name)| *name == actor).unwrap();
            apply(&model, id, compiled.contract(id)?);
            Ok(())
        })
        .unwrap();
}

fn helper_index(contract: &ContractAst<'_>, name: &[u8]) -> usize {
    contract.functions.iter().position(|f| f.name.as_bytes() == name).unwrap()
}

#[test]
fn range_helper_must_have_the_exact_signature_and_body() {
    fixture(include_str!("../../../../../../tests/fixtures/emit/entry_range_outputs/app.ag"), "Batch", |model, id, sil| {
        check_actor(model, id, sil).unwrap();
        let index = helper_index(sil, RANGE_INDEX);
        let reject = |mutate: fn(&mut FunctionAst<'_>)| {
            let mut changed = sil.clone();
            mutate(&mut changed.functions[index]);
            assert!(check_actor(model, id, &changed).is_err());
        };
        reject(|f| f.entrypoint = true);
        reject(|f| f.params.swap(0, 1));
        reject(|f| f.params[0].type_ref.base = TypeBase::Bool);
        reject(|f| f.returns_tuple = true);
        reject(|f| f.return_types[0].base = TypeBase::Bool);
        reject(|f| f.return_types.push(f.return_types[0].clone()));
        reject(|f| {
            f.body.remove(0);
        });
        reject(|f| f.body.swap(0, 1));
        reject(|f| {
            let Statement::Require { message, .. } = &mut f.body[0] else { panic!() };
            *message = Some("changed".to_owned());
        });
        reject(|f| {
            let Statement::Require { expr, .. } = &mut f.body[1] else { panic!() };
            let ExprKind::Binary { op, .. } = &mut expr.kind else { panic!() };
            *op = BinaryOp::Le;
        });
        reject(|f| {
            let Statement::Require { expr, .. } = &mut f.body[0] else { panic!() };
            let ExprKind::Binary { right, .. } = &mut expr.kind else { panic!() };
            **right = Expr::int(-1);
        });
        reject(|f| {
            let Statement::Return { exprs, .. } = &mut f.body[2] else { panic!() };
            exprs[0] = Expr::identifier("gen__range_count");
        });
        let mut changed = sil.clone();
        changed.functions.push(changed.functions[index].clone());
        assert!(check_actor(model, id, &changed).is_err());
    });
}

#[test]
fn range_helper_presence_follows_the_actor_clauses() {
    for (source, actor) in [
        (include_str!("../../../../../../tests/fixtures/emit/entry_range_inputs_outputs/app.ag"), "Batch"),
        (include_str!("../../../../../../tests/fixtures/emit/entry_range_outputs/app.ag"), "Batch"),
        (include_str!("../../../../../../tests/fixtures/emit/observed_input_output_ranges/app.ag"), "Observer"),
        (include_str!("../../../../../../tests/fixtures/emit/spawn_ranges/app.ag"), "Launcher"),
    ] {
        fixture(source, actor, |model, id, sil| {
            let mut changed = sil.clone();
            changed.functions.remove(helper_index(sil, RANGE_INDEX));
            assert!(check_actor(model, id, &changed).is_err(), "missing helper accepted for {actor}");
        });
    }

    let helper = r#"
        contract Test() {
            function gen__checked_range_index(int gen__range_index, int gen__range_count) : int {
                require(gen__range_index >= 0);
                require(gen__range_index < gen__range_count);
                return gen__range_index;
            }
        }
    "#;
    let supplied = parse_contract_ast(helper).unwrap();
    fixture("actor Test { entry done() emits none {} } app NoRange { actor Test; }", "Test", |model, id, sil| {
        check_actor(model, id, sil).unwrap();
        assert!(check_actor(model, id, &supplied).is_err());
    });
}

#[test]
fn input_and_observed_sections_independently_require_the_range_helper() {
    fixture(include_str!("../../../../../../tests/fixtures/emit/entry_range_inputs_outputs/app.ag"), "Batch", |model, id, _| {
        let mut entries = model.actor_by_decl(id).unwrap().entries.clone();
        for entry in &mut entries {
            entry.emits = EmitSpec::None;
        }
        assert!(needs_range(&Reader::default(), &entries));
        for entry in &mut entries {
            entry.consumes.clear();
        }
        assert!(!needs_range(&Reader::default(), &entries));
    });

    fixture(include_str!("../../../../../../tests/fixtures/emit/observed_input_output_ranges/app.ag"), "Observer", |model, id, _| {
        let mut inputs = model.actor_by_decl(id).unwrap().entries.clone();
        let mut outputs = inputs.clone();
        for entry in &mut inputs {
            for observe in &mut entry.observes {
                observe.outputs.clear();
            }
        }
        for entry in &mut outputs {
            for observe in &mut entry.observes {
                observe.inputs.clear();
            }
        }
        assert!(needs_range(&Reader::default(), &inputs));
        assert!(needs_range(&Reader::default(), &outputs));
    });
}

#[test]
fn digest_helper_exactly_packs_storage_in_declaration_order() {
    let source = r#"
        state Capsule { int nonce; virtual detail; bool locked; temporal expiry; byte[2] tag; }
        state Details { int count; }
        state Expanded expands Capsule { detail: Details; }

        fn snapshot(Expanded value) -> Expanded { return value; }

        actor Vault owns Expanded {
            entry verify(Expanded value, byte[32] expected) emits none {
                require(digest(snapshot(value)) == expected);
            }
        }
        app Test { actor Vault; }
    "#;
    fixture(source, "Vault", |model, id, sil| {
        check_actor(model, id, sil).unwrap();
        let index = helper_index(sil, b"gen__digest_Expanded");
        assert_eq!(sil.functions.iter().filter(|f| digest_name(f.name.as_bytes())).count(), 1);
        let reject = |mutate: fn(&mut FunctionAst<'_>)| {
            let mut changed = sil.clone();
            mutate(&mut changed.functions[index]);
            assert!(check_actor(model, id, &changed).is_err());
        };
        reject(|f| f.name = "gen__digest_Unknown".to_owned());
        reject(|f| f.params[0].name.push('_'));
        reject(|f| f.params[0].type_ref.base = TypeBase::Custom("Details".to_owned()));
        reject(|f| f.return_types[0].array_dims = vec![ArrayDim::Fixed(31)]);
        reject(|f| f.body.push(f.body[0].clone()));
        reject(|f| {
            let Statement::Return { exprs, .. } = &mut f.body[0] else { panic!() };
            let ExprKind::Call { args, .. } = &mut exprs[0].kind else { panic!() };
            let ExprKind::Call { args, .. } = &mut args[0].kind else { panic!() };
            let ExprKind::Binary { left, right, .. } = &mut args[0].kind else { panic!() };
            std::mem::swap(left, right);
        });

        let formatted = silverscript_lang::ast::format_contract_ast(sil);
        check_actor(model, id, &parse_contract_ast(&formatted).unwrap()).unwrap();
        for (from, to) in [
            ("blake3(\n", "sha256(\n"),
            ("gen__digest_Expanded_value.detail.count", "gen__digest_Expanded_value.count"),
            ("gen__digest_Expanded_value.nonce", "gen__digest_Expanded_value.tag"),
            ("gen__digest_Expanded_value.locked as int as byte[1]", "byte[](gen__digest_Expanded_value.locked)"),
            ("int(gen__digest_Expanded_value.expiry)", "gen__digest_Expanded_value.expiry"),
        ] {
            let changed = formatted.replacen(from, to, 1);
            assert_ne!(formatted, changed, "mutation missed {from}");
            let contract = parse_contract_ast(&changed).unwrap();
            assert!(check_actor(model, id, &contract).is_err(), "digest accepted mutation {from} -> {to}");
        }

        let mut changed = sil.clone();
        changed.functions.push(changed.functions[index].clone());
        assert!(check_actor(model, id, &changed).is_err());
    });
}

#[test]
fn digest_helper_for_empty_state_requires_explicit_empty_bytes() {
    let source = r#"
        state Empty {}
        fn unchanged(Empty value) -> Empty { return value; }
        actor Owner owns Empty {
            entry check(Empty value, byte[32] expected) emits none {
                require(digest(unchanged(value)) == expected);
            }
        }
        app Test { actor Owner; }
    "#;
    fixture(source, "Owner", |model, id, sil| {
        check_actor(model, id, sil).unwrap();
        let index = helper_index(sil, b"gen__digest_Empty");
        let mut changed = sil.clone();
        let Statement::Return { exprs, .. } = &mut changed.functions[index].body[0] else { panic!() };
        let ExprKind::Call { args, .. } = &mut exprs[0].kind else { panic!() };
        let ExprKind::Call { args, .. } = &mut args[0].kind else { panic!() };
        args[0] = Expr::bytes(vec![0]);
        assert!(check_actor(model, id, &changed).is_err());
    });
}
