use silverscript_lang::ast::{ArrayDim, FunctionAttributeAst, TypeBase, TypeRef};

use super::{AppCompilationContext, CompiledActors, FunctionAst, SourceSet, default_route_planner};
use crate::artifact::TypeArtifact;
use crate::compiler::codegen::compile::validator::signature::check_entry;

const TYPES: &str = r#"
    state Owned { int counter; }
    state Foreign { int count; }
    actor enum Mode { Vault; Peer; }
    actor Vault owns Owned {
        entry inspect(
            int count, temporal delay, bool enabled, string label, pubkey key, sig proof, datasig approval,
            byte tag, byte[] content, byte[4] id, int[3] weights, cov_id[] covenants, p2sh[2] scripts,
            actor_type<Owned> actor_ref, Mode[] modes, Owned[2] owned, Foreign[] foreign
        ) emits none {}
        entry clear() emits none {}
    }
    actor Peer owns Owned { entry inspect() emits none {} }
    app Test { actor Vault; actor Peer; }
"#;

#[test]
fn signature_preserves_full_authored_types_and_entry_order() {
    let artifact = crate::compile_inline("types.ag", TYPES).unwrap();
    let sources = SourceSet::discover_inline("types.ag".into(), TYPES.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            CompiledActors::check_artifact_signatures(&model, &artifact)?;
            let (_, entry) = model.entries_in_app_order().next().unwrap();
            let mut compiled = CompiledActors::from_model(&model)?;
            let target = compiled.contract(entry.id.actor)?.functions.iter().find(|f| f.name == "inspect").unwrap();
            let accepts = |target: &FunctionAst<'_>| check_entry(&model, entry.id, entry.source(), target);
            assert!(accepts(target));
            let rejects = |change: fn(&mut FunctionAst<'_>)| {
                let mut changed = target.clone();
                change(&mut changed);
                assert!(!accepts(&changed), "{changed:?}");
            };
            rejects(|f| f.entrypoint = false);
            rejects(|f| f.name.push('_'));
            rejects(|f| {
                f.attributes.push(FunctionAttributeAst {
                    path: vec!["example".to_owned()],
                    args: Vec::new(),
                    span: Default::default(),
                    path_spans: Vec::new(),
                })
            });
            rejects(|f| f.return_types.push(TypeRef { base: TypeBase::Bool, array_dims: Vec::new() }));
            rejects(|f| f.returns_tuple = true);
            rejects(|f| f.params[1].type_ref.base = TypeBase::Int);
            rejects(|f| f.params[3].name.push('_'));
            rejects(|f| f.params.swap(4, 5));
            rejects(|f| f.params[8].type_ref.array_dims[0] = ArrayDim::Inferred);
            rejects(|f| f.params[9].type_ref.array_dims[0] = ArrayDim::Constant("WIDTH".to_owned()));
            rejects(|f| f.params[10].type_ref.array_dims.push(ArrayDim::Fixed(2)));
            rejects(|f| f.params[11].type_ref.array_dims.swap(0, 1));
            rejects(|f| f.params[12].type_ref.array_dims[1] = ArrayDim::Fixed(3));
            rejects(|f| f.params[13].type_ref.array_dims[0] = ArrayDim::Dynamic);
            rejects(|f| f.params[14].type_ref.base = TypeBase::Byte);
            rejects(|f| f.params[15].type_ref.base = TypeBase::Custom("Owned".to_owned()));
            rejects(|f| f.params[16].type_ref.base = TypeBase::Custom("State".to_owned()));
            rejects(|f| {
                f.params.pop();
            });
            rejects(|f| f.params.push(f.params[0].clone()));

            let contract = &mut compiled.contracts.get_mut(&entry.id.actor).unwrap().contract;
            let inspect = contract.functions.iter().position(|f| f.name == "inspect").unwrap();
            let clear = contract.functions.iter().position(|f| f.name == "clear").unwrap();
            contract.functions.swap(inspect, clear);
            let error = super::super::check(&model, &compiled).unwrap_err().to_string();
            assert!(error.contains("Sil entry signature"), "{error}");
            Ok(())
        })
        .unwrap();
}

const WITNESSES: &str = include_str!("../../../../../../tests/fixtures/runtime/context_open_ranges/app.ag");

#[test]
fn signature_accounts_for_each_hidden_slot() {
    let sources = SourceSet::discover_inline("witnesses.ag".into(), WITNESSES.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let compiled = CompiledActors::from_model(&model)?;
            let mut witnesses = 0;
            for (_, entry) in model.entries_in_app_order() {
                let contract = compiled.contract(entry.id.actor)?;
                let target = contract.functions.iter().find(|f| f.name == entry.source().name && f.entrypoint).unwrap();
                let accepts = |target: &FunctionAst<'_>| check_entry(&model, entry.id, entry.source(), target);
                assert!(accepts(target));
                for index in entry.source().params.len()..target.params.len() {
                    witnesses += 1;
                    let mut renamed = target.clone();
                    renamed.params[index].name.push('_');
                    assert!(!accepts(&renamed));
                    let mut mistyped = target.clone();
                    mistyped.params[index].type_ref = TypeRef { base: TypeBase::Bool, array_dims: Vec::new() };
                    assert!(!accepts(&mistyped));
                    let mut omitted = target.clone();
                    omitted.params.remove(index);
                    assert!(!accepts(&omitted));
                    if index + 1 < target.params.len() {
                        let mut moved = target.clone();
                        moved.params.swap(index, index + 1);
                        assert!(!accepts(&moved));
                    }
                }
            }
            assert!(witnesses > 0);
            Ok(())
        })
        .unwrap();
}

#[test]
fn signature_checks_bus_roles_and_artifact_types() {
    let source = r#"
        interface Fee { fn quote(int amount) -> int; fn total(int amount) -> int; }
        actor Service implements Fee {
            entry settle(int check) emits none { serve Fee::quote as |amount| => amount + check; }
            entry sum(int check) emits none { serve Fee::total as |amount| => amount + check; }
            entry admin(int check) emits none {}
        }
        app Test { actor Service; }
    "#;
    let artifact = crate::compile_inline("service.ag", source).unwrap();
    let sources = SourceSet::discover_inline("service.ag".into(), source.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            CompiledActors::check_artifact_signatures(&model, &artifact)?;
            let compiled = CompiledActors::from_model(&model)?;
            let contract = compiled.contract(model.types.names["Service"])?;
            let settle = contract.functions.iter().find(|f| f.name == "settle").unwrap();
            let sum = contract.functions.iter().find(|f| f.name == "sum").unwrap();
            let admin = contract.functions.iter().find(|f| f.name == "admin").unwrap();
            let (_, entry) = model.entries_in_app_order().next().unwrap();
            for wrong_bus in [&sum.params[0], &admin.params[0]] {
                let mut changed = settle.clone();
                changed.params[0] = wrong_bus.clone();
                assert!(!check_entry(&model, entry.id, entry.source(), &changed));
            }
            let mut changed = artifact.clone();
            let abi = changed.sil_abi.contracts.get_mut("Service").unwrap().entries.get_mut("settle").unwrap();
            abi.params[1].ty = TypeArtifact::Bool;
            assert!(CompiledActors::check_artifact_signatures(&model, &changed).is_err());
            let mut changed = artifact.clone();
            let projected = changed.argent.actors.get_mut("Service").unwrap().entries.get_mut("settle").unwrap();
            projected.dispatch_bus = Some(argent_artifact::dispatch::DispatchBus::Empty);
            assert!(CompiledActors::check_artifact_signatures(&model, &changed).is_err());
            Ok(())
        })
        .unwrap();
}

#[test]
fn signature_checks_the_artifact_hidden_suffix_and_metadata() {
    let artifact = crate::compile_inline("witnesses.ag", WITNESSES).unwrap();
    let sources = SourceSet::discover_inline("witnesses.ag".into(), WITNESSES.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            CompiledActors::check_artifact_signatures(&model, &artifact)?;
            let mut changed = artifact.clone();
            let projected = changed.argent.actors.get_mut("Observer").unwrap().entries.get_mut("launch").unwrap();
            let hidden = projected.hidden_params.first_mut().unwrap();
            hidden.name.push('_');
            assert!(CompiledActors::check_artifact_signatures(&model, &changed).is_err());
            let mut changed = artifact.clone();
            let abi = changed.sil_abi.contracts.get_mut("Observer").unwrap().entries.get_mut("launch").unwrap();
            abi.params.pop().unwrap();
            assert!(CompiledActors::check_artifact_signatures(&model, &changed).is_err());
            Ok(())
        })
        .unwrap();
}
