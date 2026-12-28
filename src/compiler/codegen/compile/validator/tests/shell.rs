use super::*;
use crate::artifact::{RuntimeFieldRoleArtifact, TypeArtifact};
use crate::compiler::codegen::compile::CompiledActors;
use crate::compiler::loader::SourceSet;
use crate::compiler::model::default_route_planner;
use silverscript_lang::ast::Expr;

const CAPSULE: &str = include_str!("../../../../../../tests/fixtures/emit/capsule_route_context/app.ag");
const ROUTES: &str = include_str!("../../../../../../examples/route_state_bodies.ag");
const HANDLES: &str = include_str!("../../../../../../tests/fixtures/emit/open_observed_actor_binding/app.ag");
const LABEL: &str = "shell.ag";

#[test]
fn retained_constructor_fields_are_checked_in_order() {
    let sources = SourceSet::discover_inline(LABEL.into(), CAPSULE.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let mut compiled = CompiledActors::from_model(&model)?;
            let id = model.types.names["ReserveAsset"];
            let contract = compiled.contract(id)?.clone();
            check(&model, &compiled)?;

            let mut rejects = |change: fn(&mut ContractAst<'_>)| {
                let mut bad = contract.clone();
                change(&mut bad);
                compiled.contracts.get_mut(&id).unwrap().contract = bad;
                assert!(check(&model, &compiled).is_err());
            };
            rejects(|ast| ast.pragma = None);
            rejects(|ast| ast.pragma.as_mut().unwrap().value = "0.1.0".to_string());
            rejects(|ast| ast.pragma.as_mut().unwrap().name = "other".to_string());
            rejects(|ast| ast.params.swap(0, 1));
            rejects(|ast| ast.fields.swap(0, 1));
            rejects(|ast| ast.fields.pop().map(|_| ()).unwrap());
            rejects(|ast| ast.params.push(ast.params[0].clone()));
            rejects(|ast| ast.params[0].type_ref.array_dims[0] = sil::ArrayDim::Fixed(31));
            rejects(|ast| ast.fields[2].type_ref.base = TypeBase::Temporal);
            rejects(|ast| ast.fields[0].expr = Expr::bytes(vec![0; 32]));
            rejects(|ast| ast.fields[2].expr = ast.fields[5].expr.clone());
            Ok(())
        })
        .unwrap();
}

#[test]
fn shell_program_checks_later_actors_and_preserves_diagnostics() {
    let sources = SourceSet::discover_inline(LABEL.into(), CAPSULE.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let mut compiled = CompiledActors::from_model(&model)?;
            let (id, _) = model.app_actors.iter_with_ids().nth(1).unwrap();
            check(&model, &compiled)?;

            compiled.contracts.get_mut(&id).unwrap().contract.name = "Renamed".into();
            assert!(matches!(
                shell::program(&Reader, &model, &compiled),
                Err(shell::ProgramError::Actor(actor, shell::Error::ContractName)) if actor == id
            ));
            assert_eq!(
                check(&model, &compiled).unwrap_err().to_string(),
                "translation validation failed for actor `Renamed` shell: ContractName"
            );

            assert!(compiled.contracts.remove(&id).is_some());
            let missing = compiled.contract(id).unwrap_err();
            assert_eq!(check(&model, &compiled).unwrap_err().to_string(), missing.to_string());
            Ok(())
        })
        .unwrap();
}

#[test]
fn physical_plan_cannot_supply_its_own_schema_or_generated_roles() {
    let sources = SourceSet::discover_inline(LABEL.into(), CAPSULE.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let compiled = CompiledActors::from_model(&model)?;
            let id = model.types.names["ReserveAsset"];
            let retained = compiled.contract(id)?;
            let contract = contract(retained);
            let source = source(&model, id)?;
            let mut plan = state_layout(&model, id)?;
            let physical = model.state_lowering_by_id(id)?.active().physical();
            let mut physical = physical_fields(&model, physical)?;
            assert_eq!(shell::check(&source, &plan, &physical, &contract), Ok(()));

            physical[0].packed_len = 31;
            assert_eq!(shell::check(&source, &plan, &physical, &contract), Err(shell::Error::PhysicalField(0)));
            physical[0].packed_len = 32;

            let FieldId::Generated(GeneratedId::Template(actor)) = &mut physical[0].id else { panic!("expected direct template") };
            actor.resolved = b"WalletAsset".to_vec();
            assert_eq!(shell::check(&source, &plan, &physical, &contract), Err(shell::Error::PhysicalField(0)));

            let FieldId::Generated(GeneratedId::Template(actor)) = &mut physical[0].id else { unreachable!() };
            actor.resolved = b"ReserveAsset".to_vec();
            assert_eq!(shell::check(&source, &plan, &physical, &contract), Ok(()));

            let SourceRelation::Expanded(fields) = &mut plan.source_relation else { panic!("expected expanded state") };
            let Lowering::Digest { memory, .. } = &mut fields[2] else { panic!("expected digest binding") };
            memory.clear();
            assert_eq!(shell::check(&source, &plan, &physical, &contract), Err(shell::Error::StateLayout));
            Ok(())
        })
        .unwrap();
}

#[test]
fn artifact_shell_matches_flags_types_and_hidden_state() {
    let valid = crate::compile_inline(LABEL, CAPSULE).unwrap();
    let sources = SourceSet::discover_inline(LABEL.into(), CAPSULE.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            check_artifact(&model, &valid)?;
            let rejects = |change: fn(&mut crate::artifact::Artifact), error: &str| {
                let mut bad = valid.clone();
                change(&mut bad);
                let diagnostic = check_artifact(&model, &bad).unwrap_err();
                assert!(diagnostic.to_string().contains(error), "{diagnostic}");
            };
            rejects(
                |artifact| {
                    artifact.argent.states.get_mut("ReserveAssetState").unwrap().fields[2].virtual_slot = false;
                },
                "ArtifactSchema",
            );
            rejects(
                |artifact| {
                    artifact.argent.states.get_mut("AssetCapsule").unwrap().fields[1].source_type = None;
                },
                "ArtifactSchema",
            );
            rejects(
                |artifact| {
                    artifact.argent.state_expansions.get_mut("ReserveAssetState").unwrap().digests[0].state =
                        "WrongMemory".to_string();
                },
                "ArtifactSchema",
            );
            rejects(
                |artifact| {
                    artifact.sil_abi.contracts.get_mut("ReserveAsset").unwrap().runtime_state.fields.swap(0, 1);
                },
                "ArtifactRuntime",
            );
            rejects(
                |artifact| {
                    artifact.sil_abi.contracts.get_mut("ReserveAsset").unwrap().runtime_state.fields[0].ty =
                        TypeArtifact::FixedArray { item: Box::new(TypeArtifact::Byte), len: 32 };
                },
                "ArtifactRuntime",
            );
            rejects(
                |artifact| {
                    artifact.argent.template_plan.runtime_states.get_mut("ReserveAsset").unwrap().field_roles[0].role =
                        RuntimeFieldRoleArtifact::Template { contract: "WalletAsset".to_string() };
                },
                "ArtifactRuntime",
            );
            rejects(
                |artifact| {
                    let receipt =
                        artifact.argent.template_plan.templates.values_mut().find(|receipt| receipt.actor == "ReserveAsset").unwrap();
                    receipt.actor_type_handle.context_fields.reverse();
                },
                "ArtifactRuntime",
            );
            Ok(())
        })
        .unwrap();
}

#[test]
fn state_shell_supports_families_handles_and_implicit_empty_state() {
    let routed = crate::compile_inline(LABEL, ROUTES).unwrap();
    assert!(
        routed
            .argent
            .template_plan
            .runtime_states
            .values()
            .flat_map(|plan| &plan.field_roles)
            .any(|field| { matches!(field.role, RuntimeFieldRoleArtifact::TemplateTable { .. }) })
    );
    assert!(
        routed
            .argent
            .template_plan
            .runtime_states
            .values()
            .flat_map(|plan| &plan.field_roles)
            .any(|field| { matches!(field.role, RuntimeFieldRoleArtifact::TemplateDigest { .. }) })
    );
    crate::compile_inline(LABEL, HANDLES).unwrap();
    crate::compile_inline(LABEL, "actor Stateless { entry run() emits none { require(true); } }").unwrap();
}
