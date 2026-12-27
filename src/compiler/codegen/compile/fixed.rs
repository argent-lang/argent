//! Validate embedded in-app scripts against the completed artifact, independently
//! of the lowering pass's dependency list.

use std::collections::BTreeMap;

use silverscript_lang::ast::ExprKind;

use super::CompiledActors;
use super::validator::{COV, binding, bytes, preserves};
use crate::artifact::{Artifact, fixed_redeem_script};
use crate::compiler::codegen::sil::{fixed_actor_spk_const_name, fixed_actor_spk_name};
use crate::compiler::model::AppCompilationContext;
use crate::compiler::versioned_p2sh_script;
use crate::error::{ArgentError, Result};

pub(in crate::compiler::codegen) fn check(
    model: &AppCompilationContext<'_>,
    compiled: &CompiledActors<'_>,
    artifact: &Artifact,
) -> Result<()> {
    let targets =
        model.app_actors.iter_with_ids().map(|(id, name)| (fixed_actor_spk_const_name(name), (id, name))).collect::<BTreeMap<_, _>>();
    for (owner, name) in model.app_actors.iter_with_ids() {
        let sil = compiled.contract(owner)?;
        let mut verified = BTreeMap::new();
        // Include constants used only for outputs or dispatch. Imported scripts
        // have distinct names and are outside this app's compilation.
        for constant in &sil.constants {
            let Some(&(id, target)) = targets.get(&constant.name) else { continue };
            let error = || ArgentError::new(format!("fixed script validation failed for `{name}`: invalid constant for `{target}`"));
            let script = artifact.sil_abi.contract(target).and_then(fixed_redeem_script).ok_or_else(error)?;
            let expected = versioned_p2sh_script(script);
            let ty = format!("byte[{}]", expected.len());
            if constant.type_ref.type_name() != ty
                || bytes(&constant.expr) != Some(expected)
                || verified.insert(id, (target, &constant.name, ty)).is_some()
            {
                return Err(error());
            }
        }

        // Derive the required bindings from source handles, including ranges
        // and delegates. Fixed self-consumes use the active input directly.
        let bindings = &model.resolution.bindings(owner).entry_consume_targets;
        for (index, entry) in model.actor_by_decl(owner)?.entries.iter().enumerate() {
            for ordinal in 0..entry.consumes.len() {
                let error = || {
                    ArgentError::new(format!(
                        "fixed script validation failed for `{name}::{}`: invalid binding for consume {ordinal}",
                        entry.name
                    ))
                };
                let peer = *bindings.get(&(index, ordinal)).ok_or_else(error)?;
                if peer == owner || !model.has_empty_physical_layout(peer)? {
                    continue;
                }
                let (target, constant, ty) = verified.get(&peer).ok_or_else(error)?;
                let local = fixed_actor_spk_name(target);
                let function = sil.functions.iter().find(|f| f.entrypoint && f.name == entry.name).ok_or_else(error)?;
                let (position, value) = binding(&function.body, &local, ty).ok_or_else(error)?;
                let (inputs, _) = binding(&function.body, COV, "byte[32]").ok_or_else(error)?;
                let shadows = |name: &str| name == local || name == *constant;
                if position >= inputs
                    || !matches!(&value.kind, ExprKind::Identifier(id) if id == *constant)
                    || sil.params.iter().chain(&function.params).any(|p| shadows(&p.name))
                    || sil.fields.iter().any(|f| shadows(&f.name))
                    || !function.body.iter().all(|s| preserves(s, constant))
                {
                    return Err(error());
                }
            }
        }
    }
    Ok(())
}

#[test]
fn fixed_script_and_local_match_the_completed_peer() {
    use crate::compiler::{loader::SourceSet, model::default_route_planner};
    use silverscript_lang::ast::{Expr, Statement};

    let source = include_str!("../../../../tests/fixtures/runtime/context_fixed_actor_scripts/app.ag");
    let artifact = crate::compile_inline("fixed.ag", source).unwrap();
    let sources = SourceSet::discover_inline("fixed.ag".into(), source.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let mut compiled = CompiledActors::from_model(&model)?;
            check(&model, &compiled, &artifact)?;
            let mut stale = artifact.clone();
            stale.sil_abi.contracts.get_mut("Note").unwrap().compiled.bytecode[0] ^= 1;
            assert!(check(&model, &compiled, &stale).unwrap_err().message.contains("invalid constant"));

            let owner = model.types.names["Controller"];
            let contract = &mut compiled.contracts.get_mut(&owner).unwrap().contract;
            let original = contract.clone();
            let constant = contract.constants.iter_mut().find(|c| c.name == "gen__note_fixed_spk_const").unwrap();
            let mut spk = bytes(&constant.expr).unwrap();
            spk[0] ^= 1;
            constant.expr = Expr::bytes(spk);
            assert!(check(&model, &compiled, &artifact).unwrap_err().message.contains("invalid constant"));

            for name in ["receive", "batch"] {
                let contract = &mut compiled.contracts.get_mut(&owner).unwrap().contract;
                *contract = original.clone();
                let entry = contract.functions.iter_mut().find(|f| f.name == name).unwrap();
                let Statement::VariableDefinition { expr, .. } = &mut entry.body[0] else { panic!("expected local") };
                *expr = Some(Expr::bytes(vec![0; 37]));
                assert!(check(&model, &compiled, &artifact).unwrap_err().message.contains("invalid binding"));
            }
            let contract = &mut compiled.contracts.get_mut(&owner).unwrap().contract;
            *contract = original;
            contract.constants.clear();
            assert!(check(&model, &compiled, &artifact).unwrap_err().message.contains("invalid binding"));
            Ok(())
        })
        .unwrap();
}
