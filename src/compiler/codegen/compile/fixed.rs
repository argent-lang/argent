//! Borrow resolver, layout, and bytecode facts for fixed script validation.

use argent_validator::check::fixed::{self, ArtifactContract, Products};
use silverscript_lang::ast::ContractAst;

use super::CompiledActors;
use super::validator::reader::Reader;
use crate::artifact::Artifact;

use crate::compiler::model::AppCompilationContext;
use crate::compiler::syntax::node::DeclId;
use crate::compiler::versioned_p2sh_script;
use crate::error::{ArgentError, Result};

struct Emitted<'a, 'i> {
    compiled: &'a CompiledActors<'i>,
    artifact: &'a Artifact,
}

impl<'i> Products<Reader<'i>, DeclId, ArgentError> for Emitted<'_, 'i> {
    fn contract(&self, actor: DeclId) -> Result<&ContractAst<'i>> {
        self.compiled.contract(actor)
    }

    fn artifact_contract(&self, name: &str) -> Option<ArtifactContract<'_>> {
        let contract = self.artifact.sil_abi.contract(name)?;
        Some(ArtifactContract {
            bytecode: &contract.compiled.bytecode,
            runtime_fields: contract.runtime_state.fields.len(),
            state_span_len: contract.compiled.state_span.len,
        })
    }

    fn versioned_p2sh(&self, bytecode: &[u8]) -> Vec<u8> {
        versioned_p2sh_script(bytecode)
    }
}

pub(in crate::compiler::codegen) fn check(
    model: &AppCompilationContext<'_>,
    compiled: &CompiledActors<'_>,
    artifact: &Artifact,
) -> Result<()> {
    fixed::check(&Reader::default(), model, &Emitted { compiled, artifact }).map_err(|error| match error {
        fixed::Error::Lookup(error) => error,
        fixed::Error::MissingDeclaration => ArgentError::new("fixed script validation failed: missing declaration"),
        fixed::Error::Constant { owner, target } => {
            ArgentError::new(format!("fixed script validation failed for `{owner}`: invalid constant for `{target}`"))
        }
        fixed::Error::Binding { owner, entry, consume } => ArgentError::new(format!(
            "fixed script validation failed for `{owner}::{}`: invalid binding for consume {consume}",
            String::from_utf8_lossy(entry)
        )),
    })
}

#[test]
fn fixed_script_and_local_match_the_completed_peer() {
    use crate::compiler::{loader::SourceSet, model::default_route_planner};
    use argent_validator::ast::bytes;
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
            let mut spk = bytes(&Reader::default(), &constant.expr).unwrap();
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
