//! Read the concrete Sil backend products and the published artifact rows.

use std::collections::BTreeMap;

use argent_validator::check::{
    backend::{self, Compiled, Counts, Embedded, Products, Receipt},
    frames::CompiledFrame,
};
use kaspa_txscript::script_builder::ScriptBuilder;
use silverscript_lang::{
    ast::Expr,
    compiler::{CompiledContract, CompiledStateLayout},
};

use crate::artifact::Artifact;
use crate::compiler::codegen::{artifact::ContextRequest, compile::BaseScripts, sil::hidden_actor_suffix};
use crate::compiler::model::{AppCompilationContext, PhysicalFieldId};
use crate::compiler::syntax::node::DeclId;
use crate::error::{ArgentError, Result};

use super::{Reader, diagnostic};

pub(in crate::compiler::codegen) fn check(
    model: &AppCompilationContext<'_>,
    bases: &BaseScripts,
    requests: &BTreeMap<DeclId, ContextRequest>,
    contexts: &BTreeMap<DeclId, CompiledContract<'_>>,
    artifact: &Artifact,
) -> Result<()> {
    let products = Build { model, bases, requests, contexts, artifact };
    backend::check(&Reader::default(), model, &products).map_err(|error| diagnostic(model, error))
}

struct Build<'a, 'm, 'c> {
    model: &'a AppCompilationContext<'m>,
    bases: &'a BaseScripts,
    requests: &'a BTreeMap<DeclId, ContextRequest>,
    contexts: &'a BTreeMap<DeclId, CompiledContract<'c>>,
    artifact: &'a Artifact,
}

impl Products<DeclId, ArgentError, Expr<'static>> for Build<'_, '_, '_> {
    fn counts(&self) -> Counts {
        Counts {
            bases: self.bases.len(),
            contexts: self.contexts.len(),
            requests: self.requests.len(),
            actors: self.artifact.argent.actors.len(),
            contracts: self.artifact.sil_abi.contracts.len(),
            receipts: self.artifact.argent.template_plan.templates.len(),
        }
    }

    fn base(&self, id: DeclId) -> Option<Compiled<'_>> {
        let base = self.bases.get(&id)?;
        Some(compiled(&base.name, &base.bytecode, base.layout))
    }

    fn context(&self, id: DeclId) -> Option<Compiled<'_>> {
        let context = self.contexts.get(&id)?;
        Some(compiled(&context.contract_name, &context.bytecode, context.state_layout))
    }

    fn context_arg(&self, id: DeclId, index: usize) -> Option<&Expr<'static>> {
        self.requests.get(&id)?.args.get(index)
    }

    fn physical_field_is_generated(&self, id: DeclId, index: usize) -> Result<Option<bool>> {
        let fields = self.model.state_lowering_by_id(id)?.active().physical().fields();
        Ok(fields.get(index).map(|field| matches!(field.id(), PhysicalFieldId::Generated(_))))
    }

    fn actor_contract(&self, name: &str) -> Option<&[u8]> {
        Some(self.artifact.argent.actors.get(name)?.abi.contract.as_bytes())
    }

    fn contract(&self, name: &str) -> Option<Embedded<'_>> {
        let contract = self.artifact.sil_abi.contract(name)?;
        let product = &contract.compiled;
        Some(Embedded {
            source_path: contract.source_path.as_bytes(),
            frame: CompiledFrame { bytecode: &product.bytecode, offset: product.state_span.offset, len: product.state_span.len },
            template_hash: product.template_hash,
        })
    }

    fn receipt(&self, name: &str) -> Option<Receipt<'_>> {
        let receipt = self.artifact.argent.template_plan.templates.get(&format!("template/{}", hidden_actor_suffix(name)))?;
        let handle = &receipt.actor_type_handle;
        Some(Receipt {
            actor: receipt.actor.as_bytes(),
            contract: receipt.contract.as_bytes(),
            sil_template_hash: receipt.sil_template_hash,
            context_fields: handle.context_fields.len(),
            prefix: &handle.template.prefix,
            suffix: &handle.template.suffix,
            hash: handle.template.hash,
        })
    }

    fn name_bytes<'a>(&self, name: &'a str) -> &'a [u8] {
        name.as_bytes()
    }

    fn data_push(&self, payload: &[u8]) -> Option<Vec<u8>> {
        let mut builder = ScriptBuilder::new();
        builder.add_data_with_push_opcode(payload).ok()?;
        Some(builder.drain())
    }

    fn template_hash(&self, prefix: &[u8], suffix: &[u8]) -> [u8; 32] {
        silverscript_lang::template::template_hash(prefix, suffix)
    }
}

fn compiled<'a>(name: &'a str, bytecode: &'a [u8], layout: CompiledStateLayout) -> Compiled<'a> {
    Compiled { name: name.as_bytes(), frame: CompiledFrame { bytecode, offset: layout.start, len: layout.len } }
}
