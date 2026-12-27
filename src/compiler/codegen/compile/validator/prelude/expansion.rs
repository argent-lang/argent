use argent_validator::check::prelude::{Expansion, ExpansionWitness, PackedField, PackedType};
use argent_validator::generated_names::{INIT_PREFIX, RESERVED_GENERATED_PREFIX};

use crate::compiler::codegen::sil::hidden_state_expansion_preimage_name;
use crate::compiler::model::{AppCompilationContext, WitnessPlan};
use crate::compiler::naming::to_snake;
use crate::compiler::syntax::node::{DeclId, RootSlot};
use crate::compiler::syntax::{ArrayDim, TypeRef, word};
use crate::error::{ArgentError, Result};

pub(in crate::compiler::codegen::compile::validator) fn source(
    model: &AppCompilationContext<'_>,
    actor: DeclId,
) -> Result<Vec<Expansion>> {
    let state = *model.types.actor_states.get(&actor).ok_or_else(|| ArgentError::new("selected actor has no bound state"))?;
    let state_name = model.source_state_id_by_decl(state)?;
    let Some(expansion) = &model.state_by_source(&state_name)?.expansion else { return Ok(Vec::new()) };
    expansion
        .digests
        .iter()
        .enumerate()
        .map(|(index, digest)| {
            let memory = model.source_state_id_by_decl(model.bound_state_use(state, RootSlot::DigestState(index))?)?;
            let stem = to_snake(&digest.field);
            let fields = model
                .state_by_source(&memory)?
                .fields
                .iter()
                .map(|field| PackedField {
                    local: format!("{RESERVED_GENERATED_PREFIX}{stem}_{}", to_snake(&field.name)).into_bytes(),
                    ty: packed_type(&field.ty),
                })
                .collect();
            Ok(Expansion {
                state: state_name.as_str().as_bytes().to_vec(),
                digest: digest.field.as_bytes().to_vec(),
                initializer: format!("{INIT_PREFIX}{}", digest.field).into_bytes(),
                preimage: format!("{RESERVED_GENERATED_PREFIX}{stem}_{}_preimage", to_snake(memory.as_str())).into_bytes(),
                memory: memory.as_str().as_bytes().to_vec(),
                fields,
            })
        })
        .collect()
}

pub(in crate::compiler::codegen::compile::validator) fn witnesses(plan: &WitnessPlan) -> Vec<ExpansionWitness> {
    plan.state_expansions
        .iter()
        .map(|witness| ExpansionWitness {
            state: witness.state.as_bytes().to_vec(),
            digest: witness.field.as_bytes().to_vec(),
            memory: witness.memory_state.as_bytes().to_vec(),
            preimage: hidden_state_expansion_preimage_name(witness).into_bytes(),
            width: witness.packed_len,
        })
        .collect()
}

fn packed_type(ty: &TypeRef) -> PackedType {
    if ty.is_actor_type() {
        return PackedType::Handle;
    }
    match (ty.name.as_str(), ty.array) {
        ("int", None) => PackedType::Int,
        ("temporal", None) => PackedType::Temporal,
        ("bool", None) => PackedType::Bool,
        ("byte", None) => PackedType::Byte,
        ("byte", Some(ArrayDim::Fixed(len))) => PackedType::FixedBytes(len),
        ("pubkey", None) => PackedType::Pubkey,
        ("sig", None) => PackedType::Sig,
        ("datasig", None) => PackedType::Datasig,
        (word::COVENANT_ID | word::P2SH, None) => PackedType::Handle,
        _ => PackedType::Unsupported,
    }
}
