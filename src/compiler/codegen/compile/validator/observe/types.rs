//! State-cache element type spellings from the resolved source types.

use crate::compiler::codegen::sil::render_sil_state_type;
use crate::compiler::model::{AppCompilationContext, FixedArrayLength, ResolvedTypeBase, SourceFieldId, StateValueShape};
use crate::compiler::syntax::node::DeclId;
use crate::compiler::syntax::{ArrayDim, word};
use crate::error::{ArgentError, Result};

pub(super) fn field(model: &AppCompilationContext<'_>, actor: DeclId, field: &SourceFieldId) -> Result<Vec<u8>> {
    if let Some(value) = model.actor_value_plan_by_id(actor)?.field_values.get(field) {
        let lowering = model.state_lowering_by_id(actor)?;
        let representation = lowering
            .source_representation(value.source())
            .ok_or_else(|| ArgentError::new("observed range field has no authored type spelling"))?;
        let ty = render_sil_state_type(representation.sil_type())?;
        let name = match value.shape() {
            StateValueShape::Scalar => ty,
            StateValueShape::FixedArray(FixedArrayLength::Known(len)) => format!("{ty}[{len}]"),
            StateValueShape::FixedArray(FixedArrayLength::Unresolved) => format!("{ty}[_]"),
            StateValueShape::DynamicArray => format!("{ty}[]"),
        };
        return Ok(name.into_bytes());
    }

    let storage = model.storage_source_id(field.state());
    let (index, source) = model
        .state_by_source(storage)?
        .fields
        .iter()
        .enumerate()
        .find(|(_, candidate)| candidate.name == field.field())
        .ok_or_else(|| ArgentError::new("observed range field has no source declaration"))?;
    let resolved = model.state_decl_id_by_source(storage).and_then(|id| model.types.state_fields.get(&(id, index)));
    let mut name = if source.ty.is_actor_type() || matches!(source.ty.name.as_str(), word::COVENANT_ID | word::P2SH) {
        "byte[32]".to_owned()
    } else if resolved.is_some_and(|ty| matches!(ty.base, ResolvedTypeBase::ActorEnum(_))) {
        "int".to_owned()
    } else {
        source.ty.name.clone()
    };
    match source.ty.array {
        None => {}
        Some(ArrayDim::Dynamic) => name.push_str("[]"),
        Some(ArrayDim::Fixed(len)) => name.push_str(&format!("[{len}]")),
    }
    Ok(name.into_bytes())
}
