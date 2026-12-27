//! Read source declarations, resolved witness roles and Sil signature nodes.

use argent_artifact::dispatch::{BUS_PARAMETER, bus_parameter_name};
use argent_validator::check::signature::{
    self, ArtifactHeader, AuthoredBase, AuthoredParam, Base, Header, Param, Shape, Signature, Type, Witness, WitnessKind,
};
use silverscript_lang::ast::{self as sil, FunctionAst};

use super::{AppCompilationContext, CompiledActors, DeclId};
use crate::artifact::{Artifact, TypeArtifact};
use crate::compiler::codegen::sil::witness_role_name;
use crate::compiler::model::{
    ObservedActorSide, ResolvedTypeBase, StaticActorId, TemplateWitnessForm, WitnessComponent, WitnessPlan, WitnessRole,
};
use crate::compiler::syntax::node::EntryId;
use crate::compiler::syntax::{ArrayDim, EntryDecl, ParamDecl, word};
use crate::error::{ArgentError, Result};

fn authored_param(model: &AppCompilationContext<'_>, id: EntryId, index: usize, param: &ParamDecl) -> Option<AuthoredParam> {
    let resolved = model.types.entry_params.get(&(id.actor, id.index, index))?;
    let base = match &resolved.base {
        ResolvedTypeBase::Builtin(name) => match name.as_str() {
            word::COVENANT_ID => AuthoredBase::CovenantId,
            word::P2SH => AuthoredBase::P2sh,
            "int" => AuthoredBase::Scalar(Base::Int),
            "temporal" => AuthoredBase::Scalar(Base::Temporal),
            "bool" => AuthoredBase::Scalar(Base::Bool),
            "string" => AuthoredBase::Scalar(Base::Text),
            "pubkey" => AuthoredBase::Scalar(Base::Pubkey),
            "sig" => AuthoredBase::Scalar(Base::Sig),
            "datasig" => AuthoredBase::Scalar(Base::Datasig),
            "byte" => AuthoredBase::Scalar(Base::Byte),
            "bytes" | "State" => AuthoredBase::Scalar(Base::Named(name.as_bytes().to_vec())),
            _ => return None,
        },
        ResolvedTypeBase::Actor(_) => AuthoredBase::Scalar(Base::Named(param.ty.name.as_bytes().to_vec())),
        ResolvedTypeBase::ActorEnum(_) => AuthoredBase::ActorEnum,
        ResolvedTypeBase::ActorHandle(_) => AuthoredBase::ActorHandle,
        ResolvedTypeBase::State(decl) => {
            let source = model.source_state_id_by_decl(*decl).ok()?;
            let layout = model.state_lowering_by_id(id.actor).ok()?;
            let active = layout.target_for_actor(&StaticActorId::InApp(id.actor))?;
            let representation = layout.source_representation(&source)?;
            AuthoredBase::State {
                name: source.as_str().as_bytes().to_vec(),
                owned: active.source() == &source,
                storage_identity: representation.source_to_storage().is_identity(),
                physical_identity: active.storage_to_physical().is_identity(),
            }
        }
    };
    let shape = match param.ty.array {
        None => Shape::Scalar,
        Some(ArrayDim::Dynamic) => Shape::Dynamic,
        Some(ArrayDim::Fixed(size)) => Shape::Fixed(size),
    };
    Some(AuthoredParam { name: param.name.as_bytes().to_vec(), base, shape })
}

fn witness(plan: &WitnessPlan, role: WitnessRole) -> Option<Witness> {
    let kind = match role {
        WitnessRole::Template { index, component } if component != WitnessComponent::TemplateHash => {
            WitnessKind::Template { length: plan.templates.get(index)?.form == TemplateWitnessForm::Len }
        }
        WitnessRole::RouteFamily { index } => WitnessKind::RouteFamily(plan.families.get(index)?.byte_len),
        WitnessRole::Selector { index, component } if component != WitnessComponent::TemplateHash => {
            plan.selectors.get(index)?;
            WitnessKind::Selector
        }
        WitnessRole::Observed { index, component } => {
            let spec = plan.observed_actors.get(index)?;
            match (spec.side, component) {
                (ObservedActorSide::Input, WitnessComponent::TemplateHash) if spec.dynamic_binding => {
                    WitnessKind::ObservedTemplateHash
                }
                (_, WitnessComponent::TemplateHash) => return None,
                (ObservedActorSide::Input, _) => WitnessKind::ObservedInputLength,
                (ObservedActorSide::Output, _) => WitnessKind::ObservedOutputBytes,
            }
        }
        WitnessRole::SpawnIndex { index } => WitnessKind::SpawnIndex { ranged: plan.spawn_outputs.get(index)?.ranged },
        WitnessRole::ActorType { index, component } if component != WitnessComponent::TemplateHash => {
            WitnessKind::ActorType { length: plan.actor_type_source_templates.get(index)?.form == TemplateWitnessForm::Len }
        }
        WitnessRole::StateExpansion { index } => WitnessKind::StateExpansion(plan.state_expansions.get(index)?.packed_len),
        WitnessRole::ObservedOutputField { index } => {
            plan.observed_output_fields.get(index)?;
            WitnessKind::ObservedOutputField
        }
        WitnessRole::Template { .. } | WitnessRole::Selector { .. } | WitnessRole::ActorType { .. } => return None,
    };
    Some(Witness { name: witness_role_name(plan, role).into_bytes(), kind })
}

fn source_signature(model: &AppCompilationContext<'_>, id: EntryId, entry: &EntryDecl) -> Option<Signature> {
    let bus = if model.dispatch.has_bus {
        Some(match model.dispatch.serves.get(&id) {
            Some(&key) => bus_parameter_name(model.dispatch.method_ordinal(&model.types, key)).into_bytes(),
            None => BUS_PARAMETER.as_bytes().to_vec(),
        })
    } else {
        None
    };
    let authored =
        entry.params.iter().enumerate().map(|(index, param)| authored_param(model, id, index, param)).collect::<Option<_>>()?;
    let plan = model.witness_plan_by_id(id).ok()?;
    let witnesses = plan.roles.iter().map(|&role| witness(plan, role)).collect::<Option<_>>()?;
    Some(Signature { name: entry.name.as_bytes().to_vec(), bus, authored, witnesses })
}

fn sil_shape(dim: &sil::ArrayDim) -> Option<Shape> {
    match dim {
        sil::ArrayDim::Dynamic => Some(Shape::Dynamic),
        sil::ArrayDim::Fixed(size) => Some(Shape::Fixed(*size)),
        sil::ArrayDim::Inferred | sil::ArrayDim::Constant(_) => None,
    }
}

fn sil_type(ty: &sil::TypeRef) -> Option<Type> {
    let base = match &ty.base {
        sil::TypeBase::Int => Base::Int,
        sil::TypeBase::Temporal => Base::Temporal,
        sil::TypeBase::Bool => Base::Bool,
        sil::TypeBase::String => Base::Text,
        sil::TypeBase::Pubkey => Base::Pubkey,
        sil::TypeBase::Sig => Base::Sig,
        sil::TypeBase::Datasig => Base::Datasig,
        sil::TypeBase::Byte => Base::Byte,
        sil::TypeBase::Custom(name) => Base::Named(name.as_bytes().to_vec()),
        sil::TypeBase::Tuple(_) => return None,
    };
    let (inner, outer) = match ty.array_dims.as_slice() {
        [] => (Shape::Scalar, Shape::Scalar),
        [inner] => (sil_shape(inner)?, Shape::Scalar),
        [inner, outer] => (sil_shape(inner)?, sil_shape(outer)?),
        _ => return None,
    };
    Some(Type { base, inner, outer })
}

pub(super) fn check_entry(model: &AppCompilationContext<'_>, id: EntryId, entry: &EntryDecl, target: &FunctionAst<'_>) -> bool {
    let Some(source) = source_signature(model, id, entry) else { return false };
    let params = target
        .params
        .iter()
        .map(|param| Some(Param { name: param.name.as_bytes().to_vec(), ty: sil_type(&param.type_ref)? }))
        .collect::<Option<Vec<_>>>();
    let Some(params) = params else { return false };
    let header = Header {
        name: target.name.as_bytes(),
        entrypoint: target.entrypoint,
        attributes: target.attributes.len(),
        returns: target.return_types.len(),
        returns_tuple: target.returns_tuple,
    };
    signature::check(&source, header, &params)
}

fn rejected(actor: &str, entry: &str, reason: &str) -> ArgentError {
    ArgentError::new(format!("translation validation failed for `{actor}::{entry}`: {reason}"))
}

fn check_actor(model: &AppCompilationContext<'_>, id: DeclId, target: &sil::ContractAst<'_>) -> Result<()> {
    let actor = model.actor_by_decl(id)?;
    let mut targets = target.functions.iter().filter(|function| function.entrypoint);
    for (index, entry) in actor.entries.iter().enumerate() {
        let target = targets.next().ok_or_else(|| rejected(&actor.name, &entry.name, "missing Sil entry"))?;
        if !check_entry(model, EntryId { actor: id, index }, entry, target) {
            return Err(rejected(&actor.name, &entry.name, "Sil entry signature differs from source and resolved witness roles"));
        }
    }
    if let Some(extra) = targets.next() {
        return Err(rejected(&actor.name, &extra.name, "extra Sil entry"));
    }
    Ok(())
}

pub(super) fn check(model: &AppCompilationContext<'_>, actors: &CompiledActors<'_>) -> Result<()> {
    for (id, _) in model.app_actors.iter_with_ids() {
        check_actor(model, id, actors.contract(id)?)?;
    }
    Ok(())
}

fn artifact_type(ty: &TypeArtifact) -> Option<Type> {
    let (base, inner) = match ty {
        TypeArtifact::Int => (Base::Int, Shape::Scalar),
        TypeArtifact::Temporal => (Base::Temporal, Shape::Scalar),
        TypeArtifact::Bool => (Base::Bool, Shape::Scalar),
        TypeArtifact::Text => (Base::Text, Shape::Scalar),
        TypeArtifact::Pubkey => (Base::Pubkey, Shape::Scalar),
        TypeArtifact::Sig => (Base::Sig, Shape::Scalar),
        TypeArtifact::Datasig => (Base::Datasig, Shape::Scalar),
        TypeArtifact::Byte => (Base::Byte, Shape::Scalar),
        TypeArtifact::Struct { name } => (Base::Named(name.as_bytes().to_vec()), Shape::Scalar),
        TypeArtifact::Bytes => (Base::Byte, Shape::Dynamic),
        TypeArtifact::FixedBytes { len } => (Base::Byte, Shape::Fixed(*len)),
        TypeArtifact::FixedArray { item, len } => return artifact_array(item, Shape::Fixed(*len)),
        TypeArtifact::DynamicArray { item } => return artifact_array(item, Shape::Dynamic),
    };
    Some(Type { base, inner, outer: Shape::Scalar })
}

fn artifact_array(item: &TypeArtifact, shape: Shape) -> Option<Type> {
    if matches!(item, TypeArtifact::Byte) {
        return None;
    }
    let mut ty = artifact_type(item)?;
    if !matches!(ty.outer, Shape::Scalar) {
        return None;
    }
    if matches!(ty.inner, Shape::Scalar) {
        ty.inner = shape;
    } else {
        ty.outer = shape;
    }
    Some(ty)
}

impl CompiledActors<'_> {
    pub(in crate::compiler::codegen) fn check_artifact_signatures(
        model: &AppCompilationContext<'_>,
        artifact: &Artifact,
    ) -> Result<()> {
        if artifact.sil_abi.contracts.len() != model.app_actors.iter().count() {
            return Err(ArgentError::new("translation validation failed: Sil ABI contract count differs from source"));
        }
        for (id, _) in model.app_actors.iter_with_ids() {
            let actor = model.actor_by_decl(id)?;
            let compiled = artifact
                .sil_abi
                .contract(&actor.name)
                .ok_or_else(|| ArgentError::new(format!("translation validation failed: missing Sil ABI for `{}`", actor.name)))?;
            let projected = artifact
                .actor(&actor.name)
                .ok_or_else(|| ArgentError::new(format!("translation validation failed: missing artifact actor `{}`", actor.name)))?;
            if compiled.entries.len() != actor.entries.len() || projected.abi.contract != actor.name {
                return Err(ArgentError::new(format!(
                    "translation validation failed: wrong Sil ABI entries or reference for `{}`",
                    actor.name
                )));
            }
            for (index, entry) in actor.entries.iter().enumerate() {
                let entry_id = EntryId { actor: id, index };
                let error =
                    || rejected(&actor.name, &entry.name, "artifact entry signature differs from source and resolved witness roles");
                let source = source_signature(model, entry_id, entry).ok_or_else(error)?;
                let compiled = compiled.entry(&entry.name).ok_or_else(error)?;
                let projected = projected.entry(&entry.name).ok_or_else(error)?;
                let params = compiled
                    .params
                    .iter()
                    .map(|param| Some(Param { name: param.name.as_bytes().to_vec(), ty: artifact_type(&param.ty)? }))
                    .collect::<Option<Vec<_>>>()
                    .ok_or_else(error)?;
                let hidden = projected
                    .hidden_params
                    .iter()
                    .map(|param| Some(Param { name: param.name.as_bytes().to_vec(), ty: artifact_type(&param.ty)? }))
                    .collect::<Option<Vec<_>>>()
                    .ok_or_else(error)?;
                let header = ArtifactHeader {
                    contract: projected.abi.contract.as_bytes(),
                    entry: projected.abi.entry.as_bytes(),
                    dispatch_matches: projected.dispatch_bus == model.dispatch.bus(entry_id, &model.types),
                };
                if !signature::check_artifact(&source, actor.name.as_bytes(), header, &params, &hidden) {
                    return Err(error());
                }
            }
        }
        Ok(())
    }
}
