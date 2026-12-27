//! Read source declarations, retained constants, and the final Sil bytecode span.

use argent_validator::check::constants::{
    self, Constant, Dim, EntryUses, InputUse, Layout, Shared, Source, Syntax, Target, TargetKind, Type,
};
use silverscript_lang::ast::{ArrayDim, ContractAst, TypeBase, TypeRef};

use super::{CompiledActors, Reader};
use crate::artifact::Artifact;
use crate::compiler::codegen::sil::{
    ImportedTemplateSpec, current_template_length_const_name, fixed_actor_spk_const_name, hidden_imported_template_const_name,
};
use crate::compiler::model::{
    AppCompilationContext, BoundRouteActor, CovenantGroupId, ResolvedSuccessor, ResolvedTypeBase, StaticActorId,
};
use crate::compiler::syntax::node::{DeclId, EntryId, RootSlot, SourceNodeCursor, SymbolKind};
use crate::error::{ArgentError, Result};

mod resolution;
use resolution::{Bindings, state_type};

pub(super) fn check(model: &AppCompilationContext<'_>, actors: &CompiledActors<'_>, artifact: &Artifact) -> Result<()> {
    let bindings = Bindings::new(model);
    // Declaration order for local identities and portable order for linked ones.
    let mut ids: Vec<_> = model.static_actor_ids().collect();
    ids.sort_unstable();
    for (id, name) in model.app_actors.iter_with_ids() {
        let product = artifact.sil_abi.contract(name).ok_or_else(|| failure(name, "missing compiled contract"))?;
        let layout = Layout {
            bytecode_len: product.compiled.bytecode.len(),
            state_offset: product.compiled.state_span.offset,
            state_len: product.compiled.state_span.len,
        };
        check_actor(&bindings, id, actors.contract(id)?, &ids, layout)?;
    }
    Ok(())
}

fn check_actor(
    bindings: &Bindings<'_, '_>,
    id: DeclId,
    contract: &ContractAst<'_>,
    static_ids: &[StaticActorId],
    layout: Layout,
) -> Result<()> {
    let model = bindings.model;
    let actor = model.actor_by_decl(id)?;
    let values = model.actor_value_plan_by_id(id)?;
    let shared = model
        .consts
        .iter()
        .map(|&(owner, decl)| {
            let type_site = SourceNodeCursor::new(owner, RootSlot::ConstType);
            let authored_type = model
                .resolution
                .nodes()
                .find(&type_site.address)
                .and_then(|node| model.resolution.type_use(node))
                .and_then(|ty| type_view(&ty.ty))
                .ok_or_else(|| failure(&actor.name, format!("missing type of {}", decl.name)))?;
            let resolved = &model.types.constants[&owner];
            Ok(Shared {
                id: owner,
                name: model.types.display_names[&owner].as_bytes().to_vec(),
                authored_type,
                actor_handle: decl.ty.is_actor_type(),
                actor_enum: matches!(resolved.base, ResolvedTypeBase::ActorEnum(_)),
                state: values.constant_ids.get(&owner).map(|value| state_type(model, id, value)).transpose()?,
                expr: model.resolution.const_expression(owner)?,
            })
        })
        .collect::<Result<Vec<_>>>()?;
    let targets = static_ids.iter().map(|target| target_view(model, id, target)).collect::<Result<Vec<_>>>()?;
    let entries = (0..actor.entries.len())
        .map(|index| entry_uses(model, EntryId { actor: id, index }, static_ids))
        .collect::<Result<Vec<_>>>()?;
    let actor_values = model
        .linked_actor_values
        .expressions
        .iter()
        .filter(|(site, _)| {
            let owner = model.resolution.nodes().node(**site).address.owner;
            owner == id || matches!(owner.kind(), SymbolKind::Const | SymbolKind::Function)
        })
        .map(|(_, linked)| ordinal(static_ids, &StaticActorId::Linked(linked.clone())))
        .collect::<Result<Vec<_>>>()?;
    let prefix_name = current_template_length_const_name(&actor.name, "prefix");
    let suffix_name = current_template_length_const_name(&actor.name, "suffix");
    let source = Source {
        shared: &shared,
        targets: &targets,
        current_actor: ordinal(static_ids, &StaticActorId::InApp(id))?,
        local_count: model.app_actors.iter().count(),
        actor_values: &actor_values,
        entries: &entries,
        prefix_name: prefix_name.as_bytes(),
        suffix_name: suffix_name.as_bytes(),
    };
    constants::check(&Reader::default(), &bindings.for_actor(id)?, &source, contract, layout).map_err(|err| {
        let detail = match err {
            constants::Error::Constant(index) => format!("missing or invalid constant at position {index}"),
            constants::Error::ExtraConstant(index) => format!("unexpected constant at position {index}"),
            constants::Error::Target => "invalid static actor target".to_owned(),
            constants::Error::Layout => "invalid compiled state span or template length".to_owned(),
        };
        failure(&actor.name, detail)
    })
}

fn target_view(model: &AppCompilationContext<'_>, owner: DeclId, id: &StaticActorId) -> Result<Target> {
    let fixed_name = fixed_actor_spk_const_name(&model.static_actor_reference(id)?).into_bytes();
    let kind = match id {
        StaticActorId::InApp(_) => TargetKind::Local { fixed: model.fixed_current_target(owner, id).is_some() },
        StaticActorId::Linked(id) => {
            let linked = &model.linked_actors[id];
            TargetKind::Linked {
                template_name: hidden_imported_template_const_name(&ImportedTemplateSpec::from_linked(linked)).into_bytes(),
                hash: linked.template.hash.to_vec(),
                spk: linked.fixed_spk.clone(),
            }
        }
    };
    Ok(Target { fixed_name, kind })
}

fn entry_uses(model: &AppCompilationContext<'_>, id: EntryId, static_ids: &[StaticActorId]) -> Result<EntryUses> {
    let entry = model.entry_model_by_id(id)?;
    let mut inputs = Vec::new();
    let mut foreign_outputs = Vec::new();
    for group in entry.groups() {
        let same_covenant = group.id() == CovenantGroupId::Current;
        for target in group.inputs().iter().flat_map(|input| input.target().static_actors()) {
            if selected_static(model, target) {
                inputs.push(InputUse { target: ordinal(static_ids, target)?, same_covenant });
            }
        }
        if !same_covenant {
            for target in group.outputs().iter().flat_map(|output| output.target().static_actors()) {
                if selected_static(model, target) {
                    foreign_outputs.push(ordinal(static_ids, target)?);
                }
            }
        }
    }
    let mut successors = Vec::new();
    for route in entry.routes() {
        if let ResolvedSuccessor::Constructed { bound: Some(bound), .. } = &route.successor
            && let BoundRouteActor::Fixed(target) = bound.actor_target
            && model.app_actors.name(target).is_some()
            && entry.route_output(route.id).is_some_and(|(group, _)| group == CovenantGroupId::Current)
        {
            successors.push(ordinal(static_ids, &StaticActorId::InApp(target))?);
        }
    }
    let fixed_inputs = model.dispatch.fixed_targets(id).map(|target| ordinal(static_ids, target)).collect::<Result<_>>()?;
    Ok(EntryUses { inputs, foreign_outputs, successors, fixed_inputs })
}

fn selected_static(model: &AppCompilationContext<'_>, target: &StaticActorId) -> bool {
    match target {
        StaticActorId::InApp(id) => model.app_actors.name(*id).is_some(),
        StaticActorId::Linked(_) => true,
    }
}

fn ordinal(ids: &[StaticActorId], target: &StaticActorId) -> Result<usize> {
    ids.binary_search(target).map_err(|_| ArgentError::new("constant translation validation failed: unknown static actor identity"))
}

fn failure(actor: &str, why: impl std::fmt::Display) -> ArgentError {
    ArgentError::new(format!("constant translation validation failed for actor `{actor}`: {why}"))
}

impl<'i> Syntax for Reader<'i> {
    type Contract = ContractAst<'i>;

    fn constants_len(&self, contract: &Self::Contract) -> usize {
        contract.constants.len()
    }

    fn constant<'a>(&self, contract: &'a Self::Contract, index: usize) -> Option<Constant<'a, Self::E>> {
        let constant = contract.constants.get(index)?;
        Some(Constant { name: constant.name.as_bytes(), ty: type_view(&constant.type_ref)?, expr: &constant.expr })
    }

    fn type_view(&self, ty: &TypeRef) -> Option<Type> {
        type_view(ty)
    }
}

fn type_view(ty: &TypeRef) -> Option<Type> {
    let (base, builtin) = match &ty.base {
        TypeBase::Int => ("int", true),
        TypeBase::Temporal => ("temporal", true),
        TypeBase::Bool => ("bool", true),
        TypeBase::String => ("string", true),
        TypeBase::Pubkey => ("pubkey", true),
        TypeBase::Sig => ("sig", true),
        TypeBase::Datasig => ("datasig", true),
        TypeBase::Byte => ("byte", true),
        TypeBase::Custom(name) => (name.as_str(), false),
        // Tuple types cannot occur in authored constant declarations or literals.
        TypeBase::Tuple(_) => return None,
    };
    let dims = ty
        .array_dims
        .iter()
        .map(|dim| match dim {
            ArrayDim::Dynamic => Dim::Dynamic,
            ArrayDim::Inferred => Dim::Inferred,
            ArrayDim::Fixed(len) => Dim::Fixed(*len),
            ArrayDim::Constant(name) => Dim::Constant(name.as_bytes().to_vec()),
        })
        .collect();
    Some(Type { base: base.as_bytes().to_vec(), builtin, dims })
}
