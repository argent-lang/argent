//! Project resolved source identities, layouts and one-node Sil views.

use std::collections::BTreeSet;

use argent_validator::{
    ast::Kind,
    check::{Error, current as validate, matching},
};
use silverscript_lang::ast::{Expr, ExprKind, FunctionAst, Statement};

use super::{CompiledActors, Reader, diagnostic};
use crate::compiler::{
    codegen::sil::{
        current_template_length_const_name, fixed_actor_spk_const_name, fixed_actor_spk_name, hidden_template_name,
        hidden_witness_prefix_len_name, hidden_witness_prefix_name, hidden_witness_suffix_len_name, hidden_witness_suffix_name,
        render_sil_state_type,
    },
    model::{
        AppCompilationContext, BoundRouteActor, ContractStateLowering, CovenantGroupId, EntryInteraction, EntryModel,
        FixedArrayLength, InteractionSource, OutputProofRequirement, ResolvedSuccessor, ResolvedTypeBase, SourceFieldId,
        StateValueShape, StaticActorId, TemplateWitnessForm, TemplateWitnessSource, WitnessPlan, observed_is_dynamic_binding,
    },
    syntax::{ArrayDim, EntryKind, node::DeclId, word},
};
use crate::error::{ArgentError, Result};

impl<'i> validate::Syntax for Reader<'i> {
    fn local_type(&self, stmt: &Statement<'i>) -> Option<Vec<u8>> {
        let Statement::VariableDefinition { type_ref, .. } = stmt else { return None };
        Some(type_ref.type_name().into_bytes())
    }

    fn assignment<'a>(&self, stmt: &'a Statement<'i>) -> Option<(&'a [u8], &'a Expr<'i>)> {
        let Statement::Assign { name, expr, .. } = stmt else { return None };
        Some((name.as_bytes(), expr))
    }

    fn append<'a>(&self, expr: &'a Expr<'i>) -> Option<(&'a Expr<'i>, &'a [Expr<'i>])> {
        let ExprKind::Append { source, args, .. } = &expr.kind else { return None };
        Some((source, args))
    }

    fn literal<'a>(&self, expr: &'a Expr<'i>) -> Option<(&'a [u8], usize)> {
        let ExprKind::StructLiteral { name, fields, .. } = &expr.kind else { return None };
        Some((name.as_bytes(), fields.len()))
    }

    fn literal_field<'a>(&self, expr: &'a Expr<'i>, index: usize) -> Option<(&'a [u8], &'a Expr<'i>)> {
        let ExprKind::StructLiteral { fields, .. } = &expr.kind else { return None };
        let field = fields.get(index)?;
        Some((field.name.as_bytes(), &field.expr))
    }
}

pub(super) fn check(model: &AppCompilationContext<'_>, actors: &CompiledActors<'_>) -> Result<()> {
    for (_, entry) in model.entries_in_app_order() {
        let contract = actors.contract(entry.id.actor)?;
        let error = |why| diagnostic(model, Error::Entry(entry.id.actor, entry.id.index, why));
        let position = matching::unique(&Reader::default(), contract, entry.source().name.as_bytes())
            .ok_or_else(|| error("expected exactly one matching Sil entry"))?;
        if entry_end(model, entry, &contract.functions[position])?.is_none() {
            return Err(error("current covenant prelude differs from its declarations"));
        }
    }
    Ok(())
}

pub(super) fn entry_end(model: &AppCompilationContext<'_>, entry: &EntryModel<'_>, target: &FunctionAst<'_>) -> Result<Option<usize>> {
    let current = facts(model, entry)?;
    let witnesses = model.witness_plan_by_id(entry.id)?;
    let before = validate::BeforeLocals {
        bus: model.dispatch.has_bus,
        serves: model.dispatch.serves.contains_key(&entry.id),
        physical_state: !model.has_empty_physical_layout(entry.id.actor)?,
        any_outputs: entry.groups().any(|group| !group.outputs().is_empty()),
        imported_templates: witnesses.imported_templates.len(),
        families: witnesses.families.len(),
        table_templates: witnesses
            .templates
            .iter()
            .filter(|spec| matches!(spec.source, TemplateWitnessSource::FamilyTable { .. }))
            .count(),
    };
    let after = neighbors(model, entry)?;
    Ok(validate::check(&Reader::default(), &current, &before, &after, &target.body))
}

/// Collect names, declared cardinalities and source layout facts for the cursors.
pub(super) fn facts(model: &AppCompilationContext<'_>, entry: &EntryModel<'_>) -> Result<validate::Current> {
    let owner = entry.id.actor;
    let actor = model.actor_by_decl(owner)?;
    let witnesses = model.witness_plan_by_id(entry.id)?;
    let lowering = model.state_lowering_by_id(owner)?;
    let inputs = entry
        .current()
        .inputs()
        .iter()
        .map(|interaction| input(model, entry, lowering, witnesses, interaction))
        .collect::<Result<_>>()?;
    Ok(validate::Current {
        kind: match entry.source().kind {
            EntryKind::Delegate => Kind::Delegate,
            EntryKind::Leader => Kind::Leader,
        },
        actor_leads_delegate: model.is_leader_actor(owner),
        actor_has_delegate_entry: actor.entries.iter().any(|entry| entry.kind == EntryKind::Delegate),
        locals: validate::Locals {
            actors: actor_uses(model, entry)?,
            singleton_app: model.app_actors.iter().count() == 1,
            prefix_len: local(hidden_witness_prefix_len_name(&actor.name), current_template_length_const_name(&actor.name, "prefix")),
            suffix_len: local(hidden_witness_suffix_len_name(&actor.name), current_template_length_const_name(&actor.name, "suffix")),
        },
        inputs,
        outputs: entry.current().outputs().iter().map(handle).collect(),
    })
}

fn local(name: String, constant: String) -> validate::Local {
    validate::Local { name: name.into_bytes(), constant: constant.into_bytes() }
}

fn actor_uses(model: &AppCompilationContext<'_>, entry: &EntryModel<'_>) -> Result<Vec<validate::ActorUses>> {
    let current_inputs: BTreeSet<_> =
        entry.current().inputs().iter().flat_map(|interaction| interaction.target().static_actors()).collect();
    let observed_inputs: BTreeSet<_> = entry
        .existing_groups()
        .flat_map(|group| group.inputs())
        .flat_map(|interaction| interaction.target().static_actors())
        .collect();
    let current_routes: BTreeSet<_> = entry
        .routes()
        .iter()
        .filter_map(|route| {
            let ResolvedSuccessor::Constructed { bound: Some(bound), .. } = &route.successor else { return None };
            let BoundRouteActor::Fixed(actor) = bound.actor_target else { return None };
            let (group, _) = entry.route_output(route.id)?;
            (group == CovenantGroupId::Current).then_some(actor)
        })
        .collect();
    let dispatch_inputs: BTreeSet<_> = model.dispatch.fixed_targets(entry.id).cloned().collect();
    let candidates: BTreeSet<_> =
        model.app_actors.iter_with_ids().map(|(id, _)| StaticActorId::InApp(id)).chain(dispatch_inputs.iter().cloned()).collect();
    candidates
        .into_iter()
        .map(|target| {
            let actor = model.static_actor_reference(&target)?;
            let (owner, current_route) = match &target {
                StaticActorId::InApp(id) => (*id == entry.id.actor, current_routes.contains(id)),
                StaticActorId::Linked(_) => (false, false),
            };
            Ok(validate::ActorUses {
                owner,
                fixed_actor: model.fixed_current_target(entry.id.actor, &target).is_some(),
                current_input: current_inputs.contains(&target),
                observed_input: observed_inputs.contains(&target),
                current_route,
                dispatch_input: dispatch_inputs.contains(&target),
                script: local(fixed_actor_spk_name(&actor), fixed_actor_spk_const_name(&actor)),
            })
        })
        .collect()
}

fn handle(interaction: &EntryInteraction<'_>) -> validate::Handle {
    validate::Handle { name: interaction.handle().as_bytes().to_vec(), range: interaction.cardinality().range_bounds() }
}

fn input(
    model: &AppCompilationContext<'_>,
    entry: &EntryModel<'_>,
    lowering: &ContractStateLowering,
    witnesses: &WitnessPlan,
    interaction: &EntryInteraction<'_>,
) -> Result<validate::Input> {
    let missing = |what| ArgentError::new(format!("current input `{}` has no resolved {what}", interaction.handle()));
    let actor = interaction.target().single_static_actor().ok_or_else(|| missing("actor"))?;
    let actor_name = model.static_actor_reference(actor)?;
    let target = lowering.target_for_actor(actor).ok_or_else(|| missing("layout"))?;
    let authored = lowering.source_representation(target.source()).ok_or_else(|| missing("authored type"))?;
    let fixed_actor = match actor {
        StaticActorId::InApp(id) => model.has_empty_physical_layout(*id)?,
        StaticActorId::Linked(_) => false,
    };
    let fields = if interaction.cardinality().is_range() {
        target
            .source_fields()?
            .into_iter()
            .map(|field| {
                Ok(validate::Field {
                    source: field.source().field().as_bytes().to_vec(),
                    physical: field.sil_name().as_bytes().to_vec(),
                    element_type: if field.is_identity() {
                        field_element_type(model, entry.id.actor, lowering, field.source())?.into_bytes()
                    } else {
                        Vec::new()
                    },
                    identity: field.is_identity(),
                })
            })
            .collect::<Result<_>>()?
    } else {
        Vec::new()
    };
    Ok(validate::Input {
        handle: handle(interaction),
        fixed_actor,
        same_actor: *actor == StaticActorId::InApp(entry.id.actor),
        fixed_script: fixed_actor_spk_name(&actor_name).into_bytes(),
        template: witnesses.template(actor).map(|spec| {
            let name = &spec.actor;
            let (prefix, suffix) = match spec.form {
                TemplateWitnessForm::Bytes => (hidden_witness_prefix_name(name), hidden_witness_suffix_name(name)),
                TemplateWitnessForm::Len => (hidden_witness_prefix_len_name(name), hidden_witness_suffix_len_name(name)),
            };
            validate::Template {
                name: hidden_template_name(name).into_bytes(),
                prefix: prefix.into_bytes(),
                suffix: suffix.into_bytes(),
                byte_witnesses: spec.form == TemplateWitnessForm::Bytes,
            }
        }),
        physical_type: render_sil_state_type(target.sil_type())?.into_bytes(),
        authored_type: render_sil_state_type(authored.sil_type())?.into_bytes(),
        identity_layout: target.source_to_storage().is_identity() && target.storage_to_physical().is_identity(),
        authored_state: !model.is_implicit_state(target.source()),
        fields,
    })
}

fn field_element_type(
    model: &AppCompilationContext<'_>,
    owner: DeclId,
    lowering: &ContractStateLowering,
    field: &SourceFieldId,
) -> Result<String> {
    if let Some(value) = model.actor_value_plan_by_id(owner)?.field_values.get(field) {
        let representation = lowering
            .source_representation(&value.source)
            .ok_or_else(|| ArgentError::new("current input field has no resolved state representation"))?;
        let mut ty = render_sil_state_type(representation.sil_type())?;
        match value.shape {
            StateValueShape::Scalar => {}
            StateValueShape::DynamicArray => ty.push_str("[]"),
            StateValueShape::FixedArray(FixedArrayLength::Known(len)) => ty.push_str(&format!("[{len}]")),
            StateValueShape::FixedArray(FixedArrayLength::Unresolved) => ty.push_str("[_]"),
        }
        return Ok(ty);
    }
    let source = model.storage_source_id(field.state());
    let storage = model.state_by_source(source)?;
    let (index, field) = storage
        .fields
        .iter()
        .enumerate()
        .find(|(_, candidate)| candidate.name == field.field())
        .ok_or_else(|| ArgentError::new("current input field has no resolved storage type"))?;
    let ty = &field.ty;
    let resolved = model.state_decl_id_by_source(source).and_then(|id| model.types.state_fields.get(&(id, index)));
    let mut name = if ty.is_actor_type() || matches!(ty.name.as_str(), word::COVENANT_ID | word::P2SH) {
        String::from("byte[32]")
    } else if resolved.is_some_and(|ty| matches!(ty.base, ResolvedTypeBase::ActorEnum(_))) {
        String::from("int")
    } else {
        ty.name.clone()
    };
    match ty.array {
        Some(ArrayDim::Dynamic) => name.push_str("[]"),
        Some(ArrayDim::Fixed(len)) => name.push_str(&format!("[{len}]")),
        None => {}
    }
    Ok(name)
}

fn neighbors(model: &AppCompilationContext<'_>, entry: &EntryModel<'_>) -> Result<validate::AfterInputs> {
    let inputs = model.input_plan_by_id(entry.id)?;
    let outputs = model.entry_output_plan_by_id(entry.id)?;
    let lowering = model.state_lowering_by_id(entry.id.actor)?;
    let observed = entry
        .existing_groups()
        .map(|group| {
            let observe = group.observe().ok_or_else(|| ArgentError::new("missing resolved observe declaration"))?;
            let mut dynamic_bindings = BTreeSet::new();
            for output in group.outputs() {
                let InteractionSource::ObserveOutput(source) = output.source() else {
                    return Err(ArgentError::new("observed output has no source declaration"));
                };
                if observed_is_dynamic_binding(entry.id, observe, source, model)?
                    && let OutputProofRequirement::BoundObserved(id) = outputs.observed(output.id())?
                {
                    dynamic_bindings.insert(*id);
                }
            }
            let mut ranged_input = None;
            let mut singleton_inputs = 0;
            for input in group.inputs() {
                if !input.cardinality().is_range() {
                    singleton_inputs += 1;
                    continue;
                }
                let requirement = inputs.observed(input.id())?;
                let target =
                    lowering.target(&requirement.target).ok_or_else(|| ArgentError::new("observed input has no resolved layout"))?;
                let fields = target.source_fields()?;
                ranged_input = Some(validate::ObservedRange {
                    authored_state: !model.is_implicit_state(target.source()),
                    fields: fields.len(),
                    direct_fields: fields.iter().filter(|field| field.is_identity()).count(),
                });
            }
            let singleton_outputs = group.outputs().iter().filter(|output| !output.cardinality().is_range()).count();
            Ok(validate::Observed {
                singleton_inputs,
                singleton_outputs,
                ranged_input,
                ranged_output: singleton_outputs != group.outputs().len(),
                dynamic_bindings: dynamic_bindings.len(),
            })
        })
        .collect::<Result<_>>()?;
    let expansion_fields = model
        .state_expansion_witnesses_by_id(entry.id.actor)?
        .iter()
        .map(|spec| Ok(model.state_by_source(&spec.memory_source)?.fields.len()))
        .collect::<Result<_>>()?;
    Ok(validate::AfterInputs { observed, expansion_fields })
}
