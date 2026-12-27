//! Resolved, entry-local inputs to the access checker.

use super::Reader;
use crate::compiler::codegen::sil::{
    hidden_consumed_input_state_name, hidden_cov_id_name, hidden_input_count_name, hidden_input_idx_name, hidden_observe_cov_id_name,
    hidden_observed_input_idx_name, hidden_observed_output_idx_name, hidden_output_count_name, hidden_output_idx_name,
    hidden_spawn_output_idx_name, hidden_state_expansion_field_name, render_sil_state_type,
};
use crate::compiler::model::{
    AppCompilationContext, CovenantGroupId, EntryInteraction, InputAuthentication, InputFieldAvailability, InputReferenceOrigin,
    InputReferenceRequirement, InteractionId, InteractionLocation, InteractionSource, SourceStateId,
};
use crate::compiler::resolve::{Binding, ResolvedName};
use crate::compiler::syntax::lexer::RESERVED_GENERATED_PREFIX as GENERATED;
use crate::compiler::syntax::node::{EntryId, ReferenceRole, RootSlot, SymbolKind};
use crate::compiler::syntax::source::Origin;
use crate::compiler::syntax::{ArrayDim, TypeRef};
use crate::error::{ArgentError, Result};
use argent_validator::ast::{Program, Ty};
use argent_validator::check::access::{
    Dimension, Environment, FieldAccess, HelperHead, Helpers, Input, InputField, InputOrigin, InputRange, Output, OutputLocation,
    Packing, Parameter, Range, Site, Slot, State, StateField, Syntax,
};
use silverscript_lang::ast::{self as sil, ExprKind};

mod inputs;

use inputs::Declaration;

impl Syntax for Reader<'_> {
    fn site(&self, e: &Self::E) -> Site {
        (e.span.start(), e.span.end())
    }

    fn type_site(&self, e: &Self::E) -> Option<usize> {
        match &e.kind {
            ExprKind::StructLiteral { name_span, .. } | ExprKind::New { name_span, .. } => Some(name_span.start()),
            ExprKind::Array { type_span, .. } => Some(type_span.start()),
            _ => None,
        }
    }

    fn array_nominal<'a>(&self, e: &'a Self::E) -> Option<(&'a [u8], usize)> {
        let ExprKind::Array { type_ref, .. } = &e.kind else { return None };
        let sil::TypeBase::Custom(name) = &type_ref.base else { return None };
        Some((name.as_bytes(), type_ref.array_dims.len()))
    }

    fn array_dimension<'a>(&self, e: &'a Self::E, index: usize) -> Option<Dimension<'a>> {
        let ExprKind::Array { type_ref, .. } = &e.kind else { return None };
        Some(match type_ref.array_dims.get(index)? {
            sil::ArrayDim::Dynamic => Dimension::Dynamic,
            sil::ArrayDim::Inferred => Dimension::Inferred,
            sil::ArrayDim::Fixed(n) => Dimension::Fixed(*n),
            sil::ArrayDim::Constant(name) => Dimension::Constant(name.as_bytes()),
        })
    }
}

impl<'i> Helpers for Reader<'i> {
    type Function = sil::FunctionAst<'i>;

    fn helper_head<'a>(&self, f: &'a Self::Function) -> HelperHead<'a> {
        let scalar_return = match (f.returns_tuple, f.return_types.as_slice()) {
            (false, [ty]) => Some(match (&ty.base, ty.array_dims.as_slice()) {
                (sil::TypeBase::Int, []) => Ty::Int,
                (sil::TypeBase::Byte, [sil::ArrayDim::Fixed(n)]) => Ty::FixedBytes(*n),
                _ => Ty::Other,
            }),
            _ => None,
        };
        HelperHead {
            name: f.name.as_bytes(),
            entrypoint: f.entrypoint,
            attributes: f.attributes.len(),
            arity: f.params.len(),
            scalar_return,
        }
    }

    fn helper_parameter<'a>(&self, f: &'a Self::Function, i: usize) -> Option<Parameter<'a>> {
        let parameter = f.params.get(i)?;
        let nominal = match (&parameter.type_ref.base, parameter.type_ref.array_dims.as_slice()) {
            (sil::TypeBase::Custom(name), []) => Some(name.as_bytes()),
            _ => None,
        };
        let (_, primitive) = self.param(f, i)?;
        Some(Parameter { name: parameter.name.as_bytes(), primitive, nominal })
    }

    fn helper_body<'a>(&self, f: &'a Self::Function) -> &'a [sil::Statement<'i>] {
        &f.body
    }
}

pub(crate) fn environment<'a>(model: &AppCompilationContext<'a>, entry: EntryId) -> Result<Environment> {
    let mut env = Environment::default();
    let layout = model.state_lowering_by_id(entry.actor)?;
    let sources = layout.source_representations().keys().collect::<Vec<_>>();
    let state_index =
        |id: &SourceStateId| sources.binary_search(&id).map_err(|_| ArgentError::new("access state has no contract representation"));

    for (source, representation) in layout.source_representations() {
        let storage = model.storage_state_by_source(source)?;
        let fields = representation
            .source_to_storage()
            .fields()
            .iter()
            .map(|field| {
                let name = field.storage().field();
                let ty = storage.fields.iter().find(|f| f.name == name).ok_or_else(|| missing("storage field"))?;
                let slot = match (field.source(), field.expanded_state()) {
                    (None, _) => Slot::Virtual,
                    (_, Some(nested)) => Slot::Expanded(state_index(nested)?),
                    (_, None) => Slot::Direct,
                };
                Ok(StateField { name: name.as_bytes().to_vec(), packing: packing(&ty.ty), slot })
            })
            .collect::<Result<Vec<_>>>()?;
        env.states.push(State {
            sil_name: render_sil_state_type(representation.sil_type())?.into_bytes(),
            digest_helper: format!("{GENERATED}digest_{}", source.as_str()).into_bytes(),
            fields,
        });
    }

    let input_plan = model.input_plan_by_id(entry)?;
    let resolved = model.entry_model_by_id(entry)?;
    let source = resolved.source();
    let bindings = model.resolution.bindings(entry.actor);
    let expansion = model.state_expansion_witnesses_by_id(entry.actor)?;
    let mut input_bindings = inputs::Bindings::default();
    let mut read_input = |declaration: Declaration<'a>,
                          requirement: &InputReferenceRequirement,
                          interaction: Option<&EntryInteraction<'_>>|
     -> Result<()> {
        let (expected_origin, location) = match (declaration, interaction) {
            (Declaration::Active, None) => (InputReferenceOrigin::Active, None),
            (Declaration::Consumed { .. }, Some(input)) => (InputReferenceOrigin::Consumed(input.id()), Some(input.location())),
            (Declaration::Observed { .. }, Some(input)) => (InputReferenceOrigin::Observed(input.id()), Some(input.location())),
            _ => return Err(missing("input interaction")),
        };
        if requirement.origin != expected_origin || requirement.root_binding != declaration.local() || requirement.location != location
        {
            return Err(missing("matching input requirement"));
        }
        let target = layout.target(&requirement.target).ok_or_else(|| missing("input physical layout"))?;
        let (origin, range, stem) = input_location(declaration, requirement, interaction)?;
        let fields = target
            .source_fields()?
            .into_iter()
            .map(|field| {
                let name = field.source().field();
                let access = match requirement.fields.get(field.source()).ok_or_else(|| missing("input field availability"))? {
                    InputFieldAvailability::Unavailable => FieldAccess::Unavailable,
                    InputFieldAvailability::Direct => {
                        let name = if matches!(origin, InputOrigin::Active) { name } else { field.sil_name() };
                        FieldAccess::Physical(name.as_bytes().to_vec())
                    }
                    InputFieldAvailability::CheckedPreimage => {
                        let spec =
                            expansion.iter().find(|spec| &spec.field_id == field.source()).ok_or_else(|| missing("preimage"))?;
                        let components = model
                            .state_by_source(&spec.memory_source)?
                            .fields
                            .iter()
                            .map(|f| (f.name.as_bytes().to_vec(), hidden_state_expansion_field_name(spec, &f.name).into_bytes()))
                            .collect();
                        FieldAccess::Opened { state: state_index(&spec.memory_source)?, components }
                    }
                };
                let cache = format!("{GENERATED}{stem}_{name}_values").into_bytes();
                Ok(InputField { name: name.as_bytes().to_vec(), access, cache })
            })
            .collect::<Result<Vec<_>>>()?;
        input_bindings.add(declaration, env.inputs.len())?;
        env.inputs.push(Input {
            state: state_index(target.source())?,
            authored: !model.is_implicit_state(target.source()),
            origin,
            fields,
            range,
        });
        Ok(())
    };
    read_input(Declaration::Active, input_plan.active(), None)?;
    let current_inputs = resolved.current().inputs();
    if source.consumes.len() != current_inputs.len() {
        return Err(missing("consumed input declarations"));
    }
    for (index, (consume, interaction)) in source.consumes.iter().zip(current_inputs).enumerate() {
        let id = InteractionId::CurrentInput(index);
        if interaction.id() != id || !matches!(interaction.source(), InteractionSource::Consume(decl) if std::ptr::eq(decl, consume)) {
            return Err(missing("consumed input declaration"));
        }
        let local = *bindings.entry_consumes.get(&(entry.index, index)).ok_or_else(|| missing("consumed input binding"))?;
        read_input(Declaration::Consumed { local, handle: &consume.name }, input_plan.consumed(id)?, Some(interaction))?;
    }
    for (observe, clause) in source.observes.iter().enumerate() {
        let group = resolved.group(CovenantGroupId::Existing(observe)).ok_or_else(|| missing("observed input group"))?;
        if !group.observe().is_some_and(|decl| std::ptr::eq(decl, clause)) || group.inputs().len() != clause.inputs.len() {
            return Err(missing("observed input declarations"));
        }
        let local = *bindings.entry_observes.get(&(entry.index, observe)).ok_or_else(|| missing("observed input root binding"))?;
        for (input, (member, interaction)) in clause.inputs.iter().zip(group.inputs()).enumerate() {
            let id = InteractionId::ObservedInput { observe, input };
            if interaction.id() != id
                || !matches!(interaction.source(), InteractionSource::ObserveInput(decl) if std::ptr::eq(decl, member))
            {
                return Err(missing("observed input declaration"));
            }
            read_input(
                Declaration::Observed { local, group: &clause.name, member: &member.name },
                input_plan.observed(id)?,
                Some(interaction),
            )?;
        }
    }
    env.input_sites = input_bindings.sites(model.resolution, entry);

    let nodes = model.resolution.nodes();
    let position = |site| {
        let node = nodes.node(site);
        match node.origin {
            Origin::Authored { start, end, .. }
                if node.address.owner == entry.actor && node.address.root == RootSlot::Entry(entry.index) =>
            {
                Some((start, end))
            }
            _ => None,
        }
    };
    for (site, binding) in &bindings.sites {
        let Some(location) = position(*site) else { continue };
        match binding {
            Binding::Local(local) => env.locals.push((location, local.index)),
            Binding::Source(ResolvedName::Declaration(id))
                if id.kind() == SymbolKind::State && nodes.node(*site).reference_role == Some(ReferenceRole::Type) =>
            {
                let source = model.source_state_id_by_decl(*id)?;
                env.type_sites.push((location.0, state_index(&source)?));
            }
            _ => {}
        }
    }
    for (site, field) in &model.types.actor_field_uses {
        if let Some(location) = position(*site) {
            env.active_fields.push((location, field.field().as_bytes().to_vec()));
        }
    }
    for (site, value) in &model.types.digest_operands {
        if let Some(location) = position(*site) {
            env.digest_sites.push((location, state_index(value.source())?));
        }
    }
    for ((site, index), constant) in &bindings.dimension_constants {
        if let Some((start, _)) = position(*site) {
            let name = model.types.display_names.get(constant).ok_or_else(|| missing("array bound name"))?;
            env.dimensions.push(((start, *index), name.as_bytes().to_vec()));
        }
    }

    for group in resolved.groups() {
        for interaction in group.outputs() {
            let (local, member, location) = match interaction.id() {
                InteractionId::CurrentOutput(i) => {
                    (bindings.entry_emits.get(&(entry.index, i)), None, output_location(interaction, None, None)?)
                }
                InteractionId::ObservedOutput { observe, .. } => (
                    bindings.entry_observes.get(&(entry.index, observe)),
                    Some(interaction.handle().as_bytes().to_vec()),
                    output_location(interaction, group.observe().map(|d| d.name.as_str()), None)?,
                ),
                InteractionId::SpawnedOutput { spawn, .. } => (
                    bindings.entry_spawns.get(&(entry.index, spawn)),
                    Some(interaction.handle().as_bytes().to_vec()),
                    output_location(interaction, None, group.spawn().map(|d| d.name.as_str()))?,
                ),
                _ => continue,
            };
            env.outputs.push(Output { local: local.ok_or_else(|| missing("output binding"))?.index, member, location });
        }
    }
    Ok(env)
}

fn input_location(
    declaration: Declaration<'_>,
    requirement: &InputReferenceRequirement,
    interaction: Option<&EntryInteraction<'_>>,
) -> Result<(InputOrigin, Option<InputRange>, String)> {
    let location = interaction.map(EntryInteraction::location);
    let (stem, index) = match (declaration, interaction.map(EntryInteraction::id)) {
        (Declaration::Active, _) => return Ok((InputOrigin::Active, None, String::new())),
        (Declaration::Consumed { handle, .. }, _) => (handle.to_string(), hidden_input_idx_name(handle)),
        (Declaration::Observed { group, member, .. }, Some(InteractionId::ObservedInput { observe, input })) => {
            if location.is_some_and(InteractionLocation::is_range) {
                let stem = format!("{observe}_observed_{input}_{member}");
                let index = hidden_input_idx_name(&stem);
                (stem, index)
            } else {
                (format!("{group}_{member}"), hidden_observed_input_idx_name(group, member))
            }
        }
        _ => return Err(missing("input path")),
    };
    let range = match location {
        Some(InteractionLocation::Range { start, .. }) => {
            let (minimum, _) =
                interaction.and_then(|i| i.cardinality().range_bounds()).ok_or_else(|| missing("input range bounds"))?;
            let (current, covenant) = match declaration {
                Declaration::Consumed { .. } => (true, hidden_cov_id_name()),
                Declaration::Observed { group, .. } => (false, hidden_observe_cov_id_name(group)),
                _ => return Err(missing("input range path")),
            };
            Some(InputRange {
                position: Range { count: hidden_input_count_name(&stem).into_bytes(), minimum, start: start as i64 },
                current,
                covenant: covenant.into_bytes(),
                authored_cache: format!("{GENERATED}{stem}_authored_states").into_bytes(),
            })
        }
        _ => None,
    };
    let origin = InputOrigin::External {
        index: index.into_bytes(),
        binding: hidden_consumed_input_state_name(&stem).into_bytes(),
        reads_state: !matches!(requirement.authentication, InputAuthentication::FixedScript(_)),
        direct_type: requirement.direct_authored_state,
    };
    Ok((origin, range, stem))
}

fn output_location(interaction: &EntryInteraction<'_>, observe: Option<&str>, spawn: Option<&str>) -> Result<OutputLocation> {
    let handle = interaction.handle();
    let InteractionLocation::Range { start, .. } = interaction.location() else {
        let index = match (observe, spawn) {
            (Some(group), None) => hidden_observed_output_idx_name(group, handle),
            (None, Some(group)) => hidden_spawn_output_idx_name(group, handle),
            _ => hidden_output_idx_name(handle),
        };
        return if matches!(interaction.source(), InteractionSource::DynamicOutput) {
            Ok(OutputLocation::Dynamic(index.into_bytes()))
        } else {
            Ok(OutputLocation::Single(index.into_bytes()))
        };
    };
    let (minimum, _) = interaction.cardinality().range_bounds().ok_or_else(|| missing("output range bounds"))?;
    let (stem, start) = match interaction.id() {
        InteractionId::CurrentOutput(_) => (handle.to_string(), start),
        InteractionId::ObservedOutput { observe, output } => (format!("{observe}_observed_output_{output}_{handle}"), start),
        InteractionId::SpawnedOutput { spawn, output } => (format!("{spawn}_spawned_output_{output}_{handle}"), 0),
        _ => return Err(missing("output location")),
    };
    let range = Range { count: hidden_output_count_name(&stem).into_bytes(), minimum, start: start as i64 };
    match (observe, spawn) {
        (Some(group), None) => Ok(OutputLocation::Observed { range, covenant: hidden_observe_cov_id_name(group).into_bytes() }),
        (None, Some(_)) => Ok(OutputLocation::Spawned { range, indices: format!("{GENERATED}{stem}_output_indices").into_bytes() }),
        _ => Ok(OutputLocation::Authorized(range)),
    }
}

fn packing(ty: &TypeRef) -> Packing {
    if ty.is_actor_type() {
        return Packing::Bytes;
    }
    match (ty.name.as_str(), ty.array) {
        ("int", None) => Packing::Int,
        ("temporal", None) => Packing::Temporal,
        ("bool", None) => Packing::Bool,
        ("byte", None | Some(ArrayDim::Fixed(_))) | ("pubkey" | "sig" | "datasig" | "cov_id" | "p2sh", None) => Packing::Bytes,
        _ => Packing::Unsupported,
    }
}

fn missing(fact: &str) -> ArgentError {
    ArgentError::new(format!("missing {fact} for entry access validation"))
}
