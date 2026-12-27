//! Read state declarations, type bindings, physical plans, and retained Sil.

use std::collections::BTreeMap;

use argent_validator::check::schema::{
    self, Base, Dimension, FieldType, Input, Output, OutputUse, PhysicalField, Representation, SilBase, Source, SourceField, Target,
};
use silverscript_lang::ast as sil;

use crate::compiler::codegen::sil::render_sil_state_type;
use crate::compiler::model::{
    AppCompilationContext, BoundRouteActor, CovenantGroupId, InputAuthentication, InputReferenceRequirement, OutputTargetPlan,
    PhysicalFieldId, PhysicalTargetId, ResolvedSuccessor, ResolvedTypeBase, SilStateType, SourceFieldId, SourceStateId, StaticActorId,
};
use crate::compiler::syntax::{
    self,
    node::{DeclId, EntryId, RootSlot},
    word,
};
use crate::error::{ArgentError, Result};

use super::Reader;

pub(super) fn check(model: &AppCompilationContext<'_>, actor: DeclId, contract: &sil::ContractAst<'_>) -> Result<()> {
    let facts = read(model, actor)?;
    if !schema::check(&Reader::default(), &facts, &contract.structs) {
        return Err(super::diagnostic(model, argent_validator::check::Error::Actor(actor, "state struct schema mismatch")));
    }
    Ok(())
}

struct SourceFacts<'a> {
    declaration: Source,
    name: &'a [u8],
    storage_name: String,
    fields: Vec<SourceField<'a>>,
}

struct TargetFacts<'a> {
    target: Target,
    name: String,
    fields: Vec<PhysicalField<'a>>,
}

struct Facts<'a> {
    active: usize,
    active_source: usize,
    sources: Vec<SourceFacts<'a>>,
    app_state_order: Vec<usize>,
    declaration_order: Vec<usize>,
    targets: Vec<TargetFacts<'a>>,
    inputs: Vec<Input>,
    outputs: Vec<OutputUse>,
}

impl schema::Model for Facts<'_> {
    fn active(&self) -> usize {
        self.active
    }

    fn active_source(&self) -> usize {
        self.active_source
    }

    fn source_count(&self) -> usize {
        self.sources.len()
    }

    fn source(&self, index: usize) -> Source {
        self.sources[index].declaration
    }

    fn source_name(&self, index: usize) -> &[u8] {
        self.sources[index].name
    }

    fn storage_name(&self, source: usize) -> &[u8] {
        self.sources[source].storage_name.as_bytes()
    }

    fn app_state_order(&self) -> &[usize] {
        &self.app_state_order
    }

    fn declaration_order(&self) -> &[usize] {
        &self.declaration_order
    }

    fn storage_count(&self, source: usize) -> usize {
        self.sources[source].fields.len()
    }

    fn storage_field(&self, source: usize, index: usize) -> SourceField<'_> {
        self.sources[source].fields[index]
    }

    fn target_count(&self) -> usize {
        self.targets.len()
    }

    fn target(&self, index: usize) -> Target {
        self.targets[index].target
    }

    fn target_name(&self, target: usize) -> &[u8] {
        self.targets[target].name.as_bytes()
    }

    fn physical_count(&self, target: usize) -> usize {
        self.targets[target].fields.len()
    }

    fn physical_field(&self, target: usize, index: usize) -> PhysicalField<'_> {
        self.targets[target].fields[index]
    }

    fn inputs(&self) -> &[Input] {
        &self.inputs
    }

    fn output_count(&self) -> usize {
        self.outputs.len()
    }

    fn output(&self, index: usize) -> OutputUse {
        self.outputs[index]
    }
}

struct Index<'a> {
    sources: BTreeMap<&'a SourceStateId, usize>,
    targets: BTreeMap<&'a PhysicalTargetId, usize>,
}

impl Index<'_> {
    fn source(&self, source: &SourceStateId) -> Result<usize> {
        self.sources.get(source).copied().ok_or_else(|| ArgentError::new("state schema has an unbound source identity"))
    }

    fn target(&self, target: &PhysicalTargetId) -> Result<usize> {
        self.targets.get(target).copied().ok_or_else(|| ArgentError::new("state schema has an unbound physical target"))
    }

    fn representation(&self, ty: &SilStateType) -> Result<Representation> {
        Ok(match ty {
            SilStateType::State => Representation::State,
            SilStateType::Source(id) => Representation::Source(self.source(id)?),
            SilStateType::StoragePhysical(id) => Representation::Storage(self.source(id)?),
            SilStateType::TargetPhysical(id) => Representation::Target(self.target(id)?),
        })
    }

    fn input(&self, plan: &InputReferenceRequirement) -> Result<Input> {
        Ok(Input {
            target: self.target(&plan.target)?,
            fixed_script: matches!(plan.authentication, InputAuthentication::FixedScript(_)),
        })
    }

    fn output(&self, plan: &OutputTargetPlan) -> Result<Output> {
        Ok(Output {
            target: self.target(&plan.target)?,
            canonical: self.target(&plan.canonical_target)?,
            planned: self.representation(&plan.sil_type)?,
        })
    }
}

fn read<'a>(model: &'a AppCompilationContext<'_>, actor: DeclId) -> Result<Facts<'a>> {
    let lowering = model.state_lowering_by_id(actor)?;
    let index = Index {
        sources: model.state_sources().enumerate().map(|(i, id)| (id, i)).collect(),
        targets: lowering.target_physical_plans().enumerate().map(|(i, plan)| (plan.id(), i)).collect(),
    };
    let active = lowering
        .target_for_actor(&StaticActorId::InApp(actor))
        .ok_or_else(|| ArgentError::new("state schema has no active physical target"))?;
    let active = index.target(active.id())?;
    let active_decl = model.types.actor_states.get(&actor).ok_or_else(|| ArgentError::new("state schema has no active source"))?;
    let active_source = index.source(&model.source_state_id_by_decl(*active_decl)?)?;
    let mut app_state_order = Vec::new();
    for (actor, _) in model.app_actors.iter_with_ids() {
        let id = model.types.actor_states.get(&actor).ok_or_else(|| ArgentError::new("state schema has no bound actor state"))?;
        app_state_order.push(index.source(&model.source_state_id_by_decl(*id)?)?);
    }
    let mut declaration_order = Vec::new();
    for name in model.states.keys() {
        declaration_order.push(index.source(&model.source_state_id(name)?)?);
    }

    let mut sources = Vec::new();
    for source in model.state_sources() {
        let plan = lowering.source_representation(source).ok_or_else(|| ArgentError::new("state schema has no source layout"))?;
        sources.push(source_facts(model, &index, source, index.representation(plan.sil_type())?)?);
    }

    let mut targets = Vec::new();
    let mut field_ids = BTreeMap::new();
    for target in lowering.target_physical_plans() {
        let first_variant = match target.id() {
            PhysicalTargetId::ActorDomain { actors, .. } => {
                let first = actors.first().ok_or_else(|| ArgentError::new("state schema has an empty actor domain"))?;
                Some(index.target(&PhysicalTargetId::Actor(first.clone()))?)
            }
            _ => None,
        };
        // Read the spelling for this identity. The validator chooses whether
        // a target name, a storage name, or an authored name applies.
        let name = match target.id() {
            // A domain has a separate plan for its first, named variant.
            PhysicalTargetId::ActorDomain { .. } => String::new(),
            id => render_sil_state_type(&SilStateType::TargetPhysical(id.clone()))?,
        };
        let mut fields = Vec::new();
        for field in target.physical().fields() {
            let next = field_ids.len();
            let identity = *field_ids.entry(field.id()).or_insert(next);
            fields.push(PhysicalField {
                identity,
                generated: matches!(field.id(), PhysicalFieldId::Generated(_)),
                name: field.sil_name().as_bytes(),
                encoding: field.sil_type().as_bytes(),
                ty: source_type(field.ty()),
            });
        }
        targets.push(TargetFacts {
            target: Target {
                source: index.source(target.source())?,
                first_variant,
                planned: index.representation(target.sil_type())?,
            },
            name,
            fields,
        });
    }

    let mut inputs = Vec::new();
    let mut outputs = Vec::new();
    let output_plan = model.output_plan_by_id(actor)?;
    for (entry_index, _) in model.actor_by_decl(actor)?.entries.iter().enumerate() {
        let entry_id = EntryId { actor, index: entry_index };
        let entry = model.entry_model_by_id(entry_id)?;
        let entry_outputs = model.entry_output_plan_by_id(entry_id)?;
        let entry_inputs = model.input_plan_by_id(entry_id)?;
        for interaction in entry.current().inputs() {
            inputs.push(index.input(entry_inputs.consumed(interaction.id())?)?);
        }
        for group in entry.existing_groups() {
            for interaction in group.inputs() {
                inputs.push(index.input(entry_inputs.observed(interaction.id())?)?);
            }
            for interaction in group.outputs() {
                let id = entry_outputs.observed_target(interaction.id())?;
                outputs.push(OutputUse::Planned(index.output(output_plan.target(id)?)?));
            }
        }
        for group in entry.genesis_groups() {
            for interaction in group.outputs() {
                let id = entry_outputs.spawned_target(interaction.id())?;
                outputs.push(OutputUse::Planned(index.output(output_plan.target(id)?)?));
            }
        }
        for route in entry.routes() {
            let ResolvedSuccessor::Constructed { bound: Some(bound), .. } = &route.successor else { continue };
            if matches!(bound.actor_target, BoundRouteActor::Fixed(_) | BoundRouteActor::Linked(_)) {
                let target = model.route_static_target_id(route)?;
                let current = entry.route_output(route.id).is_some_and(|(group, _)| group == CovenantGroupId::Current);
                let physical =
                    lowering.target_for_actor(&target).ok_or_else(|| ArgentError::new("state schema has no static route target"))?;
                outputs.push(OutputUse::Constructed {
                    target: index.target(physical.id())?,
                    current,
                    fixed_script: model.fixed_current_target(actor, &target).is_some(),
                    output: output_plan.actor(&target).ok().map(|plan| index.output(plan)).transpose()?,
                });
            }
        }
        for selector in entry.template_selectors().values() {
            outputs.push(OutputUse::Planned(index.output(output_plan.selector(selector)?)?));
        }
    }
    Ok(Facts { active, active_source, sources, app_state_order, declaration_order, targets, inputs, outputs })
}

fn source_facts<'a>(
    model: &'a AppCompilationContext<'_>,
    index: &Index<'_>,
    source: &'a SourceStateId,
    planned: Representation,
) -> Result<SourceFacts<'a>> {
    let state = model.state_by_source(source)?;
    let storage_source = model.storage_source_id(source);
    let storage = model.state_by_source(storage_source)?;
    let mut digests = BTreeMap::new();
    if let Some(expansion) = &state.expansion {
        for (i, digest) in expansion.digests.iter().enumerate() {
            let child = match model.state_decl_id_by_source(source) {
                Some(id) => model.source_state_id_by_decl(model.bound_state_use(id, RootSlot::DigestState(i))?)?,
                None => model.source_state_id(&digest.state)?,
            };
            digests.insert(digest.field.as_str(), index.source(&child)?);
        }
    }
    let mut fields = Vec::new();
    for (i, field) in storage.fields.iter().enumerate() {
        let mut ty = source_type(&field.ty);
        let child = if let Some(storage_id) = model.state_decl_id_by_source(storage_source) {
            let bound = model
                .types
                .state_fields
                .get(&(storage_id, i))
                .ok_or_else(|| ArgentError::new("state schema has no resolved field type"))?;
            match bound.base {
                ResolvedTypeBase::State(id) => Some(index.source(&model.source_state_id_by_decl(id)?)?),
                _ => None,
            }
        } else {
            model
                .linked_field_sources
                .get(&SourceFieldId::new(storage_source.clone(), &field.name))
                .map(|child| index.source(child))
                .transpose()?
        };
        if let Some(child) = child {
            ty.base = Base::Connected(child);
        }
        fields.push(SourceField {
            name: field.name.as_bytes(),
            ty,
            virtual_slot: field.virtual_slot,
            digest: digests.get(field.name.as_str()).copied(),
        });
    }
    Ok(SourceFacts {
        declaration: Source { expanded: state.expansion.is_some(), planned },
        name: source.as_str().as_bytes(),
        storage_name: render_sil_state_type(&SilStateType::StoragePhysical(source.clone()))?,
        fields,
    })
}

fn source_type(ty: &syntax::TypeRef) -> FieldType<'_> {
    let base = if ty.is_actor_type() || matches!(ty.name.as_str(), word::COVENANT_ID | word::P2SH) {
        Base::Bytes32
    } else {
        Base::Plain(match ty.name.as_str() {
            "int" => SilBase::Int,
            "temporal" => SilBase::Temporal,
            "bool" => SilBase::Bool,
            "string" => SilBase::String,
            "pubkey" => SilBase::Pubkey,
            "sig" => SilBase::Sig,
            "datasig" => SilBase::Datasig,
            "byte" => SilBase::Byte,
            name => SilBase::Custom(name.as_bytes()),
        })
    };
    let array = ty.array.map(|dim| match dim {
        syntax::ArrayDim::Dynamic => Dimension::Dynamic,
        syntax::ArrayDim::Fixed(n) => Dimension::Fixed(n),
    });
    FieldType { base, array }
}

impl<'i> schema::Syntax for Reader<'i> {
    type Struct = sil::StructAst<'i>;
    type Field = sil::StructFieldAst<'i>;
    type Dim = sil::ArrayDim;

    fn name<'a>(&self, item: &'a Self::Struct) -> &'a [u8] {
        item.name.as_bytes()
    }

    fn fields<'a>(&self, item: &'a Self::Struct) -> &'a [Self::Field] {
        &item.fields
    }

    fn field<'a>(&self, field: &'a Self::Field) -> (&'a [u8], SilBase<'a>, &'a [Self::Dim]) {
        let base = match &field.type_ref.base {
            sil::TypeBase::Int => SilBase::Int,
            sil::TypeBase::Temporal => SilBase::Temporal,
            sil::TypeBase::Bool => SilBase::Bool,
            sil::TypeBase::String => SilBase::String,
            sil::TypeBase::Pubkey => SilBase::Pubkey,
            sil::TypeBase::Sig => SilBase::Sig,
            sil::TypeBase::Datasig => SilBase::Datasig,
            sil::TypeBase::Byte => SilBase::Byte,
            sil::TypeBase::Custom(name) => SilBase::Custom(name.as_bytes()),
            sil::TypeBase::Tuple(_) => SilBase::Tuple,
        };
        (field.name.as_bytes(), base, &field.type_ref.array_dims)
    }

    fn dimension(&self, dim: &Self::Dim) -> Dimension {
        match dim {
            sil::ArrayDim::Dynamic => Dimension::Dynamic,
            sil::ArrayDim::Inferred => Dimension::Inferred,
            sil::ArrayDim::Fixed(n) => Dimension::Fixed(*n),
            sil::ArrayDim::Constant(_) => Dimension::Constant,
        }
    }
}
