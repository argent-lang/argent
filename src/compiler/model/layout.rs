//! Typed source, storage, and physical state layout plans.

use std::collections::{BTreeMap, BTreeSet};

use crate::compiler::naming::to_snake;
use crate::compiler::syntax::lexer::RESERVED_GENERATED_PREFIX;
use crate::compiler::syntax::node::{DeclId, EntryId, RootSlot};
use crate::compiler::syntax::word;
use crate::compiler::syntax::{ArrayDim, TypeRef};
use crate::error::{ArgentError, Result};

use super::link::DeclarationOrigin;
use super::types::ResolvedTypeBase;
use super::{
    AppCompilationContext, InteractionSource, RouteFamily, RouteRootLeaf, StaticActorId, observed_open_state_for_decl,
    spawn_target_state,
};

#[cfg(test)]
mod tests;

/// Nominal source-state identity; names are retained for artifact and Sil rendering.
#[derive(Clone, Debug)]
pub(crate) struct SourceStateId {
    identity: StateIdentity,
    name: String,
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum StateIdentity {
    Source(DeclarationOrigin),
}

impl PartialEq for SourceStateId {
    fn eq(&self, other: &Self) -> bool {
        self.identity == other.identity
    }
}

impl Eq for SourceStateId {}

impl PartialOrd for SourceStateId {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for SourceStateId {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.identity.cmp(&other.identity)
    }
}

impl SourceStateId {
    pub(crate) fn from_origin(name: impl Into<String>, origin: DeclarationOrigin) -> Self {
        Self { identity: StateIdentity::Source(origin), name: name.into() }
    }

    pub(crate) fn as_str(&self) -> &str {
        &self.name
    }
}

/// Identity of one storage payload declaration.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) struct StorageStateId(SourceStateId);

/// A bound actor identity with its stable actor label for Sil and artifacts.
#[derive(Clone, Debug)]
pub(crate) struct CompiledActorId {
    identity: StaticActorId,
    actor: String,
}

impl PartialEq for CompiledActorId {
    fn eq(&self, other: &Self) -> bool {
        self.identity == other.identity
    }
}

impl Eq for CompiledActorId {}

impl PartialOrd for CompiledActorId {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for CompiledActorId {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.identity.cmp(&other.identity)
    }
}

impl CompiledActorId {
    pub(crate) fn identity(&self) -> &StaticActorId {
        &self.identity
    }

    pub(crate) fn actor(&self) -> &str {
        &self.actor
    }
}

/// Stable identity of a source field.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) struct SourceFieldId {
    state: SourceStateId,
    field: String,
}

impl SourceFieldId {
    pub(crate) fn new(state: SourceStateId, field: impl Into<String>) -> Self {
        Self { state, field: field.into() }
    }

    pub(crate) fn state(&self) -> &SourceStateId {
        &self.state
    }

    pub(crate) fn field(&self) -> &str {
        &self.field
    }
}

/// Stable identity of a storage payload field.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) struct StorageFieldId {
    state: StorageStateId,
    field: String,
}

impl StorageFieldId {
    pub(crate) fn state(&self) -> &SourceStateId {
        &self.state.0
    }

    pub(crate) fn field(&self) -> &str {
        &self.field
    }
}

/// Compiler-owned meaning carried by one generated physical field.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum GeneratedFieldId {
    Template(CompiledActorId),
    RouteFamilyDigest { app: String, family: String },
    RouteFamilyTable { app: String, family: String, actors: Vec<CompiledActorId> },
}

/// Stable identity of one field in a physical state layout.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum PhysicalFieldId {
    Generated(GeneratedFieldId),
    Storage(StorageFieldId),
}

/// SIL field encoding and its fixed physical width.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct LayoutField {
    id: PhysicalFieldId,
    sil_name: String,
    ty: TypeRef,
    sil_type: String,
    packed_len: usize,
}

impl LayoutField {
    pub(crate) fn id(&self) -> &PhysicalFieldId {
        &self.id
    }

    pub(crate) fn sil_name(&self) -> &str {
        &self.sil_name
    }

    pub(crate) fn ty(&self) -> &TypeRef {
        &self.ty
    }

    pub(crate) fn sil_type(&self) -> &str {
        &self.sil_type
    }
}

/// Ordered physical fields accepted by a SIL state builtin.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PhysicalStateLayout {
    fields: Vec<LayoutField>,
}

impl PhysicalStateLayout {
    pub(crate) fn fields(&self) -> &[LayoutField] {
        &self.fields
    }

    pub(crate) fn field(&self, id: &PhysicalFieldId) -> Option<&LayoutField> {
        self.fields.iter().find(|field| field.id() == id)
    }

    /// Compare field meaning and SIL encoding, not just byte widths or names.
    pub(crate) fn is_sil_compatible_with(&self, other: &Self) -> bool {
        self.fields.len() == other.fields.len()
            && self
                .fields
                .iter()
                .zip(&other.fields)
                .all(|(left, right)| left.id == right.id && left.sil_type == right.sil_type && left.packed_len == right.packed_len)
    }
}

/// Authored fields belonging to one nominal source state.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct SourceStateLayout {
    id: SourceStateId,
    fields: Vec<(SourceFieldId, TypeRef)>,
}

/// Fixed-width fields stored for one source state.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct StorageStateLayout {
    id: StorageStateId,
    fields: Vec<(StorageFieldId, TypeRef, usize)>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum SourceFieldLowering {
    Identity { source: SourceFieldId, storage: StorageFieldId },
    Digest { source: SourceFieldId, storage: StorageFieldId, expanded_state: SourceStateId },
    Virtual { storage: StorageFieldId },
}

/// Typed source-to-storage relation for one nominal source state.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum SourceStorageRelation {
    Identity { fields: Vec<SourceFieldLowering> },
    Expanded { fields: Vec<SourceFieldLowering> },
    Abstract { fields: Vec<SourceFieldLowering> },
}

impl SourceStorageRelation {
    pub(crate) fn is_identity(&self) -> bool {
        matches!(self, Self::Identity { .. })
    }

    pub(crate) fn has_virtual_fields(&self) -> bool {
        self.fields().iter().any(|field| matches!(field, SourceFieldLowering::Virtual { .. }))
    }

    pub(crate) fn fields(&self) -> &[SourceFieldLowering] {
        match self {
            Self::Identity { fields } | Self::Expanded { fields } | Self::Abstract { fields } => fields,
        }
    }
}

impl SourceFieldLowering {
    pub(crate) fn source(&self) -> Option<&SourceFieldId> {
        match self {
            Self::Identity { source, .. } | Self::Digest { source, .. } => Some(source),
            Self::Virtual { .. } => None,
        }
    }

    pub(crate) fn storage(&self) -> &StorageFieldId {
        match self {
            Self::Identity { storage, .. } | Self::Digest { storage, .. } | Self::Virtual { storage } => storage,
        }
    }

    fn is_identity(&self) -> bool {
        matches!(self, Self::Identity { .. })
    }

    pub(crate) fn expanded_state(&self) -> Option<&SourceStateId> {
        match self {
            Self::Identity { .. } | Self::Virtual { .. } => None,
            Self::Digest { expanded_state, .. } => Some(expanded_state),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct StoragePhysicalField {
    storage: StorageFieldId,
    physical: PhysicalFieldId,
}

/// Typed storage-to-physical relation for one actor-context target.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum StoragePhysicalRelation {
    Identity { storage_to_physical: Vec<StoragePhysicalField> },
    Augmented { generated_fields: Vec<GeneratedFieldId>, storage_to_physical: Vec<StoragePhysicalField> },
}

impl StoragePhysicalRelation {
    pub(crate) fn is_identity(&self) -> bool {
        matches!(self, Self::Identity { .. })
    }

    pub(crate) fn generated_fields(&self) -> &[GeneratedFieldId] {
        match self {
            Self::Identity { .. } => &[],
            Self::Augmented { generated_fields, .. } => generated_fields,
        }
    }

    pub(crate) fn physical_field(&self, storage: &StorageFieldId) -> Option<&PhysicalFieldId> {
        let fields = match self {
            Self::Identity { storage_to_physical } | Self::Augmented { storage_to_physical, .. } => storage_to_physical,
        };
        fields.iter().find_map(|field| (&field.storage == storage).then_some(&field.physical))
    }
}

/// Stable lookup key for a concrete actor or dynamic target capability.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum PhysicalTargetId {
    Actor(CompiledActorId),
    OpenState(SourceStateId),
    ActorDomain { state: SourceStateId, actors: Vec<CompiledActorId> },
}

/// Contract-local SIL spelling category selected for a state value.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum SilStateType {
    State,
    Source(SourceStateId),
    StoragePhysical(SourceStateId),
    TargetPhysical(PhysicalTargetId),
}

/// One authored field's stable projection into a target physical layout.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct SourcePhysicalField {
    source: SourceFieldId,
    physical: PhysicalFieldId,
    sil_name: String,
    identity: bool,
}

impl SourcePhysicalField {
    pub(crate) fn source(&self) -> &SourceFieldId {
        &self.source
    }

    pub(crate) fn physical(&self) -> &PhysicalFieldId {
        &self.physical
    }

    pub(crate) fn sil_name(&self) -> &str {
        &self.sil_name
    }

    pub(crate) fn is_identity(&self) -> bool {
        self.identity
    }
}

/// One contract-local authored representation decision.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct SourceRepresentationPlan {
    source: SourceStateId,
    source_to_storage: SourceStorageRelation,
    sil_type: SilStateType,
}

impl SourceRepresentationPlan {
    pub(crate) fn source_to_storage(&self) -> &SourceStorageRelation {
        &self.source_to_storage
    }

    pub(crate) fn sil_type(&self) -> &SilStateType {
        &self.sil_type
    }
}

/// One target's physical layout and conservative contract-local SIL type.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct TargetPhysicalPlan {
    id: PhysicalTargetId,
    source: SourceStateId,
    source_to_storage: SourceStorageRelation,
    storage_to_physical: StoragePhysicalRelation,
    physical: PhysicalStateLayout,
    sil_type: SilStateType,
    active_compatible: bool,
}

impl TargetPhysicalPlan {
    pub(crate) fn id(&self) -> &PhysicalTargetId {
        &self.id
    }

    pub(crate) fn source(&self) -> &SourceStateId {
        &self.source
    }

    pub(crate) fn source_to_storage(&self) -> &SourceStorageRelation {
        &self.source_to_storage
    }

    pub(crate) fn storage_to_physical(&self) -> &StoragePhysicalRelation {
        &self.storage_to_physical
    }

    pub(crate) fn physical(&self) -> &PhysicalStateLayout {
        &self.physical
    }

    pub(crate) fn sil_type(&self) -> &SilStateType {
        &self.sil_type
    }

    pub(crate) fn active_compatible(&self) -> bool {
        self.active_compatible
    }

    /// Nominal identity remains separate from physical compatibility.
    /// Resolve authored fields through both layout relations without positions.
    pub(crate) fn source_fields(&self) -> Result<Vec<SourcePhysicalField>> {
        self.source_to_storage
            .fields()
            .iter()
            .filter_map(|field| {
                let source = field.source()?;
                Some((field, source))
            })
            .map(|(field, source)| {
                let physical = self.storage_to_physical.physical_field(field.storage()).ok_or_else(|| {
                    ArgentError::new(format!(
                        "source field `{}.{}` has no physical target mapping",
                        source.state().as_str(),
                        source.field()
                    ))
                })?;
                let layout_field = self.physical.field(physical).ok_or_else(|| {
                    ArgentError::new(format!(
                        "source field `{}.{}` maps outside its physical target layout",
                        source.state().as_str(),
                        source.field()
                    ))
                })?;
                Ok(SourcePhysicalField {
                    source: source.clone(),
                    physical: physical.clone(),
                    sil_name: layout_field.sil_name().to_string(),
                    identity: field.is_identity(),
                })
            })
            .collect()
    }
}

/// Output-only SIL type selection for one physical target identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct OutputPhysicalTypePlan {
    target: PhysicalTargetId,
    canonical_target: PhysicalTargetId,
    sil_type: SilStateType,
}

impl OutputPhysicalTypePlan {
    pub(crate) fn target(&self) -> &PhysicalTargetId {
        &self.target
    }

    /// Target owning the named type when the active `State` is not selected.
    pub(crate) fn canonical_target(&self) -> &PhysicalTargetId {
        &self.canonical_target
    }

    pub(crate) fn sil_type(&self) -> &SilStateType {
        &self.sil_type
    }
}

/// Active source, storage, and physical layouts for one emitted contract.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ContractStateLayout {
    actor: CompiledActorId,
    source: SourceStateLayout,
    storage: StorageStateLayout,
    physical: PhysicalStateLayout,
    source_to_storage: SourceStorageRelation,
    storage_to_physical: StoragePhysicalRelation,
}

impl ContractStateLayout {
    pub(crate) fn physical(&self) -> &PhysicalStateLayout {
        &self.physical
    }
}

/// Immutable state lowering environment owned by one emitted contract.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ContractStateLowering {
    active: ContractStateLayout,
    source_representations: BTreeMap<SourceStateId, SourceRepresentationPlan>,
    target_physical: BTreeMap<PhysicalTargetId, TargetPhysicalPlan>,
    output_physical_types: BTreeMap<PhysicalTargetId, OutputPhysicalTypePlan>,
    actor_targets: BTreeMap<StaticActorId, PhysicalTargetId>,
}

impl ContractStateLowering {
    pub(crate) fn active(&self) -> &ContractStateLayout {
        &self.active
    }

    pub(crate) fn source_representation(&self, source: &SourceStateId) -> Option<&SourceRepresentationPlan> {
        self.source_representations.get(source)
    }

    pub(crate) fn source_representations(&self) -> &BTreeMap<SourceStateId, SourceRepresentationPlan> {
        &self.source_representations
    }

    pub(crate) fn output_physical_types(&self) -> impl Iterator<Item = &OutputPhysicalTypePlan> {
        self.output_physical_types.values()
    }

    pub(crate) fn target_physical_plans(&self) -> impl Iterator<Item = &TargetPhysicalPlan> {
        self.target_physical.values()
    }

    pub(crate) fn target(&self, id: &PhysicalTargetId) -> Option<&TargetPhysicalPlan> {
        self.target_physical.get(id)
    }

    pub(crate) fn target_for_actor(&self, actor: &StaticActorId) -> Option<&TargetPhysicalPlan> {
        self.actor_targets.get(actor).and_then(|id| self.target(id))
    }

    pub(crate) fn open_state_target(&self, state: &SourceStateId) -> Option<&TargetPhysicalPlan> {
        self.target(&PhysicalTargetId::OpenState(state.clone()))
    }

    pub(crate) fn output_type_for_actor(&self, actor: &StaticActorId) -> Option<&OutputPhysicalTypePlan> {
        self.actor_targets.get(actor).and_then(|id| self.output_physical_types.get(id))
    }

    pub(crate) fn output_type_for_open_state(&self, state: &SourceStateId) -> Option<&OutputPhysicalTypePlan> {
        self.output_physical_types.get(&PhysicalTargetId::OpenState(state.clone()))
    }

    pub(crate) fn output_type_for_actor_domain(
        &self,
        state: &SourceStateId,
        actors: &[StaticActorId],
    ) -> Option<&OutputPhysicalTypePlan> {
        let actors = actors
            .iter()
            .map(|actor| match self.actor_targets.get(actor)? {
                PhysicalTargetId::Actor(actor) => Some(actor.clone()),
                PhysicalTargetId::OpenState(_) | PhysicalTargetId::ActorDomain { .. } => None,
            })
            .collect::<Option<Vec<_>>>()?;
        self.output_physical_types.get(&PhysicalTargetId::ActorDomain { state: state.clone(), actors })
    }
}

/// Build every emitted contract's plan from validated state and route facts.
pub(crate) fn build_contract_state_lowerings(model: &AppCompilationContext<'_>) -> Result<BTreeMap<DeclId, ContractStateLowering>> {
    model.app_actors.iter_with_ids().map(|(id, _)| build_contract_state_lowering(id, model).map(|plan| (id, plan))).collect()
}

fn build_contract_state_lowering(active_actor: DeclId, model: &AppCompilationContext<'_>) -> Result<ContractStateLowering> {
    let active_id = compiled_actor_id(active_actor, model)?;
    let active_state =
        model.types.actor_states.get(&active_actor).ok_or_else(|| ArgentError::new("selected actor has no bound state"))?;
    let active_source = model.source_state_id_by_decl(*active_state)?;
    let (active_source_layout, active_storage, active_source_to_storage) = state_layouts(&active_source, model)?;
    let (active_physical, active_storage_to_physical) = actor_physical_layout(active_actor, &active_storage, model)?;
    let active = ContractStateLayout {
        actor: active_id,
        source: active_source_layout,
        storage: active_storage,
        physical: active_physical.clone(),
        source_to_storage: active_source_to_storage,
        storage_to_physical: active_storage_to_physical,
    };

    let mut source_representations = BTreeMap::new();
    for source in model.state_sources() {
        if source_representations.contains_key(source) {
            continue;
        }
        let (_, _, source_to_storage) = state_layouts(source, model)?;
        let sil_type = if *source == active_source && source_to_storage.is_identity() && active.storage_to_physical.is_identity() {
            SilStateType::State
        } else {
            SilStateType::Source(source.clone())
        };
        source_representations
            .insert(source.clone(), SourceRepresentationPlan { source: source.clone(), source_to_storage, sil_type });
    }

    let mut target_physical = BTreeMap::new();
    let mut canonical_domain_targets = BTreeMap::new();
    let mut actor_targets = BTreeMap::new();
    for id in model.static_actor_ids() {
        let plan = concrete_target_plan(&id, active_actor, &active_physical, model)?;
        actor_targets.insert(id, plan.id.clone());
        target_physical.insert(plan.id.clone(), plan);
    }

    for source in dynamic_source_states(active_actor, model)? {
        let plan = open_state_target_plan(source, &active_physical, model)?;
        target_physical.insert(plan.id.clone(), plan);
    }

    let actor = model.actor_by_decl(active_actor)?;
    for (index, entry) in actor.entries.iter().enumerate() {
        for selector in model.entry_model_by_id(EntryId { actor: active_actor, index })?.template_selectors().values() {
            let variant_ids = selector
                .variant_actor_ids()?
                .iter()
                .map(|variant| {
                    actor_targets.get(variant).cloned().ok_or_else(|| ArgentError::new("selector target has no physical state plan"))
                })
                .collect::<Result<Vec<_>>>()?;
            let id = PhysicalTargetId::ActorDomain { state: selector.source_state(model)?, actors: actor_ids(&variant_ids)? };
            if target_physical.contains_key(&id) {
                continue;
            }
            let (plan, canonical_target) =
                canonical_domain_plan(&id, &variant_ids, &active_physical, &target_physical).map_err(|err| {
                    ArgentError::new(format!(
                        "entry `{}::{}` actor selector `{}` has incompatible target layouts: {err}",
                        actor.name, entry.name, selector.name
                    ))
                })?;
            canonical_domain_targets.insert(id.clone(), canonical_target);
            target_physical.insert(id, plan);
        }
    }

    let output_physical_types = target_physical
        .iter()
        .map(|(id, target)| {
            let canonical_target = canonical_domain_targets.get(id).unwrap_or(id).clone();
            let sil_type = if target.active_compatible() {
                SilStateType::State
            } else {
                target_physical.get(&canonical_target).expect("output canonical target retains its physical plan").sil_type().clone()
            };
            (id.clone(), OutputPhysicalTypePlan { target: id.clone(), canonical_target, sil_type })
        })
        .collect();

    Ok(ContractStateLowering { active, source_representations, target_physical, output_physical_types, actor_targets })
}

fn compiled_actor_id(id: DeclId, model: &AppCompilationContext<'_>) -> Result<CompiledActorId> {
    let actor = model.actor_by_decl(id)?;
    Ok(CompiledActorId { identity: StaticActorId::InApp(id), actor: actor.name.clone() })
}

fn actor_ids(targets: &[PhysicalTargetId]) -> Result<Vec<CompiledActorId>> {
    targets
        .iter()
        .map(|target| match target {
            PhysicalTargetId::Actor(actor) => Ok(actor.clone()),
            PhysicalTargetId::OpenState(_) | PhysicalTargetId::ActorDomain { .. } => {
                Err(ArgentError::new("actor domain contains a non-actor target"))
            }
        })
        .collect()
}

fn state_layouts(
    source: &SourceStateId,
    model: &AppCompilationContext<'_>,
) -> Result<(SourceStateLayout, StorageStateLayout, SourceStorageRelation)> {
    let state = model.state_by_source(source)?;
    let storage = model.storage_state_by_source(source)?;
    let storage_id = StorageStateId(model.storage_source_id(source).clone());
    let digest_states = state
        .expansion
        .as_ref()
        .map(|expansion| {
            expansion
                .digests
                .iter()
                .enumerate()
                .map(|(index, digest)| (digest.field.as_str(), (index, digest.state.as_str())))
                .collect::<BTreeMap<_, _>>()
        })
        .unwrap_or_default();

    let mut source_fields = Vec::new();
    let mut storage_fields = Vec::new();
    let mut lowering = Vec::new();
    let mut has_virtual = false;
    for (index, field) in storage.fields.iter().enumerate() {
        let storage_field = StorageFieldId { state: storage_id.clone(), field: field.name.clone() };
        storage_fields.push((
            storage_field.clone(),
            field.ty.clone(),
            packed_layout_field_len(&field.ty, &storage_id.0, index, &field.name, model)?,
        ));
        match digest_states.get(field.name.as_str()) {
            Some((digest_index, expanded)) => {
                let source_field = SourceFieldId::new(source.clone(), field.name.clone());
                source_fields.push((source_field.clone(), TypeRef::new((*expanded).to_string())));
                lowering.push(SourceFieldLowering::Digest {
                    source: source_field,
                    storage: storage_field,
                    expanded_state: if let Some(owner) = model.state_decl_id_by_source(source) {
                        model.source_state_id_by_decl(model.bound_state_use(owner, RootSlot::DigestState(*digest_index))?)?
                    } else {
                        model.source_state_id(expanded)?
                    },
                });
            }
            None if field.virtual_slot => {
                has_virtual = true;
                lowering.push(SourceFieldLowering::Virtual { storage: storage_field });
            }
            None => {
                let source_field = SourceFieldId::new(source.clone(), field.name.clone());
                source_fields.push((source_field.clone(), field.ty.clone()));
                lowering.push(SourceFieldLowering::Identity { source: source_field, storage: storage_field });
            }
        }
    }

    let relation = if state.expansion.is_some() {
        SourceStorageRelation::Expanded { fields: lowering }
    } else if has_virtual {
        SourceStorageRelation::Abstract { fields: lowering }
    } else {
        SourceStorageRelation::Identity { fields: lowering }
    };
    Ok((
        SourceStateLayout { id: source.clone(), fields: source_fields },
        StorageStateLayout { id: storage_id, fields: storage_fields },
        relation,
    ))
}

fn actor_physical_layout(
    actor: DeclId,
    storage: &StorageStateLayout,
    model: &AppCompilationContext<'_>,
) -> Result<(PhysicalStateLayout, StoragePhysicalRelation)> {
    physical_layout(storage, generated_fields_for_actor(actor, model)?)
}

fn physical_layout(
    storage: &StorageStateLayout,
    generated: Vec<(GeneratedFieldId, String, TypeRef)>,
) -> Result<(PhysicalStateLayout, StoragePhysicalRelation)> {
    let generated_ids = generated.iter().map(|(id, _, _)| id.clone()).collect::<Vec<_>>();
    let mut fields = generated
        .into_iter()
        .map(|(id, sil_name, ty)| {
            Ok(LayoutField {
                id: PhysicalFieldId::Generated(id),
                sil_name,
                sil_type: lower_layout_type(&ty),
                packed_len: packed_field_len(&ty)?,
                ty,
            })
        })
        .collect::<Result<Vec<_>>>()?;
    let mut storage_to_physical = Vec::new();
    for (storage_id, ty, packed_len) in &storage.fields {
        let physical_id = PhysicalFieldId::Storage(storage_id.clone());
        fields.push(LayoutField {
            id: physical_id.clone(),
            sil_name: storage_id.field.clone(),
            ty: ty.clone(),
            sil_type: lower_layout_type(ty),
            packed_len: *packed_len,
        });
        storage_to_physical.push(StoragePhysicalField { storage: storage_id.clone(), physical: physical_id });
    }
    let relation = if generated_ids.is_empty() {
        StoragePhysicalRelation::Identity { storage_to_physical }
    } else {
        StoragePhysicalRelation::Augmented { generated_fields: generated_ids, storage_to_physical }
    };
    Ok((PhysicalStateLayout { fields }, relation))
}

fn concrete_target_plan(
    actor: &StaticActorId,
    active_actor: DeclId,
    active_physical: &PhysicalStateLayout,
    model: &AppCompilationContext<'_>,
) -> Result<TargetPhysicalPlan> {
    let source = model.static_actor_source_state(actor)?;
    let (_, storage, source_to_storage) = state_layouts(&source, model)?;
    let (actor_id, physical, storage_to_physical) = match actor {
        StaticActorId::InApp(id) => {
            let name = &model.actor_by_decl(*id)?.name;
            let (physical, relation) = actor_physical_layout(*id, &storage, model)?;
            (CompiledActorId { identity: StaticActorId::InApp(*id), actor: name.clone() }, physical, relation)
        }
        StaticActorId::Linked(id) => {
            let (physical, relation) = physical_layout(&storage, Vec::new())?;
            (CompiledActorId { identity: StaticActorId::Linked(id.clone()), actor: id.actor.clone() }, physical, relation)
        }
    };
    let id = PhysicalTargetId::Actor(actor_id);
    let sil_type = if matches!(actor, StaticActorId::InApp(id) if *id == active_actor) {
        SilStateType::State
    } else {
        conservative_named_type(&id, &source, &source_to_storage, &storage_to_physical)
    };
    let active_compatible = physical.is_sil_compatible_with(active_physical);
    Ok(TargetPhysicalPlan { id, source, source_to_storage, storage_to_physical, physical, sil_type, active_compatible })
}

fn open_state_target_plan(
    source: SourceStateId,
    active_physical: &PhysicalStateLayout,
    model: &AppCompilationContext<'_>,
) -> Result<TargetPhysicalPlan> {
    let (_, storage, source_to_storage) = state_layouts(&source, model)?;
    let (physical, storage_to_physical) = physical_layout(&storage, Vec::new())?;
    let id = PhysicalTargetId::OpenState(source.clone());
    let sil_type = conservative_named_type(&id, &source, &source_to_storage, &storage_to_physical);
    let active_compatible = physical.is_sil_compatible_with(active_physical);
    Ok(TargetPhysicalPlan { id, source, source_to_storage, storage_to_physical, physical, sil_type, active_compatible })
}

fn canonical_domain_plan(
    id: &PhysicalTargetId,
    variants: &[PhysicalTargetId],
    active_physical: &PhysicalStateLayout,
    plans: &BTreeMap<PhysicalTargetId, TargetPhysicalPlan>,
) -> Result<(TargetPhysicalPlan, PhysicalTargetId)> {
    let first_id = variants.first().ok_or_else(|| ArgentError::new("actor domain has no variants"))?;
    let first = plans.get(first_id).ok_or_else(|| ArgentError::new("actor domain variant has no physical plan"))?;
    for variant in &variants[1..] {
        let candidate = plans.get(variant).ok_or_else(|| ArgentError::new("actor domain variant has no physical plan"))?;
        if candidate.source != first.source {
            return Err(ArgentError::new(format!(
                "source state `{}` differs from `{}`",
                candidate.source.as_str(),
                first.source.as_str()
            )));
        }
        if !candidate.physical.is_sil_compatible_with(&first.physical) {
            return Err(ArgentError::new("variants do not share one semantic physical layout"));
        }
    }
    let sil_type = conservative_named_type(id, &first.source, &first.source_to_storage, &first.storage_to_physical);
    Ok((
        TargetPhysicalPlan {
            id: id.clone(),
            source: first.source.clone(),
            source_to_storage: first.source_to_storage.clone(),
            storage_to_physical: first.storage_to_physical.clone(),
            physical: first.physical.clone(),
            sil_type,
            active_compatible: first.physical.is_sil_compatible_with(active_physical),
        },
        first_id.clone(),
    ))
}

fn conservative_named_type(
    id: &PhysicalTargetId,
    source: &SourceStateId,
    source_to_storage: &SourceStorageRelation,
    storage_to_physical: &StoragePhysicalRelation,
) -> SilStateType {
    if !storage_to_physical.is_identity() {
        SilStateType::TargetPhysical(id.clone())
    } else if !source_to_storage.is_identity() {
        SilStateType::StoragePhysical(source.clone())
    } else {
        SilStateType::Source(source.clone())
    }
}

fn dynamic_source_states(actor_id: DeclId, model: &AppCompilationContext<'_>) -> Result<BTreeSet<SourceStateId>> {
    let actor = model.actor_by_decl(actor_id)?;
    let mut states = BTreeSet::new();
    let active_state = model.types.actor_states.get(&actor_id).ok_or_else(|| ArgentError::new("selected actor has no bound state"))?;
    let active_source = model.source_state_id_by_decl(*active_state)?;
    let storage_source = model.storage_source_id(&active_source);
    let storage = model.state_by_source(storage_source)?;
    let storage_id = model
        .state_decl_id_by_source(storage_source)
        .ok_or_else(|| ArgentError::new(format!("actor `{}` storage has no bound state declaration", actor.name)))?;
    for (index, field) in storage.fields.iter().enumerate() {
        if field.ty.actor_state.is_some() {
            let ty =
                model.types.state_fields.get(&(storage_id, index)).ok_or_else(|| {
                    ArgentError::new(format!("state `{}` field `{}` has no resolved type", storage.name, field.name))
                })?;
            let ResolvedTypeBase::ActorHandle(state) = ty.base else {
                return Err(ArgentError::new(format!("state `{}` field `{}` has no bound actor state", storage.name, field.name)));
            };
            states.insert(model.source_state_id_by_decl(state)?);
        }
    }
    for (entry_index, entry) in actor.entries.iter().enumerate() {
        for (param_index, param) in entry.params.iter().enumerate() {
            if param.ty.actor_state.is_some() {
                let ty = model.types.entry_params.get(&(actor_id, entry_index, param_index)).ok_or_else(|| {
                    ArgentError::new(format!("entry `{}::{}` parameter `{}` has no resolved type", actor.name, entry.name, param.name))
                })?;
                let ResolvedTypeBase::ActorHandle(state) = ty.base else {
                    return Err(ArgentError::new(format!(
                        "entry `{}::{}` parameter `{}` has no bound actor state",
                        actor.name, entry.name, param.name
                    )));
                };
                states.insert(model.source_state_id_by_decl(state)?);
            }
        }
        for state in
            model.types.local_actor_handle_states.iter().filter_map(|(local, state)| {
                (local.owner == actor_id && local.callable == RootSlot::Entry(entry_index)).then_some(state)
            })
        {
            states.insert(model.source_state_id_by_decl(*state)?);
        }
        for observe in &entry.observes {
            for observed in observe.inputs.iter().chain(&observe.outputs) {
                if model
                    .static_observed_actor_target(EntryId { actor: actor_id, index: entry_index }, actor, entry, observe, observed)?
                    .is_none()
                    && let Some(state) = observed_open_state_for_decl(
                        EntryId { actor: actor_id, index: entry_index },
                        actor,
                        entry,
                        observe,
                        observed,
                        model,
                    )?
                {
                    states.insert(state);
                }
            }
        }
        for group in model.entry_model_by_id(EntryId { actor: actor_id, index: entry_index })?.genesis_groups() {
            for interaction in group.outputs() {
                if model.resolve_static_actor_target(interaction.target()).is_some() {
                    continue;
                }
                let InteractionSource::SpawnOutput(output) = interaction.source() else {
                    unreachable!("genesis output retains its spawn declaration");
                };
                if let Some(state) = spawn_target_state(
                    EntryId { actor: actor_id, index: entry_index },
                    interaction.id(),
                    interaction.target(),
                    &output.actor,
                    actor,
                    entry,
                    model,
                )? {
                    states.insert(state);
                }
            }
        }
    }
    Ok(states)
}

fn generated_fields_for_actor(
    actor_id: DeclId,
    model: &AppCompilationContext<'_>,
) -> Result<Vec<(GeneratedFieldId, String, TypeRef)>> {
    let actor = model.actor_by_decl(actor_id)?;
    let leaves = model
        .route_leaves_by_actor
        .get(&actor_id)
        .ok_or_else(|| ArgentError::new(format!("actor `{}` has no planned route cut", actor.name)))?;
    let families = model.route_family_for_actor_id(actor_id).into_iter().collect::<Vec<_>>();
    let mut fields = Vec::new();
    if families.is_empty() {
        for actor in leaves.iter().filter_map(|leaf| match leaf {
            RouteRootLeaf::Actor(actor) => Some(actor),
            RouteRootLeaf::Family(_) => None,
        }) {
            fields.push(template_field(*actor, model)?);
        }
        for family in leaves.iter().filter_map(|leaf| match leaf {
            RouteRootLeaf::Family(family) => Some(family),
            RouteRootLeaf::Actor(_) => None,
        }) {
            let family = model
                .route_family(family)
                .ok_or_else(|| ArgentError::new(format!("route cut references unknown family `{family}`")))?;
            fields.push(route_digest_field(family, model));
        }
        return Ok(fields);
    }

    let family_actors = families.iter().flat_map(|family| family.actor_ids.iter().copied()).collect::<BTreeSet<_>>();
    let own_families = families.iter().map(|family| family.id.as_str()).collect::<BTreeSet<_>>();
    for actor in leaves.iter().filter_map(|leaf| match leaf {
        RouteRootLeaf::Actor(actor) if !family_actors.contains(actor) => Some(actor),
        RouteRootLeaf::Actor(_) | RouteRootLeaf::Family(_) => None,
    }) {
        fields.push(template_field(*actor, model)?);
    }
    for family in leaves.iter().filter_map(|leaf| match leaf {
        RouteRootLeaf::Family(family) if !own_families.contains(family.as_str()) => Some(family),
        RouteRootLeaf::Actor(_) | RouteRootLeaf::Family(_) => None,
    }) {
        let family =
            model.route_family(family).ok_or_else(|| ArgentError::new(format!("route cut references unknown family `{family}`")))?;
        fields.push(route_digest_field(family, model));
    }
    for family in families {
        for actor in family.actor_ids.iter().filter(|id| !family.table_actor_ids.contains(id)) {
            fields.push(template_field(*actor, model)?);
        }
        fields.push(route_table_field(family, model)?);
    }
    Ok(fields)
}

fn template_field(actor: DeclId, model: &AppCompilationContext<'_>) -> Result<(GeneratedFieldId, String, TypeRef)> {
    Ok((
        GeneratedFieldId::Template(compiled_actor_id(actor, model)?),
        hidden_template_name(&model.actor_by_decl(actor)?.name),
        TypeRef::array("byte", 32),
    ))
}

fn route_digest_field(family: &RouteFamily, model: &AppCompilationContext<'_>) -> (GeneratedFieldId, String, TypeRef) {
    (
        GeneratedFieldId::RouteFamilyDigest { app: model.app_name.clone(), family: family.id.clone() },
        hidden_route_family_commitment_name(family),
        TypeRef::array("byte", 32),
    )
}

fn route_table_field(family: &RouteFamily, model: &AppCompilationContext<'_>) -> Result<(GeneratedFieldId, String, TypeRef)> {
    let actors = family.table_actor_ids.iter().map(|id| compiled_actor_id(*id, model)).collect::<Result<Vec<_>>>()?;
    Ok((
        GeneratedFieldId::RouteFamilyTable { app: model.app_name.clone(), family: family.id.clone(), actors },
        hidden_route_family_table_name(family),
        TypeRef::array("byte", family.table_byte_len()),
    ))
}

fn hidden_actor_suffix(actor: &str) -> String {
    to_snake(&actor.replace(|ch: char| !ch.is_ascii_alphanumeric() && ch != '_', "_"))
}

fn hidden_template_name(actor: &str) -> String {
    format!("{RESERVED_GENERATED_PREFIX}{}_template", hidden_actor_suffix(actor))
}

fn route_family_suffix(family: &str) -> String {
    let hub = family.strip_prefix("route_family/").and_then(|rest| rest.rsplit('/').next()).unwrap_or(family);
    to_snake(hub)
}

fn hidden_route_family_commitment_name(family: &RouteFamily) -> String {
    format!("{RESERVED_GENERATED_PREFIX}{}_routes_digest", route_family_suffix(&family.id))
}

fn hidden_route_family_table_name(family: &RouteFamily) -> String {
    format!("{RESERVED_GENERATED_PREFIX}{}_routes", route_family_suffix(&family.id))
}

/// Return the SIL spelling used by layout compatibility checks.
fn lower_layout_type(ty: &TypeRef) -> String {
    if ty.name == word::COVENANT_ID && ty.array.is_none() { "byte[32]".to_string() } else { ty.to_sil() }
}

fn packed_layout_field_len(
    ty: &TypeRef,
    owner: &SourceStateId,
    index: usize,
    field: &str,
    model: &AppCompilationContext<'_>,
) -> Result<usize> {
    packed_layout_field_len_inner(ty, owner, index, field, model, &mut BTreeSet::new())
}

fn packed_layout_field_len_inner(
    ty: &TypeRef,
    owner: &SourceStateId,
    index: usize,
    field: &str,
    model: &AppCompilationContext<'_>,
    visiting: &mut BTreeSet<SourceStateId>,
) -> Result<usize> {
    if let Ok(len) = packed_field_len(ty) {
        return Ok(len);
    }
    if ty.array.is_some() {
        return packed_field_len(ty);
    }
    let target = if let Some(owner_id) = model.state_decl_id_by_source(owner) {
        match model.types.state_fields.get(&(owner_id, index)) {
            Some(resolved) => match resolved.base {
                ResolvedTypeBase::State(state) => Some(model.source_state_id_by_decl(state)?),
                _ => None,
            },
            None => return Err(ArgentError::new(format!("state `{}` field `{field}` has no resolved type", owner.as_str()))),
        }
    } else {
        model.linked_field_sources.get(&SourceFieldId::new(owner.clone(), field)).cloned()
    };
    let Some(target) = target else { return packed_field_len(ty) };
    if !visiting.insert(target.clone()) {
        return Err(ArgentError::new(format!("recursive state field type `{}` has no fixed packed width", ty.name)));
    }
    let state = model.storage_state_by_source(&target)?;
    let storage_owner = model.storage_source_id(&target);
    let len = state.fields.iter().enumerate().try_fold(0usize, |sum, (index, field)| {
        packed_layout_field_len_inner(&field.ty, storage_owner, index, &field.name, model, visiting).and_then(|len| {
            sum.checked_add(len).ok_or_else(|| ArgentError::new(format!("state `{}` packed width overflows", ty.name)))
        })
    });
    visiting.remove(&target);
    len
}

/// Return the packed byte width of a supported state field.
pub(crate) fn packed_field_len(ty: &TypeRef) -> Result<usize> {
    if ty.is_actor_type() {
        return Ok(32);
    }
    match (ty.name.as_str(), ty.array) {
        ("int" | "temporal", None) => Ok(8),
        ("bool", None) | ("byte", None) => Ok(1),
        ("byte", Some(ArrayDim::Fixed(len))) => Ok(len),
        ("pubkey", None) | (word::COVENANT_ID, None) => Ok(32),
        ("sig", None) => Ok(65),
        ("datasig", None) => Ok(64),
        ("bytes", None) | ("string", None) | (_, Some(_)) => Err(ArgentError::new("only fixed-width scalar fields are supported")),
        (name, None) => Err(ArgentError::new(format!("unsupported type `{name}`"))),
    }
}
