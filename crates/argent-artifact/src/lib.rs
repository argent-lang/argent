//! Argent coordination artifact layered around a portable Silverscript ABI.
//!
//! `silverscript-abi` describes how to call and serialize generated contracts.
//! This crate describes why Argent generated particular fields and witnesses:
//! actor/template identities, route plans, template receipts, runtime hidden
//! field roles, observed covenant subjects, and builder witness recipes.
//!
//! Boundary rule: do not push Argent meanings such as template tables, route
//! families, or hidden-field roles into `silverscript-abi`. Store them here as
//! metadata that points at Sil ABI contract and field names.

mod cardinality;
mod template_frames;
mod verify_spawns;

pub mod dispatch;

pub use cardinality::{ArtifactCardinalityError, MAX_ENTRY_RANGE_CARDINALITY};
pub use template_frames::{TemplateFrameLengths, TemplateFrameVerificationError};

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use serde::{Deserialize, Serialize};
use thiserror::Error;

pub use silverscript_abi::{
    ArtifactVersionError, CompiledContractArtifact, DispatchTag, DispatchTagParseError, FieldArtifact, ParamArtifact,
    RuntimeFieldArtifact, RuntimeStateArtifact, SIL_ABI_SCHEMA_VERSION, SilAbiArtifact, SilAbiVerificationError, SilContractArtifact,
    SilEntryArtifact, StateSpanArtifact, StructArtifact, TypeArtifact,
};

pub const ARTIFACT_SCHEMA_VERSION: u32 = 1;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Artifact {
    pub schema_version: u32,
    #[serde(default)]
    pub id: String,
    pub generator: GeneratorArtifact,
    pub app: String,
    #[serde(default)]
    pub dependencies: BTreeMap<String, String>,
    pub root: String,
    pub modules: Vec<String>,
    pub argent: ArgentArtifact,
    pub sil_abi: SilAbiArtifact,
}

#[derive(Debug, Error)]
pub enum ArtifactVerificationError {
    #[error(transparent)]
    Version(#[from] ArtifactVersionError),
    #[error(transparent)]
    Cardinality(#[from] ArtifactCardinalityError),
    #[error(transparent)]
    SilAbi(#[from] SilAbiVerificationError),
    #[error(transparent)]
    Structure(#[from] StructureVerificationError),
    #[error(transparent)]
    TemplateFrames(#[from] TemplateFrameVerificationError),
    #[error(transparent)]
    TemplatePlan(#[from] TemplatePlanError),
    #[error(transparent)]
    Interface(#[from] InterfaceVerificationError),
    #[error(transparent)]
    Identity(#[from] ArtifactIdentityError),
}

#[derive(Debug, Error, PartialEq, Eq)]
pub enum StructureVerificationError {
    #[error("invalid dispatch ABI: {0}")]
    InvalidDispatch(String),
    #[error("entry `{actor}::{entry}` declares `dyn script` outside an ordinary open-lineage entry")]
    InvalidDynamicOutput { actor: String, entry: String },
    #[error("entry `{actor}::{entry}` declares a `dyn script` output with an empty role name")]
    EmptyDynamicOutputName { actor: String, entry: String },
    #[error("state expansion `{state}` references unknown state `{missing}`")]
    UnknownStateExpansionTarget { state: String, missing: String },
    #[error("invalid state expansion `{state}`: {message}")]
    InvalidStateExpansion { state: String, message: String },
    #[error("actor `{actor}` ABI contract `{contract}` is invalid or missing from Sil ABI")]
    InvalidActorAbi { actor: String, contract: String },
    #[error("entry `{actor}::{entry}` ABI `{contract}::{abi_entry}` is invalid or missing from Sil ABI")]
    InvalidEntryAbi { actor: String, entry: String, contract: String, abi_entry: String },
    #[error("entry `{actor}::{entry}` generated params do not match Sil ABI entry `{abi_entry}`: {message}")]
    HiddenParamsAbiMismatch { actor: String, entry: String, abi_entry: String, message: String },
}

#[derive(Debug, Error, PartialEq, Eq)]
pub enum InterfaceVerificationError {
    #[error("exported actor interface `{actor}` does not match any local actor")]
    UnknownExportedActor { actor: String },
    #[error("missing exported actor interface for local actor `{actor}`")]
    MissingExport { actor: String },
    #[error("exported actor interface `{actor}` has unexpected id `{found}`, expected `{expected}`")]
    ExportIdMismatch { actor: String, expected: String, found: String },
    #[error("exported actor interface `{actor}` has unexpected state `{found}`, expected `{expected}`")]
    ExportStateMismatch { actor: String, expected: String, found: String },
    #[error("exported actor interface `{actor}` fingerprint mismatch: expected `{expected}`, found `{found}`")]
    ExportFingerprintMismatch { actor: String, expected: String, found: String },
    #[error("exported actor `{actor}` is missing compiled Sil contract `{actor}`")]
    MissingSilContract { actor: String },
    #[error("exported actor `{actor}` is missing template receipt")]
    MissingTemplateReceipt { actor: String },
    #[error("exported actor `{actor}` references missing state `{state}`")]
    MissingState { actor: String, state: String },
    #[error("failed to compute actor interface fingerprint for `{actor}`: {message}")]
    FingerprintCompute { actor: String, message: String },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ArgentArtifact {
    #[serde(default, skip_serializing_if = "is_false")]
    pub open_lineage: bool,
    #[serde(default)]
    pub template_plan: TemplatePlanArtifact,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub dispatch_methods: Vec<dispatch::DispatchMethod>,
    #[serde(default)]
    pub interfaces: InterfaceSetArtifact,
    pub states: BTreeMap<String, ArgentStateArtifact>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub state_expansions: BTreeMap<String, StateExpansionArtifact>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub actor_enums: BTreeMap<String, ActorEnumArtifact>,
    pub actors: BTreeMap<String, ActorArtifact>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ArgentStateArtifact {
    pub fields: Vec<ArgentFieldArtifact>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ArgentFieldArtifact {
    pub name: String,
    /// Lowered Sil type used for layout and runtime encoding.
    #[serde(rename = "type")]
    pub ty: TypeArtifact,
    /// Source type when lowering removes Argent meaning.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_type: Option<SourceTypeArtifact>,
    #[serde(rename = "virtual", default, skip_serializing_if = "is_false")]
    pub virtual_slot: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SourceTypeArtifact {
    pub name: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub array: Option<SourceArrayArtifact>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub actor_state: Option<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", content = "len", rename_all = "snake_case")]
pub enum SourceArrayArtifact {
    Dynamic,
    Fixed(usize),
}

fn is_false(value: &bool) -> bool {
    !value
}

impl Artifact {
    /// Checks the complete portable Argent artifact for internal consistency.
    ///
    /// The check compares the artifact's schema, interaction cardinalities,
    /// ABI, template plan, compiled frames, and declared identity. It assumes
    /// the artifact was produced by supported Argent and Silverscript compilers
    /// and may rely on their representation invariants.
    ///
    /// This method does not prove that the embedded bytecode was generated from
    /// the recorded source or make an attacker-supplied artifact trustworthy.
    /// Consumers must obtain the artifact from a trusted build or compare its
    /// computed identity with a separately trusted identity.
    pub fn check_consistency(&self) -> std::result::Result<(), ArtifactVerificationError> {
        self.check_schema_version()?;
        self.check_sil_abi_consistency()?;
        self.check_structure_consistency()?;
        self.verify_template_frames()?;
        self.check_template_plan_consistency()?;
        self.check_interface_consistency()?;
        self.check_cardinality_consistency()?;
        self.verify_id()?;
        Ok(())
    }

    pub fn actor(&self, name: &str) -> Option<&ActorArtifact> {
        self.argent.actors.get(name)
    }

    pub fn state(&self, name: &str) -> Option<&ArgentStateArtifact> {
        self.argent.states.get(name)
    }

    pub fn check_structure_consistency(&self) -> std::result::Result<(), StructureVerificationError> {
        for (state_name, expansion) in &self.argent.state_expansions {
            let Some(expanded_state) = self.argent.states.get(state_name) else {
                return Err(StructureVerificationError::UnknownStateExpansionTarget {
                    state: state_name.clone(),
                    missing: state_name.clone(),
                });
            };
            let Some(base_state) = self.argent.states.get(&expansion.base) else {
                return Err(StructureVerificationError::UnknownStateExpansionTarget {
                    state: state_name.clone(),
                    missing: expansion.base.clone(),
                });
            };
            if *state_name == expansion.base {
                return Err(StructureVerificationError::InvalidStateExpansion {
                    state: state_name.clone(),
                    message: "state cannot expand itself".to_string(),
                });
            }
            if self.argent.state_expansions.contains_key(&expansion.base) {
                return Err(StructureVerificationError::InvalidStateExpansion {
                    state: state_name.clone(),
                    message: format!("base state `{}` cannot itself be an expanded state", expansion.base),
                });
            }
            if expanded_state.fields != base_state.fields {
                return Err(StructureVerificationError::InvalidStateExpansion {
                    state: state_name.clone(),
                    message: format!("storage fields do not match base state `{}`", expansion.base),
                });
            }
            if expansion.digests.is_empty() {
                return Err(StructureVerificationError::InvalidStateExpansion {
                    state: state_name.clone(),
                    message: "state expansion must bind at least one virtual slot".to_string(),
                });
            }
            let mut seen_fields = BTreeSet::new();
            for digest in &expansion.digests {
                if !seen_fields.insert(digest.field.as_str()) {
                    return Err(StructureVerificationError::InvalidStateExpansion {
                        state: state_name.clone(),
                        message: format!("duplicate digest expansion for virtual field `{}`", digest.field),
                    });
                }
                if !base_state.fields.iter().any(|field| field.name == digest.field && field.virtual_slot) {
                    return Err(StructureVerificationError::InvalidStateExpansion {
                        state: state_name.clone(),
                        message: format!("field `{}` is not a virtual slot on base state `{}`", digest.field, expansion.base),
                    });
                }
                let Some(memory_state) = self.argent.states.get(&digest.state) else {
                    return Err(StructureVerificationError::UnknownStateExpansionTarget {
                        state: state_name.clone(),
                        missing: digest.state.clone(),
                    });
                };
                if digest.state == *state_name {
                    return Err(StructureVerificationError::InvalidStateExpansion {
                        state: state_name.clone(),
                        message: format!("digest field `{}` cannot recursively reference `{state_name}`", digest.field),
                    });
                }
                if self.argent.state_expansions.contains_key(&digest.state) {
                    return Err(StructureVerificationError::InvalidStateExpansion {
                        state: state_name.clone(),
                        message: format!("digest memory state `{}` cannot itself be an expanded state", digest.state),
                    });
                }
                if memory_state.fields.is_empty() {
                    return Err(StructureVerificationError::InvalidStateExpansion {
                        state: state_name.clone(),
                        message: format!("digest memory state `{}` cannot be empty", digest.state),
                    });
                }
                if let Some(virtual_field) = memory_state.fields.iter().find(|field| field.virtual_slot) {
                    return Err(StructureVerificationError::InvalidStateExpansion {
                        state: state_name.clone(),
                        message: format!(
                            "digest memory state `{}` cannot contain virtual field `{}`",
                            digest.state, virtual_field.name
                        ),
                    });
                }
            }
        }

        let mut method_ids = Vec::with_capacity(self.argent.dispatch_methods.len());
        for method in &self.argent.dispatch_methods {
            let layout = method.layout().map_err(|error| StructureVerificationError::InvalidDispatch(error.to_string()))?;
            // A serving parameter's ordinal refers to this canonical order.
            if method_ids.last().is_some_and(|id| *id >= layout.method_id) {
                return Err(StructureVerificationError::InvalidDispatch("dispatch method IDs must be unique and sorted".into()));
            }
            method_ids.push(layout.method_id);
        }
        let has_bus = self.argent.actors.values().any(|actor| actor.entries.values().any(|entry| entry.dispatch_bus.is_some()));
        let mut has_serving_entry = false;
        for (actor_name, actor) in &self.argent.actors {
            let Some(sil_contract) = (actor.abi.contract == *actor_name).then(|| self.sil_abi.contract(&actor.abi.contract)).flatten()
            else {
                return Err(StructureVerificationError::InvalidActorAbi {
                    actor: actor_name.clone(),
                    contract: actor.abi.contract.clone(),
                });
            };
            for (entry_name, entry) in &actor.entries {
                if let EmitArtifact::DynamicScript { name } = &entry.emits {
                    if name.is_empty() {
                        return Err(StructureVerificationError::EmptyDynamicOutputName {
                            actor: actor_name.clone(),
                            entry: entry_name.clone(),
                        });
                    }
                    let ordinary = entry.kind == EntryKindArtifact::Leader && entry.consumes.is_empty();
                    if !self.argent.open_lineage || !ordinary || !entry.routes.is_empty() {
                        return Err(StructureVerificationError::InvalidDynamicOutput {
                            actor: actor_name.clone(),
                            entry: entry_name.clone(),
                        });
                    }
                }
                let Some(sil_entry) = (entry.abi.contract == actor.abi.contract && entry.abi.entry == *entry_name)
                    .then(|| sil_contract.entry(&entry.abi.entry))
                    .flatten()
                else {
                    return Err(StructureVerificationError::InvalidEntryAbi {
                        actor: actor_name.clone(),
                        entry: entry_name.clone(),
                        contract: entry.abi.contract.clone(),
                        abi_entry: entry.abi.entry.clone(),
                    });
                };
                let dispatch_error =
                    |message: &str| StructureVerificationError::InvalidDispatch(format!("{actor_name}::{entry_name}: {message}"));
                if has_bus != entry.dispatch_bus.is_some() {
                    return Err(dispatch_error("leading dispatch parameters must cover every entry in a service app"));
                }
                if let Some(bus) = &entry.dispatch_bus {
                    let parameter = sil_entry.params.first().filter(|param| param.ty == TypeArtifact::Bytes);
                    let (name_matches, bus_size) = match bus {
                        dispatch::DispatchBus::Empty => (parameter.is_some_and(|param| param.name == dispatch::BUS_PARAMETER), 1),
                        dispatch::DispatchBus::Serve { method } => {
                            if entry.kind != EntryKindArtifact::Leader {
                                return Err(dispatch_error("serving entry must be a leader"));
                            }
                            // Two entries may use different local field names for the same wire method.
                            let layout = method.layout().map_err(|error| dispatch_error(&error.to_string()))?;
                            let ordinal = method_ids
                                .binary_search(&layout.method_id)
                                .map_err(|_| dispatch_error("serving entry references an undeclared dispatch method"))?;
                            has_serving_entry = true;
                            let name_matches = parameter.is_some_and(|param| param.name == dispatch::bus_parameter_name(ordinal));
                            (name_matches, layout.push_header.len() + layout.statement_len)
                        }
                    };
                    if !name_matches {
                        return Err(dispatch_error("first physical ABI parameter must be byte[] with the declared dispatch bus name"));
                    }
                    use kaspa_txscript::script_builder::ScriptBuilder;
                    let minimum_size = bus_size
                        + ScriptBuilder::canonical_data_size(sil_entry.dispatch_tag.as_bytes())
                        + ScriptBuilder::canonical_data_size(&sil_contract.compiled.bytecode);
                    if minimum_size > silverscript_abi::MAX_SIGNATURE_SCRIPT_LEN {
                        return Err(dispatch_error("dispatch bus, entry tag and redeem script exceed the signature script limit"));
                    }
                }
                let Some(authored) = entry.authored_params(sil_entry) else {
                    return Err(StructureVerificationError::HiddenParamsAbiMismatch {
                        actor: actor_name.clone(),
                        entry: entry_name.clone(),
                        abi_entry: entry.abi.entry.clone(),
                        message: format!(
                            "Sil entry has {} total params, but the dispatch prefix requires {} and the hidden suffix requires {}",
                            sil_entry.params.len(),
                            entry.authored_start(),
                            entry.hidden_params.len()
                        ),
                    });
                };
                let hidden_start = entry.authored_start() + authored.len();
                if let Some(undeclared) = authored.iter().find(|param| param.name.starts_with("gen__")) {
                    return Err(StructureVerificationError::HiddenParamsAbiMismatch {
                        actor: actor_name.clone(),
                        entry: entry_name.clone(),
                        abi_entry: entry.abi.entry.clone(),
                        message: format!(
                            "Sil entry has undeclared generated hidden param `{}` before declared hidden suffix",
                            undeclared.name
                        ),
                    });
                }
                for (sil_param, hidden_param) in sil_entry.params[hidden_start..].iter().zip(&entry.hidden_params) {
                    if !hidden_param.name.starts_with("gen__")
                        || sil_param.name != hidden_param.name
                        || sil_param.ty != hidden_param.ty
                    {
                        return Err(StructureVerificationError::HiddenParamsAbiMismatch {
                            actor: actor_name.clone(),
                            entry: entry_name.clone(),
                            abi_entry: entry.abi.entry.clone(),
                            message: format!(
                                "expected trailing hidden param `{}` ({:?}), found `{}` ({:?})",
                                hidden_param.name, hidden_param.ty, sil_param.name, sil_param.ty
                            ),
                        });
                    }
                }
            }
        }
        if has_bus && !has_serving_entry {
            return Err(StructureVerificationError::InvalidDispatch("dispatch bus requires at least one serving entry".into()));
        }
        Ok(())
    }

    pub fn compute_exported_actor_interface(
        &self,
        actor_name: &str,
        actor: &ActorArtifact,
    ) -> std::result::Result<ActorInterfaceArtifact, InterfaceVerificationError> {
        let contract = self
            .sil_abi
            .contract(actor_name)
            .ok_or_else(|| InterfaceVerificationError::MissingSilContract { actor: actor_name.to_string() })?;
        let template = self
            .argent
            .template_plan
            .templates
            .values()
            .find(|candidate| candidate.actor == actor_name)
            .ok_or_else(|| InterfaceVerificationError::MissingTemplateReceipt { actor: actor_name.to_string() })?;

        let mut pending = VecDeque::new();
        pending.push_back(actor.state.as_str());
        if template.actor_type_handle.state != actor.state {
            pending.push_back(template.actor_type_handle.state.as_str());
        }

        let mut closure_states = BTreeMap::new();
        let mut closure_expansions = BTreeMap::new();
        while let Some(state_name) = pending.pop_front() {
            if closure_states.contains_key(state_name) {
                continue;
            }
            let state = self.argent.states.get(state_name).ok_or_else(|| InterfaceVerificationError::MissingState {
                actor: actor_name.to_string(),
                state: state_name.to_string(),
            })?;
            closure_states.insert(state_name, state);

            for field in &state.fields {
                collect_struct_type_names(&field.ty, &mut pending);
                if let Some(target_state) = field.source_type.as_ref().and_then(|source| source.actor_state.as_deref())
                    && self.argent.states.contains_key(target_state)
                {
                    pending.push_back(target_state);
                }
            }
            if let Some(expansion) = self.argent.state_expansions.get(state_name) {
                closure_expansions.insert(state_name, expansion);
                pending.push_back(expansion.base.as_str());
                for digest in &expansion.digests {
                    pending.push_back(digest.state.as_str());
                }
            }
        }

        let fingerprint_hex = actor_interface_fingerprint_hex(
            &self.app,
            actor_name,
            &actor.state,
            &contract.runtime_state.fields,
            &closure_states,
            &closure_expansions,
            &template.actor_type_handle.state,
            &template.actor_type_handle.template.hash,
        )
        .map_err(|err| InterfaceVerificationError::FingerprintCompute { actor: actor_name.to_string(), message: err.to_string() })?;

        Ok(ActorInterfaceArtifact { id: actor_interface_id(actor_name), state: actor.state.clone(), fingerprint_hex })
    }

    pub fn compute_exported_actor_interfaces(
        &self,
    ) -> std::result::Result<BTreeMap<String, ActorInterfaceArtifact>, InterfaceVerificationError> {
        self.argent
            .actors
            .iter()
            .map(|(name, actor)| Ok((name.clone(), self.compute_exported_actor_interface(name, actor)?)))
            .collect()
    }

    pub fn check_interface_consistency(&self) -> std::result::Result<(), InterfaceVerificationError> {
        for (actor_name, export) in &self.argent.interfaces.exports {
            let actor = self
                .argent
                .actors
                .get(actor_name)
                .ok_or_else(|| InterfaceVerificationError::UnknownExportedActor { actor: actor_name.clone() })?;
            let expected = self.compute_exported_actor_interface(actor_name, actor)?;
            if export.id != expected.id {
                return Err(InterfaceVerificationError::ExportIdMismatch {
                    actor: actor_name.clone(),
                    expected: expected.id,
                    found: export.id.clone(),
                });
            }
            if export.state != expected.state {
                return Err(InterfaceVerificationError::ExportStateMismatch {
                    actor: actor_name.clone(),
                    expected: expected.state,
                    found: export.state.clone(),
                });
            }
            if export.fingerprint_hex != expected.fingerprint_hex {
                return Err(InterfaceVerificationError::ExportFingerprintMismatch {
                    actor: actor_name.clone(),
                    expected: expected.fingerprint_hex,
                    found: export.fingerprint_hex.clone(),
                });
            }
        }

        for actor_name in self.argent.actors.keys() {
            if !self.argent.interfaces.exports.contains_key(actor_name) {
                return Err(InterfaceVerificationError::MissingExport { actor: actor_name.clone() });
            }
        }
        Ok(())
    }

    pub fn check_schema_version(&self) -> std::result::Result<(), ArtifactVersionError> {
        if self.schema_version != ARTIFACT_SCHEMA_VERSION {
            return Err(ArtifactVersionError {
                artifact: "Argent artifact",
                supported: ARTIFACT_SCHEMA_VERSION,
                found: self.schema_version,
            });
        }
        self.sil_abi.check_schema_version()
    }

    pub fn check_template_plan_consistency(&self) -> std::result::Result<(), TemplatePlanError> {
        self.argent.template_plan.check_consistency(self)
    }

    pub fn check_sil_abi_consistency(&self) -> std::result::Result<(), SilAbiVerificationError> {
        self.sil_abi.check_consistency()
    }

    /// Verifies that local actor frames are unambiguous under Argent's
    /// conservative frame rule.
    ///
    /// Frames are derived only from each actor's referenced embedded Sil
    /// contract. Linked-app actors are not part of this artifact's local actor
    /// set and are therefore not compared here.
    pub fn verify_template_frames(&self) -> std::result::Result<(), TemplateFrameVerificationError> {
        template_frames::verify(self)
    }

    pub fn computed_id_hex(&self) -> std::result::Result<String, ArtifactIdentityError> {
        let mut artifact = self.clone();
        artifact.id.clear();
        // Source paths are informational and must not make artifact ids
        // dependent on the checkout location.
        artifact.root.clear();
        artifact.modules.clear();
        hash_json("argent/artifact/v1", &artifact)
    }

    pub fn verify_id(&self) -> std::result::Result<(), ArtifactIdentityError> {
        if self.id.is_empty() {
            return Err(ArtifactIdentityError::MissingArtifactId { app: self.app.clone() });
        }
        let expected = self.computed_id_hex()?;
        if self.id != expected {
            return Err(ArtifactIdentityError::ArtifactIdMismatch { app: self.app.clone(), expected, found: self.id.clone() });
        }
        Ok(())
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GeneratorArtifact {
    pub name: String,
    pub version: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ActorEnumArtifact {
    pub state: String,
    pub variants: Vec<String>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct InterfaceSetArtifact {
    #[serde(default)]
    pub exports: BTreeMap<String, ActorInterfaceArtifact>,
    #[serde(default)]
    pub imports: BTreeMap<String, BTreeMap<String, ActorInterfaceArtifact>>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ActorInterfaceArtifact {
    pub id: String,
    pub state: String,
    pub fingerprint_hex: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StateExpansionArtifact {
    pub base: String,
    pub digests: Vec<StateDigestExpansionArtifact>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StateDigestExpansionArtifact {
    pub field: String,
    pub state: String,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct TemplatePlanArtifact {
    /// One receipt per local actor, keyed by receipt ID.
    pub templates: BTreeMap<String, TemplateReceiptArtifact>,
    #[serde(default)]
    pub runtime_states: BTreeMap<String, RuntimeStatePlanArtifact>,
    #[serde(default)]
    pub route_tables: BTreeMap<String, RouteTemplateTableArtifact>,
    #[serde(default)]
    pub route_proofs: BTreeMap<String, RouteTemplateProofArtifact>,
    #[serde(default)]
    pub route_families: BTreeMap<String, RouteTemplateFamilyArtifact>,
    pub witness_recipes: BTreeMap<String, WitnessRecipeArtifact>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TemplateReceiptArtifact {
    pub actor: String,
    pub contract: String,
    pub symbol: String,
    /// Hash of the full physical Sil state cut used inside the defining app.
    #[serde(with = "serde_bytes")]
    pub sil_template_hash: [u8; 32],
    /// P2SH hash of the complete redeem script when every instance has the same script.
    /// Older artifacts may omit this even for fixed actors.
    #[serde(default, skip_serializing_if = "Option::is_none", with = "serde_bytes")]
    pub fixed_p2sh: Option<[u8; 32]>,
    /// Required source-state view used by static linking and `actor_type<State>`.
    pub actor_type_handle: ActorTypeHandleArtifact,
}

/// An actor has one redeem script only if its final layout has no state,
/// including compiler-generated routing fields.
pub fn fixed_redeem_script(contract: &SilContractArtifact) -> Option<&[u8]> {
    (contract.runtime_state.fields.is_empty() && contract.compiled.state_span.len == 0)
        .then_some(contract.compiled.bytecode.as_slice())
}

/// The 32-byte Argent `p2sh` value for a fixed actor.
pub fn fixed_p2sh(contract: &SilContractArtifact) -> Option<[u8; 32]> {
    let script = fixed_redeem_script(contract)?;
    let hash = blake2b_simd::Params::new().hash_length(32).hash(script);
    Some(hash.as_bytes().try_into().expect("BLAKE2b-256 produces 32 bytes"))
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ActorTypeHandleArtifact {
    /// Argent state layout left open between the handle's template prefix and
    /// suffix.
    ///
    /// This is normally the actor's owned state. For an expanded state, it is
    /// the expansion base. The base and expanded authored views use the same
    /// handle.
    pub state: String,
    /// Ordered names of the leading compiler-owned runtime fields fixed in the
    /// handle's template prefix.
    ///
    /// Each name refers to a field in the Silverscript contract's runtime
    /// state. The matching `RuntimeStatePlanArtifact::field_roles` entry tells
    /// verification and runtime construction how to derive its canonical value
    /// from the template plan.
    pub context_fields: Vec<String>,
    /// External template frame after the compiler-owned context has been moved
    /// into its fixed prefix, leaving `state` open.
    pub template: ActorTemplateArtifact,
}

/// Compiled template material retained by Argent actor-type handles.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ActorTemplateArtifact {
    #[serde(with = "serde_bytes")]
    pub prefix: Vec<u8>,
    #[serde(with = "serde_bytes")]
    pub suffix: Vec<u8>,
    #[serde(with = "serde_bytes")]
    pub hash: [u8; 32],
}

/// Read-only template hash data used while a template plan is built and
/// verified.
#[derive(Debug, Clone, Copy)]
pub struct TemplateHashRef<'a> {
    pub id: &'a str,
    pub actor: &'a str,
    pub hash: &'a [u8; 32],
}

/// Supplies Sil template hashes without requiring a completed artifact.
pub trait TemplateHashLookup {
    fn template_hash_by_id(&self, id: &str) -> Option<TemplateHashRef<'_>>;
    fn template_hash_by_actor(&self, actor: &str) -> Option<TemplateHashRef<'_>>;
}

/// Supplies the completed route commitments that fix compiler-owned context.
pub trait TemplatePlanLookup: TemplateHashLookup {
    fn route_tables(&self) -> &BTreeMap<String, RouteTemplateTableArtifact>;
    fn route_proofs(&self) -> &BTreeMap<String, RouteTemplateProofArtifact>;
    fn route_families(&self) -> &BTreeMap<String, RouteTemplateFamilyArtifact>;
}

impl TemplateHashLookup for BTreeMap<String, TemplateReceiptArtifact> {
    fn template_hash_by_id(&self, id: &str) -> Option<TemplateHashRef<'_>> {
        self.get_key_value(id).map(|(id, template)| TemplateHashRef { id, actor: &template.actor, hash: &template.sil_template_hash })
    }

    fn template_hash_by_actor(&self, actor: &str) -> Option<TemplateHashRef<'_>> {
        self.iter().find(|(_, template)| template.actor == actor).map(|(id, template)| TemplateHashRef {
            id,
            actor: &template.actor,
            hash: &template.sil_template_hash,
        })
    }
}

impl TemplateHashLookup for TemplatePlanArtifact {
    fn template_hash_by_id(&self, id: &str) -> Option<TemplateHashRef<'_>> {
        self.templates.template_hash_by_id(id)
    }

    fn template_hash_by_actor(&self, actor: &str) -> Option<TemplateHashRef<'_>> {
        self.templates.template_hash_by_actor(actor)
    }
}

impl TemplatePlanLookup for TemplatePlanArtifact {
    fn route_tables(&self) -> &BTreeMap<String, RouteTemplateTableArtifact> {
        &self.route_tables
    }

    fn route_proofs(&self) -> &BTreeMap<String, RouteTemplateProofArtifact> {
        &self.route_proofs
    }

    fn route_families(&self) -> &BTreeMap<String, RouteTemplateFamilyArtifact> {
        &self.route_families
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RuntimeStatePlanArtifact {
    /// State type declared as owned by the Argent actor, before storage and
    /// physical layout lowering.
    ///
    /// Runtime construction uses this name to interpret authored values and
    /// apply state expansions before producing the contract's physical state.
    pub source: String,
    /// Ordered descriptions of the compiler-owned fields in the contract's
    /// physical runtime state.
    ///
    /// Each entry names a runtime ABI field and defines how its value is
    /// derived from the canonical route and template plan.
    pub field_roles: Vec<RuntimeFieldRolePlanArtifact>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RuntimeFieldRolePlanArtifact {
    pub name: String,
    pub role: RuntimeFieldRoleArtifact,
}

/// Describes how the template plan derives one compiler-owned runtime field.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum RuntimeFieldRoleArtifact {
    /// Stores the compiled template hash of one contract.
    Template {
        /// Contract whose template hash supplies the field value.
        contract: String,
    },
    /// Stores the concatenated template hashes of an ordered route table.
    TemplateTable {
        /// Contracts whose template hashes appear in table order.
        contracts: Vec<String>,
    },
    /// Stores the Blake3 digest of a route family's template table.
    TemplateDigest {
        /// Route-family ID used to locate the table and derive its digest.
        id: String,
    },
    /// Stores the root commitment of a route-template proof.
    TemplateRoot {
        /// Ordered contract or digest leaves committed by the proof.
        leaves: Vec<RuntimeRouteLeafArtifact>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum RuntimeRouteLeafArtifact {
    Contract { contract: String },
    Digest { id: String },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RouteTemplateTableArtifact {
    pub state: String,
    pub field: String,
    pub byte_len: usize,
    pub entries: Vec<RouteTemplateTableEntryArtifact>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RouteTemplateTableEntryArtifact {
    pub index: usize,
    pub offset: usize,
    #[serde(flatten)]
    pub leaf: RouteTemplateLeafArtifact,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RouteTemplateProofArtifact {
    pub table_id: String,
    pub state: String,
    pub field: String,
    pub root_hex: String,
    pub leaves: Vec<RouteTemplateProofLeafArtifact>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RouteTemplateProofLeafArtifact {
    pub index: usize,
    #[serde(flatten)]
    pub leaf: RouteTemplateLeafArtifact,
    pub hash_hex: String,
    pub proof: Vec<RouteTemplateProofStepArtifact>,
}

/// One 32-byte commitment leaf in a route-template table and its proof.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum RouteTemplateLeafArtifact {
    /// Commits directly to one actor's compiled template hash.
    Template {
        /// Actor represented by this leaf.
        actor: String,
        /// Template receipt that supplies the committed hash.
        template_id: String,
    },
    /// Commits to the proof root of another route family.
    RouteFamily {
        /// Route family represented by this leaf.
        family_id: String,
        /// Proof receipt whose root supplies the committed hash.
        proof_id: String,
    },
}

/// One state-local family represented by direct templates and one route table.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RouteTemplateFamilyArtifact {
    /// Argent state type owned by every actor in the family.
    pub state: String,
    /// Family member used to derive stable family identity and generated names.
    ///
    /// The representative has no special position in the route table.
    pub representative_actor: String,
    /// Family actors kept as direct template commitments rather than entries
    /// in `table_id`.
    pub entry_actors: Vec<String>,
    /// Route-template table containing the remaining family actors.
    pub table_id: String,
    /// Complete family membership.
    pub actors: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RouteTemplateProofStepArtifact {
    pub side: RouteTemplateProofSideArtifact,
    pub hash_hex: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RouteTemplateProofSideArtifact {
    Left,
    Right,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WitnessRecipeArtifact {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub template_id: Option<String>,
    pub subject: HiddenParamSubjectArtifact,
    pub param: String,
    pub purpose: HiddenParamPurposeArtifact,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub route_proof_id: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ActorArtifact {
    pub state: String,
    pub abi: ActorAbiRefArtifact,
    /// Delegate entries that trust this actor's contract at covenant input
    /// zero. A nonempty list makes this a leader actor, so every leader
    /// entry must constrain its complete same-covenant input group.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub leader_for: Vec<EntryRefArtifact>,
    pub entries: BTreeMap<String, EntryArtifact>,
}

impl ActorArtifact {
    pub fn entry(&self, name: &str) -> Option<&EntryArtifact> {
        self.entries.get(name)
    }
}

/// Identifies an entry by its declaring actor and source-level name.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct EntryRefArtifact {
    pub actor: String,
    pub entry: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ActorAbiRefArtifact {
    pub contract: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EntryArtifact {
    pub kind: EntryKindArtifact,
    pub abi: EntryAbiRefArtifact,
    #[serde(default)]
    pub hidden_params: Vec<HiddenParamArtifact>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub dispatch_bus: Option<dispatch::DispatchBus>,
    #[serde(default)]
    pub template_selectors: Vec<TemplateSelectorArtifact>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub observes: Vec<ObserveArtifact>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub spawns: Vec<SpawnArtifact>,
    pub consumes: Vec<ConsumeArtifact>,
    pub emits: EmitArtifact,
    pub routes: Vec<RouteArtifact>,
}

impl EntryArtifact {
    pub fn authored_start(&self) -> usize {
        usize::from(self.dispatch_bus.is_some())
    }

    pub fn authored_params<'a>(&self, entry: &'a silverscript_abi::SilEntryArtifact) -> Option<&'a [silverscript_abi::ParamArtifact]> {
        let end = entry.params.len().checked_sub(self.hidden_params.len())?;
        entry.params.get(self.authored_start()..end)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SpawnArtifact {
    pub name: String,
    pub covenant: String,
    /// Outputs in declaration order.
    pub outputs: Vec<SpawnOutputArtifact>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SpawnOutputArtifact {
    pub name: String,
    /// Source actor expression; dynamic targets use it for actor-type lookup.
    pub actor: String,
    pub state: String,
    #[serde(default, skip_serializing_if = "CardinalityArtifact::is_one")]
    pub cardinality: CardinalityArtifact,
    /// Canonical dependency target for a statically linked actor.
    ///
    /// Selected-app actors and dynamic actor-type values retain their existing
    /// artifact-local inference when this field is absent.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub target: Option<ActorTargetArtifact>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TemplateSelectorArtifact {
    pub name: String,
    pub actor_enum: String,
    pub state: String,
    pub variants: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fixed_actor: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ObserveArtifact {
    pub name: String,
    pub covenant_expr: String,
    pub covenant_id_source: CovenantIdSourceArtifact,
    pub inputs: Vec<ObservedActorArtifact>,
    pub outputs: Vec<ObservedActorArtifact>,
}

/// Machine-readable source of the covenant id selected by an `observes` clause.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum CovenantIdSourceArtifact {
    /// A field in the actor's source state.
    StateField { field: String },
    /// A user-visible entry argument, indexed in source declaration order.
    EntryArgument { index: usize },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ObservedActorArtifact {
    pub name: String,
    pub target: ObservedTargetArtifact,
    #[serde(default, skip_serializing_if = "CardinalityArtifact::is_one")]
    pub cardinality: CardinalityArtifact,
}

pub type ObservedTargetArtifact = ActorTargetArtifact;

/// A statically resolved actor or a runtime-selected actor state domain.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ActorTargetArtifact {
    StaticActor { app: String, actor: String },
    DynamicActor { state: String },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EntryAbiRefArtifact {
    pub contract: String,
    pub entry: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HiddenParamArtifact {
    pub recipe_id: String,
    pub name: String,
    #[serde(rename = "type")]
    pub ty: TypeArtifact,
    pub subject: HiddenParamSubjectArtifact,
    pub purpose: HiddenParamPurposeArtifact,
    /// Entry-local generated uses of this argument. Missing metadata keeps the
    /// complete witness; only marked current-output-only bytes can be omitted.
    #[serde(default, skip_serializing_if = "HiddenParamUsage::is_general")]
    pub usage: HiddenParamUsage,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub route_proof_id: Option<String>,
}

/// Compiler-recorded use scope of one entry's hidden argument.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum HiddenParamUsage {
    /// Input authentication, foreign outputs, shared uses, or older metadata.
    #[default]
    General,
    /// Static in-app actor prefix/suffix bytes used only to validate current successors.
    CurrentOutputsOnly,
}

impl HiddenParamUsage {
    fn is_general(&self) -> bool {
        *self == Self::General
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum HiddenParamSubjectArtifact {
    Actor { actor: String },
    ObservedActor { observe: String, side: ObservedActorSideArtifact, handle: String, actor: String },
    SpawnActor { spawn: String, handle: String, actor: String },
    ObservedOutputField { observe: String, handle: String, state: String, field: String },
    RouteFamily { family_id: String },
    TemplateSelector { selector: String },
    StateExpansion { state: String, field: String, memory_state: String },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ObservedActorSideArtifact {
    Input,
    Output,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum HiddenParamPurposeArtifact {
    SpawnOutputIndex,
    /// Ordered global transaction output indices for a ranged spawn handle.
    SpawnOutputIndices,
    TemplatePrefixBytes,
    TemplateSuffixBytes,
    TemplatePrefixLen,
    TemplateSuffixLen,
    /// Hash of a runtime-selected actor template, resolved from its artifact.
    TemplateHash,
    RouteTemplateLeaf,
    RouteTemplateProof,
    RouteFamilyTable,
    RouteFamilyProof,
    StateExpansionPreimage,
    ObservedOutputFieldValue,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum EntryKindArtifact {
    Leader,
    Delegate,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ConsumeArtifact {
    pub name: String,
    pub actor: String,
    #[serde(default, skip_serializing_if = "CardinalityArtifact::is_one")]
    pub cardinality: CardinalityArtifact,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum EmitArtifact {
    None,
    DynamicScript {
        name: String,
    },
    Outputs {
        /// Outputs in declaration order.
        outputs: Vec<EmitOutputArtifact>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EmitOutputArtifact {
    pub name: String,
    pub actors: Vec<String>,
    #[serde(default, skip_serializing_if = "CardinalityArtifact::is_one")]
    pub cardinality: CardinalityArtifact,
}

/// Resolved transaction cardinality of one named interaction handle.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum CardinalityArtifact {
    #[default]
    One,
    Range {
        minimum: i64,
        maximum: i64,
    },
}

impl CardinalityArtifact {
    pub fn is_one(&self) -> bool {
        matches!(self, Self::One)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RouteArtifact {
    pub output: String,
    pub successor: RouteSuccessorArtifact,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum RouteSuccessorArtifact {
    ExactSelf,
    Constructed { actor: String, template_id: String, state_expr: String },
}

#[derive(Debug, Error, Clone, PartialEq, Eq)]
pub enum TemplatePlanError {
    #[error("actor `{actor}` is missing a template receipt")]
    MissingTemplateReceipt { actor: String },
    #[error("template receipt `{id}` references unknown local actor `{actor}`")]
    UnknownTemplateActor { id: String, actor: String },
    #[error("actor `{actor}` has more than one template receipt")]
    DuplicateTemplateActor { actor: String },
    #[error("unknown Sil contract `{0}` in template plan")]
    UnknownContract(String),
    #[error("template receipt `{id}` actor `{actor}` does not match contract `{contract}`")]
    TemplateContractMismatch { id: String, actor: String, contract: String },
    #[error("template receipt `{id}` Sil template hash mismatch: expected `{expected}`, found `{found}`")]
    TemplateHashMismatch { id: String, expected: String, found: String },
    #[error("template receipt `{id}` declares a fixed_p2sh that does not match a fixed redeem script")]
    FixedP2shMismatch { id: String },
    #[error("template receipt `{id}` actor_type handle is invalid: {message}")]
    ActorTypeHandleMismatch { id: String, message: String },
    #[error("invalid hex in template receipt `{id}`: {message}")]
    InvalidHex { id: String, message: String },
    #[error("route template table `{id}` has byte_len `{byte_len}`, expected `{expected}`")]
    RouteTableLenMismatch { id: String, byte_len: usize, expected: usize },
    #[error("route template table `{id}` entry for actor `{actor}` points at missing template receipt `{template_id}`")]
    MissingRouteTableTemplate { id: String, actor: String, template_id: String },
    #[error(
        "route template table `{id}` entry for actor `{actor}` points at template receipt `{template_id}` for actor `{template_actor}`"
    )]
    RouteTableTemplateMismatch { id: String, actor: String, template_id: String, template_actor: String },
    #[error("route template table `{id}` entry points at missing route family `{family_id}`")]
    MissingRouteTableFamily { id: String, family_id: String },
    #[error("route template table `{id}` entry for route family `{family_id}` points at proof `{proof_id}`, expected `{expected}`")]
    RouteTableFamilyProofMismatch { id: String, family_id: String, proof_id: String, expected: String },
    #[error("route template table `{id}` entry {index} has offset `{offset}`, expected `{expected}`")]
    RouteTableOffsetMismatch { id: String, index: usize, offset: usize, expected: usize },
    #[error("runtime state `{contract}` field `{field}` points at missing route template table `{id}`")]
    MissingRuntimeRouteTable { contract: String, field: String, id: String },
    #[error("runtime state `{contract}` field `{field}` route table `{id}` has contracts that do not match the field role")]
    RuntimeRouteTableMismatch { contract: String, field: String, id: String },
    #[error("runtime state plan for contract `{contract}` is invalid: {message}")]
    RuntimeStatePlanMismatch { contract: String, message: String },
    #[error("route template table `{id}` is not referenced by any runtime state field")]
    UnreferencedRouteTable { id: String },
    #[error("route template proof `{id}` points at missing route template table `{table_id}`")]
    MissingRouteProofTable { id: String, table_id: String },
    #[error("route template table `{table_id}` has no route template proof receipt")]
    MissingRouteProof { table_id: String },
    #[error("route template proof `{id}` does not match route template table `{table_id}`")]
    RouteProofTableMismatch { id: String, table_id: String },
    #[error("route template proof `{id}` leaf {index} hash mismatch: expected `{expected}`, found `{found}`")]
    RouteProofLeafHashMismatch { id: String, index: usize, expected: String, found: String },
    #[error("route template proof `{id}` root mismatch: expected `{expected}`, found `{found}`")]
    RouteProofRootMismatch { id: String, expected: String, found: String },
    #[error("route template proof `{id}` leaf {index} proof resolves to `{found}`, expected root `{expected}`")]
    RouteProofMismatch { id: String, index: usize, expected: String, found: String },
    #[error("route template proof `{id}` contains a recursive route family leaf `{family_id}`")]
    RecursiveRouteFamilyLeaf { id: String, family_id: String },
    #[error("route template family `{id}` table `{table_id}` contains nested route family leaf `{family_id}`")]
    NestedRouteFamilyLeaf { id: String, table_id: String, family_id: String },
    #[error("route template family `{id}` must contain at least two actors")]
    RouteFamilyTooSmall { id: String },
    #[error("route template family `{id}` repeats actor `{actor}`")]
    DuplicateRouteFamilyActor { id: String, actor: String },
    #[error("route template family `{id}` references unknown actor `{actor}`")]
    MissingRouteFamilyActor { id: String, actor: String },
    #[error("route template family `{id}` representative actor `{representative}` is not in the family")]
    RouteFamilyRepresentativeOutsideFamily { id: String, representative: String },
    #[error("route template family `{id}` repeats entry actor `{actor}`")]
    DuplicateRouteFamilyEntryActor { id: String, actor: String },
    #[error("route template family `{id}` entry actor `{actor}` is not in the family")]
    MissingRouteFamilyEntryActor { id: String, actor: String },
    #[error("route template family `{id}` actor `{actor}` owns state `{found}`, expected `{expected}`")]
    RouteFamilyStateMismatch { id: String, actor: String, expected: String, found: String },
    #[error("route template family `{id}` points at missing route template table `{table_id}`")]
    MissingRouteFamilyTable { id: String, table_id: String },
    #[error("route template family `{id}` points at table `{table_id}`, expected `{expected}`")]
    RouteFamilyTableMismatch { id: String, table_id: String, expected: String },
    #[error("witness recipe `{id}` references missing template receipt `{template_id}`")]
    MissingWitnessTemplate { id: String, template_id: String },
    #[error("witness recipe `{id}` references missing imported actor template `{actor}`")]
    MissingWitnessImportedTemplate { id: String, actor: String },
    #[error("witness recipe `{id}` references missing route family `{family_id}`")]
    MissingWitnessRouteFamily { id: String, family_id: String },
    #[error("witness recipe `{id}` references missing route proof receipt `{route_proof_id}`")]
    MissingWitnessRouteProof { id: String, route_proof_id: String },
    #[error("witness recipe `{id}` actor `{actor}` does not match template receipt actor `{template_actor}`")]
    WitnessTemplateMismatch { id: String, actor: String, template_actor: String },
    #[error("hidden param `{entry}::{param}` points at missing witness recipe `{recipe_id}`")]
    MissingHiddenParamRecipe { entry: String, param: String, recipe_id: String },
    #[error("hidden param `{entry}::{param}` does not match witness recipe `{recipe_id}`")]
    HiddenParamRecipeMismatch { entry: String, param: String, recipe_id: String },
    #[error("spawn metadata for `{entry}` is invalid: {message}")]
    InvalidSpawnMetadata { entry: String, message: String },
    #[error("route `{entry}` to actor `{actor}` points at missing template receipt `{template_id}`")]
    MissingRouteTemplate { entry: String, actor: String, template_id: String },
    #[error("route `{entry}` to actor `{actor}` points at template receipt `{template_id}` for actor `{template_actor}`")]
    RouteTemplateMismatch { entry: String, actor: String, template_id: String, template_actor: String },
}

#[derive(Debug, Error)]
pub enum ArtifactIdentityError {
    #[error("artifact `{app}` is missing an artifact id")]
    MissingArtifactId { app: String },
    #[error("artifact `{app}` id mismatch: expected {expected}, found {found}")]
    ArtifactIdMismatch { app: String, expected: String, found: String },
    #[error("failed to serialize {subject} for hashing: {source}")]
    Serialize { subject: &'static str, source: serde_json::Error },
}

impl TemplatePlanArtifact {
    /// Checks that this template plan is a complete and internally consistent
    /// coordination view of the containing artifact.
    ///
    /// Within supported compiler output, the embedded Silverscript ABI is the
    /// reference for compiled templates and runtime layouts. This method verifies
    /// that template receipts, actor-type handles, route metadata, spawn groups,
    /// and witness recipes agree with that ABI and with each other.
    ///
    /// Like `Artifact::check_consistency`, this check may rely on
    /// compiler-enforced invariants. It does not attest compilation provenance or
    /// validate arbitrary attacker-supplied bytecode.
    pub fn check_consistency(&self, artifact: &Artifact) -> std::result::Result<(), TemplatePlanError> {
        // TODO: Extract template receipt and actor-type handle verification into dedicated helpers.
        let mut receipt_actors = BTreeSet::new();
        for (template_id, template) in &self.templates {
            let contract = artifact
                .sil_abi
                .contract(&template.contract)
                .ok_or_else(|| TemplatePlanError::UnknownContract(template.contract.clone()))?;
            if template.actor != template.contract {
                return Err(TemplatePlanError::TemplateContractMismatch {
                    id: template_id.clone(),
                    actor: template.actor.clone(),
                    contract: template.contract.clone(),
                });
            }
            if !artifact.argent.actors.contains_key(&template.actor) {
                return Err(TemplatePlanError::UnknownTemplateActor { id: template_id.clone(), actor: template.actor.clone() });
            }
            if !receipt_actors.insert(template.actor.as_str()) {
                return Err(TemplatePlanError::DuplicateTemplateActor { actor: template.actor.clone() });
            }
            // The plan carries a denormalized copy for route-proof leaves. Keep
            // that receipt consistent with the authoritative Sil ABI value.
            let expected_hash = contract.compiled.template_hash;
            if template.sil_template_hash != expected_hash {
                return Err(TemplatePlanError::TemplateHashMismatch {
                    id: template_id.clone(),
                    expected: encode_hex(&expected_hash),
                    found: encode_hex(&template.sil_template_hash),
                });
            }
            if template.fixed_p2sh.is_some() && template.fixed_p2sh != fixed_p2sh(contract) {
                return Err(TemplatePlanError::FixedP2shMismatch { id: template_id.clone() });
            }
        }

        for actor in artifact.argent.actors.keys() {
            if !receipt_actors.contains(actor.as_str()) {
                return Err(TemplatePlanError::MissingTemplateReceipt { actor: actor.clone() });
            }
        }

        // TODO: Extract route-family membership verification into dedicated helpers.
        for (family_id, family) in &self.route_families {
            if family.actors.len() < 2 {
                return Err(TemplatePlanError::RouteFamilyTooSmall { id: family_id.clone() });
            }
            let mut family_actors = BTreeSet::new();
            for actor in &family.actors {
                if !family_actors.insert(actor.as_str()) {
                    return Err(TemplatePlanError::DuplicateRouteFamilyActor { id: family_id.clone(), actor: actor.clone() });
                }
            }
            if !family_actors.contains(family.representative_actor.as_str()) {
                return Err(TemplatePlanError::RouteFamilyRepresentativeOutsideFamily {
                    id: family_id.clone(),
                    representative: family.representative_actor.clone(),
                });
            }
            let mut entry_actors = BTreeSet::new();
            for actor in &family.entry_actors {
                if !entry_actors.insert(actor.as_str()) {
                    return Err(TemplatePlanError::DuplicateRouteFamilyEntryActor { id: family_id.clone(), actor: actor.clone() });
                }
                if !family_actors.contains(actor.as_str()) {
                    return Err(TemplatePlanError::MissingRouteFamilyEntryActor { id: family_id.clone(), actor: actor.clone() });
                }
            }
            for actor_name in &family.actors {
                let Some(actor) = artifact.argent.actors.get(actor_name) else {
                    return Err(TemplatePlanError::MissingRouteFamilyActor { id: family_id.clone(), actor: actor_name.clone() });
                };
                if actor.state != family.state {
                    return Err(TemplatePlanError::RouteFamilyStateMismatch {
                        id: family_id.clone(),
                        actor: actor_name.clone(),
                        expected: family.state.clone(),
                        found: actor.state.clone(),
                    });
                }
            }
        }

        let sil_contracts_by_name = &artifact.sil_abi.contracts;
        // TODO: Extract runtime-state field-role verification into dedicated helpers.
        for (contract_name, runtime_state) in &self.runtime_states {
            let Some(contract) = sil_contracts_by_name.get(contract_name) else {
                return Err(TemplatePlanError::UnknownContract(contract_name.clone()));
            };
            let actor = artifact.argent.actors.get(contract_name).ok_or_else(|| TemplatePlanError::RuntimeStatePlanMismatch {
                contract: contract_name.clone(),
                message: "contract has no matching Argent actor".to_string(),
            })?;
            if runtime_state.source != actor.state {
                return Err(TemplatePlanError::RuntimeStatePlanMismatch {
                    contract: contract_name.clone(),
                    message: format!("source `{}` does not match actor state `{}`", runtime_state.source, actor.state),
                });
            }
            let sil_fields_by_name =
                contract.runtime_state.fields.iter().map(|field| (field.name.as_str(), field)).collect::<BTreeMap<_, _>>();
            let mut field_role_names = BTreeSet::new();
            for plan_field in &runtime_state.field_roles {
                if !field_role_names.insert(plan_field.name.as_str()) {
                    return Err(TemplatePlanError::RuntimeStatePlanMismatch {
                        contract: contract_name.clone(),
                        message: format!("field role `{}` is duplicated", plan_field.name),
                    });
                }
                if !sil_fields_by_name.contains_key(plan_field.name.as_str()) {
                    return Err(TemplatePlanError::RuntimeStatePlanMismatch {
                        contract: contract_name.clone(),
                        message: format!("field role `{}` does not match any Sil ABI runtime field", plan_field.name),
                    });
                }
            }
        }

        // TODO: Extract route-table structure and template-reference verification into dedicated helpers.
        for (table_id, table) in &self.route_tables {
            let expected_byte_len = table.entries.len() * 32;
            if table.byte_len != expected_byte_len {
                return Err(TemplatePlanError::RouteTableLenMismatch {
                    id: table_id.clone(),
                    byte_len: table.byte_len,
                    expected: expected_byte_len,
                });
            }
            for (expected_index, entry) in table.entries.iter().enumerate() {
                let expected_offset = expected_index * 32;
                if entry.index != expected_index || entry.offset != expected_offset {
                    return Err(TemplatePlanError::RouteTableOffsetMismatch {
                        id: table_id.clone(),
                        index: entry.index,
                        offset: entry.offset,
                        expected: expected_offset,
                    });
                }
                match &entry.leaf {
                    RouteTemplateLeafArtifact::Template { actor, template_id } => {
                        let Some(template) = self.templates.get(template_id) else {
                            return Err(TemplatePlanError::MissingRouteTableTemplate {
                                id: table_id.clone(),
                                actor: actor.clone(),
                                template_id: template_id.clone(),
                            });
                        };
                        if template.actor != *actor {
                            return Err(TemplatePlanError::RouteTableTemplateMismatch {
                                id: table_id.clone(),
                                actor: actor.clone(),
                                template_id: template_id.clone(),
                                template_actor: template.actor.clone(),
                            });
                        }
                    }
                    RouteTemplateLeafArtifact::RouteFamily { family_id, proof_id } => {
                        let Some(family) = self.route_families.get(family_id) else {
                            return Err(TemplatePlanError::MissingRouteTableFamily {
                                id: table_id.clone(),
                                family_id: family_id.clone(),
                            });
                        };
                        let Some(family_table) = self.route_tables.get(&family.table_id) else {
                            return Err(TemplatePlanError::MissingRouteFamilyTable {
                                id: family_id.clone(),
                                table_id: family.table_id.clone(),
                            });
                        };
                        let expected_proof_id = route_template_proof_receipt_id(&family_table.state, &family_table.field);
                        if proof_id != &expected_proof_id {
                            return Err(TemplatePlanError::RouteTableFamilyProofMismatch {
                                id: table_id.clone(),
                                family_id: family_id.clone(),
                                proof_id: proof_id.clone(),
                                expected: expected_proof_id,
                            });
                        }
                    }
                }
            }
        }

        // TODO: Extract runtime-state-to-route-table binding verification into dedicated helpers.
        let mut referenced_route_table_ids = BTreeSet::new();
        for (contract_name, runtime_state) in &self.runtime_states {
            let contract = sil_contracts_by_name
                .get(contract_name)
                .expect("runtime state contract existence was checked when indexing runtime plans");
            let sil_fields_by_name =
                contract.runtime_state.fields.iter().map(|field| (field.name.as_str(), field)).collect::<BTreeMap<_, _>>();
            for field in &runtime_state.field_roles {
                let sil_field = sil_fields_by_name
                    .get(field.name.as_str())
                    .expect("runtime state field role existence was checked when indexing runtime plans");
                let (role_leaves, expected_field_ty) = match &field.role {
                    RuntimeFieldRoleArtifact::TemplateTable { contracts } => {
                        let leaves = contracts
                            .iter()
                            .map(|contract| RuntimeRouteLeafArtifact::Contract { contract: contract.clone() })
                            .collect();
                        (leaves, TypeArtifact::FixedBytes { len: contracts.len() * 32 })
                    }
                    RuntimeFieldRoleArtifact::TemplateDigest { id } => {
                        if !self.route_families.contains_key(id) {
                            return Err(TemplatePlanError::MissingWitnessRouteFamily {
                                id: field.name.clone(),
                                family_id: id.clone(),
                            });
                        }
                        if sil_field.ty != (TypeArtifact::FixedBytes { len: 32 }) {
                            return Err(TemplatePlanError::RuntimeRouteTableMismatch {
                                contract: contract_name.clone(),
                                field: field.name.clone(),
                                id: id.clone(),
                            });
                        }
                        continue;
                    }
                    RuntimeFieldRoleArtifact::TemplateRoot { leaves } => (leaves.clone(), TypeArtifact::FixedBytes { len: 32 }),
                    RuntimeFieldRoleArtifact::Template { contract: target_contract } => {
                        if !self.templates.values().any(|template| template.actor == *target_contract) {
                            return Err(TemplatePlanError::UnknownContract(target_contract.clone()));
                        }
                        if sil_field.ty != (TypeArtifact::FixedBytes { len: 32 }) {
                            return Err(TemplatePlanError::RuntimeStatePlanMismatch {
                                contract: contract_name.clone(),
                                message: format!("template field `{}` must have type `byte[32]`", field.name),
                            });
                        }
                        continue;
                    }
                };
                let table_id = route_template_table_receipt_id(&runtime_state.source, &field.name);
                let Some(table) = self.route_tables.get(&table_id) else {
                    return Err(TemplatePlanError::MissingRuntimeRouteTable {
                        contract: contract_name.clone(),
                        field: field.name.clone(),
                        id: table_id,
                    });
                };
                referenced_route_table_ids.insert(table_id.clone());
                let table_leaves = table.entries.iter().map(|entry| runtime_leaf_for_route_leaf(&entry.leaf)).collect::<Vec<_>>();
                if table.state != runtime_state.source
                    || table.field != field.name
                    || table_leaves != role_leaves
                    || table.byte_len != role_leaves.len() * 32
                    || sil_field.ty != expected_field_ty
                {
                    return Err(TemplatePlanError::RuntimeRouteTableMismatch {
                        contract: contract_name.clone(),
                        field: field.name.clone(),
                        id: table_id,
                    });
                }
            }
        }
        for table_id in self.route_tables.keys() {
            if !referenced_route_table_ids.contains(table_id) {
                return Err(TemplatePlanError::UnreferencedRouteTable { id: table_id.clone() });
            }
        }

        // TODO: Extract route-proof and route-family table verification into dedicated helpers.
        for (proof_id, proof) in &self.route_proofs {
            let Some(table) = self.route_tables.get(&proof.table_id) else {
                return Err(TemplatePlanError::MissingRouteProofTable { id: proof_id.clone(), table_id: proof.table_id.clone() });
            };
            verify_route_template_proof(proof_id, proof, &proof.table_id, table, &self.templates, &self.route_proofs)?;
        }
        for (table_id, table) in &self.route_tables {
            let expected_proof_id = route_template_proof_receipt_id(&table.state, &table.field);
            if !self.route_proofs.contains_key(&expected_proof_id) {
                return Err(TemplatePlanError::MissingRouteProof { table_id: table_id.clone() });
            }
        }
        for (family_id, family) in &self.route_families {
            let Some(table) = self.route_tables.get(&family.table_id) else {
                return Err(TemplatePlanError::MissingRouteFamilyTable { id: family_id.clone(), table_id: family.table_id.clone() });
            };
            for entry in &table.entries {
                if let RouteTemplateLeafArtifact::RouteFamily { family_id: nested_family_id, .. } = &entry.leaf {
                    return Err(TemplatePlanError::NestedRouteFamilyLeaf {
                        id: family_id.clone(),
                        table_id: family.table_id.clone(),
                        family_id: nested_family_id.clone(),
                    });
                }
            }
            let table_actors = table
                .entries
                .iter()
                .filter_map(|entry| match &entry.leaf {
                    RouteTemplateLeafArtifact::Template { actor, .. } => Some(actor.clone()),
                    RouteTemplateLeafArtifact::RouteFamily { .. } => None,
                })
                .collect::<Vec<_>>();
            let direct_template_actor_set = family.entry_actors.iter().map(String::as_str).collect::<BTreeSet<_>>();
            let expected_table_actors =
                family.actors.iter().filter(|actor| !direct_template_actor_set.contains(actor.as_str())).cloned().collect::<Vec<_>>();
            let expected_table_actor_set = expected_table_actors.iter().map(String::as_str).collect::<BTreeSet<_>>();
            let table_actor_set = table_actors.iter().map(String::as_str).collect::<BTreeSet<_>>();
            if table.state != family.state
                || table_actors.len() != expected_table_actor_set.len()
                || table_actor_set != expected_table_actor_set
            {
                return Err(TemplatePlanError::RouteFamilyTableMismatch {
                    id: family_id.clone(),
                    table_id: family.table_id.clone(),
                    expected: format!("state {} table actors {:?}", family.state, expected_table_actors),
                });
            }
        }

        // Handle verification depends on the complete route plan. Validate it
        // only after all fixed compiler context has been checked.
        for (template_id, template) in &self.templates {
            let contract = sil_contracts_by_name
                .get(template.contract.as_str())
                .expect("template contract existence was checked when indexing template receipts");
            verify_actor_type_handle(self, artifact, template_id, template, &template.contract, contract)?;
        }

        // TODO: Extract witness recipe registry verification into dedicated helpers.
        for (recipe_id, recipe) in &self.witness_recipes {
            match &recipe.subject {
                HiddenParamSubjectArtifact::Actor { actor } => {
                    if let Some(template_id) = &recipe.template_id {
                        let Some(template) = self.templates.get(template_id) else {
                            return Err(TemplatePlanError::MissingWitnessTemplate {
                                id: recipe_id.clone(),
                                template_id: template_id.clone(),
                            });
                        };
                        if *actor != template.actor {
                            return Err(TemplatePlanError::WitnessTemplateMismatch {
                                id: recipe_id.clone(),
                                actor: actor.clone(),
                                template_actor: template.actor.clone(),
                            });
                        }
                    } else {
                        let imported = actor.split_once("::").is_some_and(|(app, contract)| {
                            artifact.argent.interfaces.imports.get(app).is_some_and(|actors| actors.contains_key(contract))
                        });
                        if !imported {
                            return Err(TemplatePlanError::MissingWitnessImportedTemplate {
                                id: recipe_id.clone(),
                                actor: actor.clone(),
                            });
                        }
                    }
                }
                HiddenParamSubjectArtifact::ObservedActor { .. } => {}
                HiddenParamSubjectArtifact::SpawnActor { .. } => {}
                HiddenParamSubjectArtifact::ObservedOutputField { .. } => {}
                HiddenParamSubjectArtifact::RouteFamily { family_id } => {
                    if !self.route_families.contains_key(family_id) {
                        return Err(TemplatePlanError::MissingWitnessRouteFamily {
                            id: recipe_id.clone(),
                            family_id: family_id.clone(),
                        });
                    }
                }
                HiddenParamSubjectArtifact::TemplateSelector { .. } => {}
                HiddenParamSubjectArtifact::StateExpansion { .. } => {}
            }
            if let Some(route_proof_id) = &recipe.route_proof_id
                && !self.route_proofs.contains_key(route_proof_id)
            {
                return Err(TemplatePlanError::MissingWitnessRouteProof {
                    id: recipe_id.clone(),
                    route_proof_id: route_proof_id.clone(),
                });
            }
        }

        // TODO: Extract generic per-entry recipe and route verification into dedicated helpers.
        for (actor_name, actor) in &artifact.argent.actors {
            for (entry_name, entry) in &actor.entries {
                let entry_id = format!("{actor_name}::{entry_name}");

                verify_spawns::verify_entry_spawns(&entry_id, entry)?;

                for param in &entry.hidden_params {
                    let Some(recipe) = self.witness_recipes.get(&param.recipe_id) else {
                        return Err(TemplatePlanError::MissingHiddenParamRecipe {
                            entry: entry_id.clone(),
                            param: param.name.clone(),
                            recipe_id: param.recipe_id.clone(),
                        });
                    };
                    if recipe.param != param.name
                        || recipe.subject != param.subject
                        || recipe.purpose != param.purpose
                        || recipe.route_proof_id != param.route_proof_id
                    {
                        return Err(TemplatePlanError::HiddenParamRecipeMismatch {
                            entry: entry_id.clone(),
                            param: param.name.clone(),
                            recipe_id: param.recipe_id.clone(),
                        });
                    }
                }

                for route in &entry.routes {
                    if let RouteSuccessorArtifact::Constructed { actor, template_id, .. } = &route.successor {
                        self.verify_route_template(&entry_id, actor, template_id)?;
                    }
                }
            }
        }

        Ok(())
    }

    fn verify_route_template(&self, entry: &str, actor: &str, template_id: &str) -> std::result::Result<(), TemplatePlanError> {
        let Some(template) = self.templates.get(template_id) else {
            return Err(TemplatePlanError::MissingRouteTemplate {
                entry: entry.to_string(),
                actor: actor.to_string(),
                template_id: template_id.to_string(),
            });
        };
        if template.actor != actor {
            return Err(TemplatePlanError::RouteTemplateMismatch {
                entry: entry.to_string(),
                actor: actor.to_string(),
                template_id: template_id.to_string(),
                template_actor: template.actor.clone(),
            });
        }
        Ok(())
    }
}

/// Verifies one exported actor-type handle against its actor, physical layout,
/// compiled template, and compiler-planned route context.
fn verify_actor_type_handle(
    plan: &TemplatePlanArtifact,
    artifact: &Artifact,
    template_id: &str,
    template: &TemplateReceiptArtifact,
    contract_name: &str,
    contract: &SilContractArtifact,
) -> std::result::Result<(), TemplatePlanError> {
    let mismatch = |message| TemplatePlanError::ActorTypeHandleMismatch { id: template_id.to_string(), message };

    // An expanded actor exposes its base state through the external handle.
    // Other actors expose their owned state directly.
    let actor = artifact.argent.actors.get(&template.actor).ok_or_else(|| mismatch(format!("missing actor `{}`", template.actor)))?;
    let expanded_base = artifact.argent.state_expansions.get(&actor.state).map(|expansion| expansion.base.as_str());
    let source_state = expanded_base.unwrap_or(&actor.state);

    let handle = &template.actor_type_handle;
    if source_state != handle.state {
        return Err(mismatch(format!(
            "handle state `{}` does not match actor `{}` (base) state `{source_state}`",
            handle.state, template.actor,
        )));
    }

    // Split the physical state into leading compiler-owned context and the
    // source state that remains open in the handle.
    let runtime_plan = plan.runtime_states.get(contract_name);
    let expected_context_fields = runtime_plan
        .map(|runtime_state| runtime_state.field_roles.iter().map(|field| field.name.clone()).collect::<Vec<_>>())
        .unwrap_or_default();
    if handle.context_fields != expected_context_fields {
        return Err(mismatch(format!(
            "context fields {:?} do not match compiler-owned runtime fields {:?}",
            handle.context_fields, expected_context_fields
        )));
    }
    let leading_runtime_fields = contract.runtime_state.fields.iter().take(handle.context_fields.len()).collect::<Vec<_>>();
    if leading_runtime_fields.len() != handle.context_fields.len()
        || leading_runtime_fields.iter().zip(&handle.context_fields).any(|(field, expected_name)| field.name != *expected_name)
    {
        return Err(mismatch("context fields are not the leading physical runtime fields".to_string()));
    }
    let handle_state = artifact
        .argent
        .states
        .get(&handle.state)
        .ok_or_else(|| mismatch(format!("missing Argent state layout `{}`", handle.state)))?;
    let open_runtime_fields = &contract.runtime_state.fields[handle.context_fields.len()..];
    if open_runtime_fields.len() != handle_state.fields.len()
        || open_runtime_fields
            .iter()
            .zip(&handle_state.fields)
            .any(|(runtime, source)| runtime.name != source.name || runtime.ty != source.ty)
    {
        return Err(mismatch(format!("runtime fields after the fixed context do not match Argent state layout `{}`", handle.state)));
    }

    // The handle keeps the compiled suffix and extends only the compiled
    // prefix. Its hash must commit to this new template cut.
    let (sil_prefix, _, sil_suffix) = contract
        .compiled
        .script_parts(&contract.compiled.bytecode)
        .ok_or_else(|| mismatch("Sil state span is outside the compiled contract script".to_string()))?;
    let handle_prefix = &handle.template.prefix;
    let handle_suffix = &handle.template.suffix;
    let handle_hash = handle.template.hash;
    if !handle_prefix.starts_with(sil_prefix) {
        return Err(mismatch("prefix does not extend the Sil template prefix".to_string()));
    }
    if handle_suffix != sil_suffix {
        return Err(mismatch("suffix differs from the Sil template suffix".to_string()));
    }
    let expected_handle_hash = silverscript_abi::template_hash(handle_prefix, handle_suffix);
    if handle_hash != expected_handle_hash {
        return Err(mismatch(format!(
            "template hash does not match its prefix and suffix: expected `{}`, found `{}`",
            encode_hex(&expected_handle_hash),
            encode_hex(&handle.template.hash)
        )));
    }

    let context_state =
        RuntimeStateArtifact { source: handle.state.clone(), fields: leading_runtime_fields.into_iter().cloned().collect() };
    let context_script = &handle_prefix[sil_prefix.len()..];

    // Round-trip the prefix context through its typed layout to reject invalid
    // or noncanonical bytes; the template hash commits to this exact encoding.
    let decoded_context = silverscript_abi::decode_runtime_state_script(&artifact.sil_abi, &context_state, context_script)
        .map_err(|err| mismatch(format!("prefix context does not decode according to its runtime fields: {err}")))?;
    let canonical_context = silverscript_abi::encode_runtime_state_script(&artifact.sil_abi, &context_state, &decoded_context)
        .map_err(|err| mismatch(format!("prefix context cannot be canonically encoded: {err}")))?;
    if canonical_context != context_script {
        return Err(mismatch("prefix context is not canonically encoded".to_string()));
    }
    // Finally, compare the actual commitments with the planned routes.
    if let Some(runtime_plan) = runtime_plan {
        for field in &runtime_plan.field_roles {
            let expected = fixed_runtime_context_value(plan, contract_name, runtime_plan, field)?;
            if decoded_context.get(&field.name) != Some(&silverscript_abi::ArtifactValue::Bytes(expected)) {
                return Err(mismatch(format!("context field `{}` does not contain its canonical commitment", field.name)));
            }
        }
    }
    Ok(())
}

/// Resolve one compiler-owned runtime field whose value is fixed by the
/// artifact's canonical route plan.
pub fn fixed_runtime_context_value(
    plan: &(impl TemplatePlanLookup + ?Sized),
    contract_name: &str,
    runtime_state: &RuntimeStatePlanArtifact,
    field: &RuntimeFieldRolePlanArtifact,
) -> std::result::Result<Vec<u8>, TemplatePlanError> {
    let invalid = |message| TemplatePlanError::RuntimeStatePlanMismatch {
        contract: contract_name.to_string(),
        message: format!("field `{}` cannot be fixed as template context: {message}", field.name),
    };
    match &field.role {
        RuntimeFieldRoleArtifact::Template { contract } => sil_template_hash_bytes(plan, contract),
        RuntimeFieldRoleArtifact::TemplateTable { contracts } => {
            let mut table = Vec::with_capacity(contracts.len() * 32);
            for contract in contracts {
                table.extend_from_slice(&sil_template_hash_bytes(plan, contract)?);
            }
            Ok(table)
        }
        RuntimeFieldRoleArtifact::TemplateDigest { id } => {
            let family = plan.route_families().get(id).ok_or_else(|| invalid(format!("missing route family `{id}`")))?;
            let table = plan
                .route_tables()
                .get(&family.table_id)
                .ok_or_else(|| invalid(format!("missing route table `{}`", family.table_id)))?;
            let bytes = fixed_route_table_bytes(plan, contract_name, &family.table_id, table)?;
            Ok(blake3::hash(&bytes).as_bytes().to_vec())
        }
        RuntimeFieldRoleArtifact::TemplateRoot { .. } => {
            let proof_id = route_template_proof_receipt_id(&runtime_state.source, &field.name);
            let proof = plan.route_proofs().get(&proof_id).ok_or_else(|| invalid(format!("missing route proof `{proof_id}`")))?;
            Ok(decode_hash_hex(&proof_id, &proof.root_hex)?.to_vec())
        }
    }
}

fn fixed_route_table_bytes(
    plan: &(impl TemplateHashLookup + ?Sized),
    contract_name: &str,
    table_id: &str,
    table: &RouteTemplateTableArtifact,
) -> std::result::Result<Vec<u8>, TemplatePlanError> {
    let mut bytes = Vec::with_capacity(table.byte_len);
    for entry in &table.entries {
        match &entry.leaf {
            RouteTemplateLeafArtifact::Template { actor, .. } => {
                bytes.extend_from_slice(&sil_template_hash_bytes(plan, actor)?);
            }
            RouteTemplateLeafArtifact::RouteFamily { family_id, .. } => {
                return Err(TemplatePlanError::RuntimeStatePlanMismatch {
                    contract: contract_name.to_string(),
                    message: format!("field `{}` route table `{table_id}` contains nested family `{family_id}`", table.field),
                });
            }
        }
    }
    Ok(bytes)
}

fn sil_template_hash_bytes(plan: &(impl TemplateHashLookup + ?Sized), actor: &str) -> std::result::Result<Vec<u8>, TemplatePlanError> {
    let template = plan.template_hash_by_actor(actor).ok_or_else(|| TemplatePlanError::UnknownContract(actor.to_string()))?;
    Ok(template.hash.to_vec())
}

pub fn actor_interface_id(actor: &str) -> String {
    format!("interface/actor/{actor}")
}

fn collect_struct_type_names<'a>(ty: &'a TypeArtifact, out: &mut VecDeque<&'a str>) {
    match ty {
        TypeArtifact::Struct { name } => out.push_back(name.as_str()),
        TypeArtifact::FixedArray { item, .. } | TypeArtifact::DynamicArray { item } => collect_struct_type_names(item, out),
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
pub fn actor_interface_fingerprint_hex(
    app: &str,
    actor: &str,
    state: &str,
    runtime_fields: &[RuntimeFieldArtifact],
    states: &BTreeMap<&str, &ArgentStateArtifact>,
    state_expansions: &BTreeMap<&str, &StateExpansionArtifact>,
    actor_type_handle_state: &str,
    actor_type_handle_hash: &[u8; 32],
) -> std::result::Result<String, ArtifactIdentityError> {
    #[derive(Serialize)]
    struct ActorInterfaceFingerprint<'a> {
        kind: &'static str,
        app: &'a str,
        actor: &'a str,
        state: &'a str,
        runtime_fields: &'a [RuntimeFieldArtifact],
        states: &'a BTreeMap<&'a str, &'a ArgentStateArtifact>,
        state_expansions: &'a BTreeMap<&'a str, &'a StateExpansionArtifact>,
        actor_type_handle_state: &'a str,
        actor_type_handle_hash_hex: String,
    }

    hash_json(
        "argent/interface/actor/v1",
        &ActorInterfaceFingerprint {
            kind: "actor",
            app,
            actor,
            state,
            runtime_fields,
            states,
            state_expansions,
            actor_type_handle_state,
            actor_type_handle_hash_hex: encode_hex(actor_type_handle_hash),
        },
    )
}

fn hash_json<T: Serialize>(domain: &'static str, value: &T) -> std::result::Result<String, ArtifactIdentityError> {
    let json = serde_json::to_vec(value).map_err(|source| ArtifactIdentityError::Serialize { subject: domain, source })?;
    let hash = blake2b_simd::Params::new().hash_length(32).to_state().update(domain.as_bytes()).update(&json).finalize();
    Ok(encode_hex(hash.as_bytes()))
}

pub fn route_template_table_receipt_id(state: &str, field: &str) -> String {
    format!("route_table/{state}/{field}")
}

pub fn route_template_proof_receipt_id(state: &str, field: &str) -> String {
    format!("route_proof/{state}/{field}")
}

fn runtime_leaf_for_route_leaf(leaf: &RouteTemplateLeafArtifact) -> RuntimeRouteLeafArtifact {
    match leaf {
        RouteTemplateLeafArtifact::Template { actor, .. } => RuntimeRouteLeafArtifact::Contract { contract: actor.clone() },
        RouteTemplateLeafArtifact::RouteFamily { family_id, .. } => RuntimeRouteLeafArtifact::Digest { id: family_id.clone() },
    }
}

fn route_template_leaf_hash(
    table_id: &str,
    leaf: &RouteTemplateLeafArtifact,
    templates: &(impl TemplateHashLookup + ?Sized),
    digest_roots: &BTreeMap<String, String>,
) -> std::result::Result<[u8; 32], TemplatePlanError> {
    match leaf {
        RouteTemplateLeafArtifact::Template { actor, template_id } => {
            let Some(template) = templates.template_hash_by_id(template_id) else {
                return Err(TemplatePlanError::MissingRouteTableTemplate {
                    id: table_id.to_string(),
                    actor: actor.clone(),
                    template_id: template_id.clone(),
                });
            };
            if template.actor != actor {
                return Err(TemplatePlanError::RouteTableTemplateMismatch {
                    id: table_id.to_string(),
                    actor: actor.clone(),
                    template_id: template_id.clone(),
                    template_actor: template.actor.to_string(),
                });
            }
            Ok(*template.hash)
        }
        RouteTemplateLeafArtifact::RouteFamily { family_id, proof_id } => {
            let Some(root_hex) = digest_roots.get(proof_id) else {
                return Err(TemplatePlanError::RouteTableFamilyProofMismatch {
                    id: table_id.to_string(),
                    family_id: family_id.clone(),
                    proof_id: proof_id.clone(),
                    expected: String::new(),
                });
            };
            decode_hash_hex(proof_id, root_hex)
        }
    }
}

pub fn route_template_proof_from_table(
    table_id: &str,
    table: &RouteTemplateTableArtifact,
    templates: &(impl TemplateHashLookup + ?Sized),
    digest_roots: &BTreeMap<String, String>,
) -> std::result::Result<(String, RouteTemplateProofArtifact), TemplatePlanError> {
    let mut leaf_hashes = Vec::with_capacity(table.entries.len());
    let mut leaves = Vec::with_capacity(table.entries.len());
    for entry in &table.entries {
        let leaf_hash = route_template_leaf_hash(table_id, &entry.leaf, templates, digest_roots)?;
        leaf_hashes.push(leaf_hash);
    }

    let layers = route_template_merkle_layers(&leaf_hashes);
    let root_hex = route_template_merkle_root_hex(&layers);
    for (position, (entry, template_hash)) in table.entries.iter().zip(leaf_hashes.iter()).enumerate() {
        leaves.push(RouteTemplateProofLeafArtifact {
            index: entry.index,
            leaf: entry.leaf.clone(),
            hash_hex: encode_hex(template_hash),
            proof: route_template_merkle_proof(&layers, position),
        });
    }

    Ok((
        route_template_proof_receipt_id(&table.state, &table.field),
        RouteTemplateProofArtifact {
            table_id: table_id.to_string(),
            state: table.state.clone(),
            field: table.field.clone(),
            root_hex,
            leaves,
        },
    ))
}

fn verify_route_template_proof(
    proof_id: &str,
    proof: &RouteTemplateProofArtifact,
    table_id: &str,
    table: &RouteTemplateTableArtifact,
    templates: &(impl TemplateHashLookup + ?Sized),
    route_proofs: &BTreeMap<String, RouteTemplateProofArtifact>,
) -> std::result::Result<(), TemplatePlanError> {
    let expected_id = route_template_proof_receipt_id(&table.state, &table.field);
    if proof_id != expected_id
        || proof.table_id != table_id
        || proof.state != table.state
        || proof.field != table.field
        || proof.leaves.len() != table.entries.len()
    {
        return Err(TemplatePlanError::RouteProofTableMismatch { id: proof_id.to_string(), table_id: proof.table_id.clone() });
    }

    let digest_roots = route_proofs.iter().map(|(id, proof)| (id.clone(), proof.root_hex.clone())).collect::<BTreeMap<_, _>>();
    let mut expected_leaf_hashes = Vec::with_capacity(table.entries.len());
    for entry in &table.entries {
        expected_leaf_hashes.push(route_template_leaf_hash(table_id, &entry.leaf, templates, &digest_roots)?);
    }
    let expected_layers = route_template_merkle_layers(&expected_leaf_hashes);
    let expected_root_hex = route_template_merkle_root_hex(&expected_layers);
    if proof.root_hex != expected_root_hex {
        return Err(TemplatePlanError::RouteProofRootMismatch {
            id: proof_id.to_string(),
            expected: expected_root_hex,
            found: proof.root_hex.clone(),
        });
    }

    let root = decode_hash_hex(proof_id, &proof.root_hex)?;
    for (index, (leaf, entry)) in proof.leaves.iter().zip(table.entries.iter()).enumerate() {
        if leaf.index != entry.index || leaf.leaf != entry.leaf {
            return Err(TemplatePlanError::RouteProofTableMismatch { id: proof_id.to_string(), table_id: proof.table_id.clone() });
        }
        if let RouteTemplateLeafArtifact::RouteFamily { family_id, proof_id: leaf_proof_id } = &leaf.leaf
            && leaf_proof_id == proof_id
        {
            return Err(TemplatePlanError::RecursiveRouteFamilyLeaf { id: proof_id.to_string(), family_id: family_id.clone() });
        }
        let expected_hash_hex = encode_hex(&expected_leaf_hashes[index]);
        if leaf.hash_hex != expected_hash_hex {
            return Err(TemplatePlanError::RouteProofLeafHashMismatch {
                id: proof_id.to_string(),
                index,
                expected: expected_hash_hex,
                found: leaf.hash_hex.clone(),
            });
        }
        let expected_proof = route_template_merkle_proof(&expected_layers, index);
        if leaf.proof != expected_proof {
            let resolved = route_template_merkle_proof_root(proof_id, &leaf.hash_hex, &leaf.proof)?;
            return Err(TemplatePlanError::RouteProofMismatch {
                id: proof_id.to_string(),
                index,
                expected: encode_hex(&root),
                found: encode_hex(&resolved),
            });
        }
        let resolved = route_template_merkle_proof_root(proof_id, &leaf.hash_hex, &leaf.proof)?;
        if resolved != root {
            return Err(TemplatePlanError::RouteProofMismatch {
                id: proof_id.to_string(),
                index,
                expected: encode_hex(&root),
                found: encode_hex(&resolved),
            });
        }
    }

    Ok(())
}

fn route_template_merkle_layers(leaves: &[[u8; 32]]) -> Vec<Vec<[u8; 32]>> {
    if leaves.is_empty() {
        return Vec::new();
    }

    let mut layers = vec![leaves.to_vec()];
    while layers.last().expect("layers is non-empty").len() > 1 {
        let current = layers.last().expect("layers is non-empty");
        let mut next = Vec::with_capacity(current.len().div_ceil(2));
        for pair in current.chunks(2) {
            let left = pair[0];
            let right = pair.get(1).copied().unwrap_or(left);
            next.push(route_template_merkle_parent(&left, &right));
        }
        layers.push(next);
    }
    layers
}

fn route_template_merkle_root_hex(layers: &[Vec<[u8; 32]>]) -> String {
    layers.last().and_then(|layer| layer.first()).map(|hash| encode_hex(hash)).unwrap_or_else(route_template_empty_merkle_root_hex)
}

fn route_template_empty_merkle_root_hex() -> String {
    encode_hex(blake3::hash(&[]).as_bytes())
}

fn route_template_merkle_proof(layers: &[Vec<[u8; 32]>], mut index: usize) -> Vec<RouteTemplateProofStepArtifact> {
    let mut proof = Vec::new();
    for layer in layers.iter().take(layers.len().saturating_sub(1)) {
        let is_left_child = index.is_multiple_of(2);
        let sibling_index = if is_left_child { (index + 1).min(layer.len() - 1) } else { index - 1 };
        proof.push(RouteTemplateProofStepArtifact {
            side: if is_left_child { RouteTemplateProofSideArtifact::Right } else { RouteTemplateProofSideArtifact::Left },
            hash_hex: encode_hex(&layer[sibling_index]),
        });
        index /= 2;
    }
    proof
}

fn route_template_merkle_proof_root(
    id: &str,
    leaf_hash_hex: &str,
    proof: &[RouteTemplateProofStepArtifact],
) -> std::result::Result<[u8; 32], TemplatePlanError> {
    let mut resolved = decode_hash_hex(id, leaf_hash_hex)?;
    for step in proof {
        let sibling = decode_hash_hex(id, &step.hash_hex)?;
        resolved = match step.side {
            RouteTemplateProofSideArtifact::Left => route_template_merkle_parent(&sibling, &resolved),
            RouteTemplateProofSideArtifact::Right => route_template_merkle_parent(&resolved, &sibling),
        };
    }
    Ok(resolved)
}

fn route_template_merkle_parent(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    blake3::Hasher::new().update(left).update(right).finalize().into()
}

fn decode_hash_hex(id: &str, hex: &str) -> std::result::Result<[u8; 32], TemplatePlanError> {
    let bytes = decode_hex_for_template(id, hex)?;
    if bytes.len() != 32 {
        return Err(TemplatePlanError::InvalidHex {
            id: id.to_string(),
            message: format!("expected 32-byte hash, found {} bytes", bytes.len()),
        });
    }
    Ok(bytes.try_into().expect("checked hash byte length"))
}

fn decode_hex_for_template(id: &str, hex: &str) -> std::result::Result<Vec<u8>, TemplatePlanError> {
    let mut out = vec![0; hex.len() / 2];
    faster_hex::hex_decode(hex.as_bytes(), &mut out)
        .map_err(|err| TemplatePlanError::InvalidHex { id: id.to_string(), message: err.to_string() })?;
    Ok(out)
}

fn encode_hex(bytes: &[u8]) -> String {
    let mut out = vec![0; bytes.len() * 2];
    faster_hex::hex_encode(bytes, &mut out).expect("hex output buffer has exact length");
    String::from_utf8(out).expect("faster-hex emits ASCII")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn route_commitments_use_blake3() {
        assert_eq!(route_template_empty_merkle_root_hex(), "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262");

        let left = [0x11; 32];
        let right = [0x22; 32];
        let expected = blake3::Hasher::new().update(&left).update(&right).finalize();
        assert_eq!(route_template_merkle_parent(&left, &right), *expected.as_bytes());
    }

    #[test]
    fn interaction_cardinality_defaults_to_one_and_serializes_ranges() {
        let singleton =
            ConsumeArtifact { name: "owner".to_string(), actor: "Account".to_string(), cardinality: CardinalityArtifact::One };
        let singleton_json = serde_json::to_value(&singleton).expect("singleton serializes");
        assert!(singleton_json.get("cardinality").is_none());

        let legacy: ConsumeArtifact = serde_json::from_value(serde_json::json!({
            "name": "owner",
            "actor": "Account"
        }))
        .expect("artifact without cardinality deserializes");
        assert_eq!(legacy.cardinality, CardinalityArtifact::One);

        let range = ConsumeArtifact {
            name: "accounts".to_string(),
            actor: "Account".to_string(),
            cardinality: CardinalityArtifact::Range { minimum: 1, maximum: 3 },
        };
        let range_json = serde_json::to_value(&range).expect("range serializes");
        assert_eq!(
            range_json["cardinality"],
            serde_json::json!({
                "kind": "range",
                "minimum": 1,
                "maximum": 3
            })
        );
        assert_eq!(serde_json::from_value::<ConsumeArtifact>(range_json).expect("range round trips"), range);
    }

    #[test]
    fn lowers_fixed_bytes_as_structural_type() {
        assert_eq!(TypeArtifact::from_parts("byte", Some(32)), TypeArtifact::FixedBytes { len: 32 });
    }

    #[test]
    fn lowers_fixed_non_byte_arrays_as_structural_type() {
        assert_eq!(TypeArtifact::from_parts("int", Some(3)), TypeArtifact::FixedArray { item: Box::new(TypeArtifact::Int), len: 3 });
    }

    #[test]
    fn formats_argent_template_bytes_compactly() {
        let template = ActorTemplateArtifact { prefix: vec![1, 2, 3], suffix: Vec::new(), hash: [4; 32] };
        let json = silverscript_abi::to_pretty_json(&template).expect("template serializes");

        assert!(json.contains(r#""prefix": [1, 2, 3]"#));
        assert!(json.contains(r#""suffix": []"#));
        assert!(
            json.contains(
                r#""hash": [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]"#
            )
        );
    }

    #[test]
    fn route_successor_artifacts_keep_constructed_only_fields_nested() {
        let exact = RouteArtifact { output: "next".to_string(), successor: RouteSuccessorArtifact::ExactSelf };
        let exact_json = serde_json::to_value(exact).expect("exact route serializes");
        assert_eq!(exact_json["successor"]["kind"], "exact_self");
        assert!(exact_json["successor"].get("actor").is_none());
        assert!(exact_json["successor"].get("template_id").is_none());
        assert!(exact_json["successor"].get("state_expr").is_none());

        let constructed = RouteArtifact {
            output: "next".to_string(),
            successor: RouteSuccessorArtifact::Constructed {
                actor: "Peer".to_string(),
                template_id: "template/peer".to_string(),
                state_expr: "next_peer".to_string(),
            },
        };
        let constructed_json = serde_json::to_value(constructed).expect("constructed route serializes");
        assert_eq!(constructed_json["successor"]["kind"], "constructed");
        assert_eq!(constructed_json["successor"]["actor"], "Peer");
        assert!(constructed_json.get("actor").is_none());
    }

    #[test]
    fn deserializes_portable_artifact_without_compiler_ast_values() {
        let json = r#"
        {
          "schema_version": 1,
          "generator": { "name": "argentc", "version": "0.1.0" },
          "app": "Tiny",
          "dependencies": {},
          "root": "examples/tiny.ag",
          "modules": ["examples/tiny.ag"],
          "argent": {
            "template_plan": {
              "templates": {},
              "runtime_states": {
                "Foo": {
                  "source": "FooState",
                  "field_roles": [
                    {
                      "name": "gen__foo_template",
                      "role": { "kind": "template", "contract": "Foo" }
                    }
                  ]
                }
              },
              "witness_recipes": {}
            },
            "states": {
              "FooState": {
                "fields": [{ "name": "owner", "type": { "kind": "fixed_bytes", "len": 32 } }]
              }
            },
            "actors": {
              "Foo": {
                "state": "FooState",
                "abi": { "contract": "Foo" },
                "entries": {}
              }
            }
          },
          "sil_abi": {
            "schema_version": 1,
            "compiler_version": "test",
            "structs": {
              "FooState": {
                "fields": [{ "name": "owner", "type": { "kind": "fixed_bytes", "len": 32 } }]
              }
            },
            "contracts": {
              "Foo": {
                "source_path": "sil/Foo.sil",
                "runtime_state": {
                  "source": "State",
                  "fields": [
                    {
                      "name": "gen__foo_template",
                      "type": { "kind": "fixed_bytes", "len": 32 }
                    },
                    {
                      "name": "owner",
                      "type": { "kind": "fixed_bytes", "len": 32 }
                    }
                  ]
                },
                "entries": {},
                "cov_decl_to_abi": {},
                "delegate_entry_abi": null,
                "compiled": {
                  "bytecode": [],
                  "template_hash": [
                    0, 0, 0, 0, 0, 0, 0, 0,
                    0, 0, 0, 0, 0, 0, 0, 0,
                    0, 0, 0, 0, 0, 0, 0, 0,
                    0, 0, 0, 0, 0, 0, 0, 0
                  ],
                  "state_span": { "offset": 0, "len": 0 }
                }
              }
            }
          }
        }
        "#;

        let artifact: Artifact = serde_json::from_str(json).expect("artifact should deserialize");
        artifact.check_schema_version().expect("schema version should be supported");
        assert_eq!(artifact.actor("Foo").expect("Foo actor exists").abi.contract, "Foo");
        assert_eq!(artifact.argent.template_plan.runtime_states["Foo"].field_roles[0].name, "gen__foo_template");
        assert!(artifact.sil_abi.contract("Foo").expect("Foo contract exists").compiled.bytecode.is_empty());
    }

    #[test]
    fn artifact_id_is_independent_of_root_and_module_paths() {
        let mut first = artifact_with_route_families(BTreeMap::new());
        first.root = "checkout-a/app.ag".to_string();
        first.modules = vec!["checkout-a/app.ag".to_string(), "checkout-a/types.ag".to_string()];

        let mut second = first.clone();
        second.root = "/workspace/checkout-b/app.ag".to_string();
        second.modules = vec!["/workspace/checkout-b/app.ag".to_string(), "/workspace/checkout-b/types.ag".to_string()];

        assert_ne!(first.root, second.root);
        assert_ne!(first.modules, second.modules);
        assert_eq!(first.computed_id_hex().expect("first id computes"), second.computed_id_hex().expect("second id computes"));
    }

    #[test]
    fn artifact_id_binds_direct_dependency_ids() {
        let first = artifact_with_route_families(BTreeMap::new());
        let mut second = first.clone();
        second.dependencies.insert("Dependency".to_string(), "11".repeat(32));

        assert_ne!(first.computed_id_hex().expect("first id computes"), second.computed_id_hex().expect("second id computes"));
    }

    #[test]
    fn legacy_hidden_param_usage_preserves_json_and_artifact_identity() {
        let legacy_param = serde_json::json!({
            "recipe_id": "template/Foo/prefix", "name": "prefix", "type": {"kind": "bytes"},
            "subject": {"kind": "actor", "actor": "Foo"}, "purpose": {"kind": "template_prefix_bytes"}
        });
        let hidden: HiddenParamArtifact = serde_json::from_value(legacy_param.clone()).expect("legacy param");
        assert_eq!(hidden.usage, HiddenParamUsage::General);
        assert_eq!(serde_json::to_value(&hidden).expect("param JSON"), legacy_param);
        let mut explicit_general = legacy_param.clone();
        explicit_general["usage"] = serde_json::json!("general");
        let explicit: HiddenParamArtifact = serde_json::from_value(explicit_general).expect("explicit general");
        assert_eq!(serde_json::to_value(explicit).expect("general JSON"), legacy_param);

        let mut artifact = artifact_with_route_families(BTreeMap::new());
        artifact.argent.actors.get_mut("Mux").unwrap().entries.insert(
            "step".to_string(),
            EntryArtifact {
                kind: EntryKindArtifact::Leader,
                abi: EntryAbiRefArtifact { contract: "Mux".to_string(), entry: "step".to_string() },
                hidden_params: vec![hidden],
                dispatch_bus: None,
                template_selectors: Vec::new(),
                observes: Vec::new(),
                spawns: Vec::new(),
                consumes: Vec::new(),
                emits: EmitArtifact::None,
                routes: Vec::new(),
            },
        );
        artifact.id = artifact.computed_id_hex().expect("legacy identity");
        let legacy_json = serde_json::to_value(&artifact).expect("legacy JSON");
        assert!(legacy_json["argent"]["actors"]["Mux"]["entries"]["step"]["hidden_params"][0].get("usage").is_none());
        let mut decoded: Artifact = serde_json::from_value(legacy_json.clone()).expect("legacy artifact");
        assert_eq!(decoded.computed_id_hex().expect("round-trip identity"), artifact.id);
        assert_eq!(serde_json::to_value(&decoded).expect("round-trip JSON"), legacy_json);
        decoded.argent.actors.get_mut("Mux").unwrap().entries.get_mut("step").unwrap().hidden_params[0].usage =
            HiddenParamUsage::CurrentOutputsOnly;
        assert_eq!(
            serde_json::to_value(&decoded).expect("annotated JSON")["argent"]["actors"]["Mux"]["entries"]["step"]["hidden_params"][0]
                ["usage"],
            "current_outputs_only"
        );
        assert_ne!(decoded.computed_id_hex().expect("annotated identity"), artifact.id);
    }

    #[test]
    fn aggregate_verification_accepts_a_valid_artifact() {
        let mut artifact = empty_artifact();
        artifact.id = artifact.computed_id_hex().expect("artifact id computes");

        artifact.check_consistency().expect("complete artifact is consistent");
    }

    #[test]
    fn aggregate_verification_checks_template_plan_before_identity() {
        let mut artifact = empty_artifact();
        artifact.argent.template_plan.templates.insert(
            "template/missing".to_string(),
            TemplateReceiptArtifact {
                actor: "Missing".to_string(),
                contract: "Missing".to_string(),
                symbol: "gen__missing_template".to_string(),
                sil_template_hash: [0; 32],
                fixed_p2sh: None,
                actor_type_handle: ActorTypeHandleArtifact {
                    state: "MissingState".to_string(),
                    context_fields: Vec::new(),
                    template: ActorTemplateArtifact { prefix: Vec::new(), suffix: Vec::new(), hash: [0; 32] },
                },
            },
        );

        assert!(matches!(
            artifact.check_consistency(),
            Err(ArtifactVerificationError::TemplatePlan(TemplatePlanError::UnknownContract(contract)))
                if contract == "Missing"
        ));
    }

    #[test]
    fn aggregate_verification_checks_identity_last() {
        let artifact = empty_artifact();

        assert!(matches!(
            artifact.check_consistency(),
            Err(ArtifactVerificationError::Identity(ArtifactIdentityError::MissingArtifactId { app }))
                if app == "Tiny"
        ));
    }

    #[test]
    fn rejects_unknown_argent_schema_version() {
        let mut artifact = empty_artifact();
        artifact.schema_version = ARTIFACT_SCHEMA_VERSION + 1;

        let err = artifact.check_schema_version().expect_err("future schema must be rejected");
        assert_eq!(err.artifact, "Argent artifact");
        assert_eq!(err.found, ARTIFACT_SCHEMA_VERSION + 1);
    }

    #[test]
    fn rejects_unknown_sil_abi_schema_version() {
        let mut artifact = empty_artifact();
        artifact.sil_abi.schema_version = SIL_ABI_SCHEMA_VERSION + 1;

        let err = artifact.check_schema_version().expect_err("future Sil ABI schema must be rejected");
        assert_eq!(err.artifact, "Sil ABI artifact");
        assert_eq!(err.found, SIL_ABI_SCHEMA_VERSION + 1);
    }

    #[test]
    fn accepts_sil_contract_without_runtime_state_plan() {
        let mut artifact = empty_artifact();
        artifact.sil_abi.contracts.insert(
            "Foo".to_string(),
            SilContractArtifact {
                source_path: "sil/Foo.sil".to_string(),
                runtime_state: RuntimeStateArtifact { source: "State".to_string(), fields: Vec::new() },
                entries: BTreeMap::new(),
                cov_decl_to_abi: BTreeMap::new(),
                delegate_entry_abi: None,
                compiled: CompiledContractArtifact {
                    bytecode: Vec::new(),
                    template_hash: [0; 32],
                    state_span: StateSpanArtifact { offset: 0, len: 0 },
                },
            },
        );

        artifact.check_template_plan_consistency().expect("missing runtime state plan means all fields are source");
    }

    #[test]
    fn template_plan_requires_one_receipt_per_local_actor() {
        let artifact = artifact_with_route_families(BTreeMap::new());
        artifact.check_template_plan_consistency().expect("one receipt per local actor is consistent");

        let id = test_template_receipt_id("Mux");
        let mut missing = artifact.clone();
        missing.argent.template_plan.templates.remove(&id);
        assert_eq!(
            missing.check_template_plan_consistency(),
            Err(TemplatePlanError::MissingTemplateReceipt { actor: "Mux".to_string() })
        );

        let mut duplicate = artifact.clone();
        let receipt = artifact.argent.template_plan.templates[&id].clone();
        duplicate.argent.template_plan.templates.insert("template/another_mux".to_string(), receipt);
        assert_eq!(
            duplicate.check_template_plan_consistency(),
            Err(TemplatePlanError::DuplicateTemplateActor { actor: "Mux".to_string() })
        );

        let mut unknown = artifact;
        unknown.argent.actors.remove("Mux");
        assert_eq!(
            unknown.check_template_plan_consistency(),
            Err(TemplatePlanError::UnknownTemplateActor { id, actor: "Mux".to_string() })
        );
    }

    #[test]
    fn rejects_duplicate_actor_in_route_family_receipt() {
        let artifact = artifact_with_route_families(BTreeMap::from([(
            "route_family/BoardState/mux".to_string(),
            RouteTemplateFamilyArtifact {
                state: "BoardState".to_string(),
                representative_actor: "Mux".to_string(),
                entry_actors: vec!["Mux".to_string()],
                table_id: "route_table/BoardState/gen__mux_routes".to_string(),
                actors: vec!["Mux".to_string(), "Mux".to_string()],
            },
        )]));

        let err = artifact.check_template_plan_consistency().expect_err("duplicate actor must be rejected");
        assert_eq!(
            err,
            TemplatePlanError::DuplicateRouteFamilyActor { id: "route_family/BoardState/mux".to_string(), actor: "Mux".to_string() }
        );
    }

    #[test]
    fn rejects_route_family_representative_outside_the_family() {
        let artifact = artifact_with_route_families(BTreeMap::from([(
            "route_family/BoardState/unknown".to_string(),
            RouteTemplateFamilyArtifact {
                state: "BoardState".to_string(),
                representative_actor: "Unknown".to_string(),
                entry_actors: Vec::new(),
                table_id: "route_table/BoardState/gen__unknown_routes".to_string(),
                actors: vec!["Mux".to_string(), "Player".to_string()],
            },
        )]));

        let err = artifact.check_template_plan_consistency().expect_err("foreign representative must be rejected");
        assert_eq!(
            err,
            TemplatePlanError::RouteFamilyRepresentativeOutsideFamily {
                id: "route_family/BoardState/unknown".to_string(),
                representative: "Unknown".to_string(),
            }
        );
    }

    #[test]
    fn rejects_route_family_state_mismatch() {
        let artifact = artifact_with_route_families(BTreeMap::from([(
            "route_family/BoardState/mux".to_string(),
            RouteTemplateFamilyArtifact {
                state: "BoardState".to_string(),
                representative_actor: "Mux".to_string(),
                entry_actors: vec!["Mux".to_string()],
                table_id: "route_table/BoardState/gen__mux_routes".to_string(),
                actors: vec!["Mux".to_string(), "Player".to_string()],
            },
        )]));

        let err = artifact.check_template_plan_consistency().expect_err("state mismatch must be rejected");
        assert_eq!(
            err,
            TemplatePlanError::RouteFamilyStateMismatch {
                id: "route_family/BoardState/mux".to_string(),
                actor: "Player".to_string(),
                expected: "BoardState".to_string(),
                found: "PlayerState".to_string()
            }
        );
    }

    #[test]
    fn rejects_nested_route_family_table_leaf() {
        let template_hash_hex = "00".repeat(32);
        let templates = ["Mux", "Pawn", "Knight", "Bishop"]
            .into_iter()
            .map(|actor| {
                (
                    test_template_receipt_id(actor),
                    TemplateReceiptArtifact {
                        actor: actor.to_string(),
                        contract: actor.to_string(),
                        symbol: format!("gen__{}_template", actor.to_ascii_lowercase()),
                        sil_template_hash: [0; 32],
                        fixed_p2sh: None,
                        actor_type_handle: ActorTypeHandleArtifact {
                            state: "BoardState".to_string(),
                            context_fields: Vec::new(),
                            template: ActorTemplateArtifact { prefix: Vec::new(), suffix: Vec::new(), hash: [0; 32] },
                        },
                    },
                )
            })
            .collect::<BTreeMap<_, _>>();

        let inner_family_id = "route_family/BoardState/knight".to_string();
        let inner_table_id = route_template_table_receipt_id("BoardState", "gen__knight_routes");
        let inner_table = RouteTemplateTableArtifact {
            state: "BoardState".to_string(),
            field: "gen__knight_routes".to_string(),
            byte_len: 32,
            entries: vec![RouteTemplateTableEntryArtifact {
                index: 0,
                offset: 0,
                leaf: RouteTemplateLeafArtifact::Template {
                    actor: "Bishop".to_string(),
                    template_id: test_template_receipt_id("Bishop"),
                },
            }],
        };
        let (inner_proof_id, inner_proof) =
            route_template_proof_from_table(&inner_table_id, &inner_table, &templates, &BTreeMap::new())
                .expect("inner proof is valid");

        let outer_table_id = route_template_table_receipt_id("BoardState", "gen__mux_routes");
        let outer_table = RouteTemplateTableArtifact {
            state: "BoardState".to_string(),
            field: "gen__mux_routes".to_string(),
            byte_len: 64,
            entries: vec![
                RouteTemplateTableEntryArtifact {
                    index: 0,
                    offset: 0,
                    leaf: RouteTemplateLeafArtifact::Template {
                        actor: "Pawn".to_string(),
                        template_id: test_template_receipt_id("Pawn"),
                    },
                },
                RouteTemplateTableEntryArtifact {
                    index: 1,
                    offset: 32,
                    leaf: RouteTemplateLeafArtifact::RouteFamily {
                        family_id: inner_family_id.clone(),
                        proof_id: inner_proof_id.clone(),
                    },
                },
            ],
        };
        let digest_roots = BTreeMap::from([(inner_proof_id.clone(), inner_proof.root_hex.clone())]);
        let (outer_proof_id, outer_proof) =
            route_template_proof_from_table(&outer_table_id, &outer_table, &templates, &digest_roots).expect("outer proof is valid");

        let artifact = Artifact {
            schema_version: ARTIFACT_SCHEMA_VERSION,
            id: String::new(),
            generator: GeneratorArtifact { name: "argentc".to_string(), version: "0.1.0".to_string() },
            app: "NestedFamily".to_string(),
            dependencies: BTreeMap::new(),
            root: "nested.ag".to_string(),
            modules: Vec::new(),
            argent: ArgentArtifact {
                dispatch_methods: Vec::new(),
                open_lineage: false,
                interfaces: InterfaceSetArtifact::default(),
                template_plan: TemplatePlanArtifact {
                    templates,
                    runtime_states: BTreeMap::from([
                        (
                            "Mux".to_string(),
                            RuntimeStatePlanArtifact {
                                source: "BoardState".to_string(),
                                field_roles: vec![RuntimeFieldRolePlanArtifact {
                                    name: "gen__mux_routes".to_string(),
                                    role: RuntimeFieldRoleArtifact::TemplateRoot {
                                        leaves: vec![
                                            RuntimeRouteLeafArtifact::Contract { contract: "Pawn".to_string() },
                                            RuntimeRouteLeafArtifact::Digest { id: inner_family_id.clone() },
                                        ],
                                    },
                                }],
                            },
                        ),
                        (
                            "Knight".to_string(),
                            RuntimeStatePlanArtifact {
                                source: "BoardState".to_string(),
                                field_roles: vec![RuntimeFieldRolePlanArtifact {
                                    name: "gen__knight_routes".to_string(),
                                    role: RuntimeFieldRoleArtifact::TemplateTable { contracts: vec!["Bishop".to_string()] },
                                }],
                            },
                        ),
                    ]),
                    route_tables: BTreeMap::from([(outer_table_id.clone(), outer_table), (inner_table_id.clone(), inner_table)]),
                    route_proofs: BTreeMap::from([(outer_proof_id, outer_proof), (inner_proof_id, inner_proof)]),
                    route_families: BTreeMap::from([
                        (
                            "route_family/BoardState/mux".to_string(),
                            RouteTemplateFamilyArtifact {
                                state: "BoardState".to_string(),
                                representative_actor: "Mux".to_string(),
                                entry_actors: vec!["Mux".to_string()],
                                table_id: outer_table_id,
                                actors: vec!["Mux".to_string(), "Pawn".to_string()],
                            },
                        ),
                        (
                            inner_family_id.clone(),
                            RouteTemplateFamilyArtifact {
                                state: "BoardState".to_string(),
                                representative_actor: "Knight".to_string(),
                                entry_actors: vec!["Knight".to_string()],
                                table_id: inner_table_id,
                                actors: vec!["Knight".to_string(), "Bishop".to_string()],
                            },
                        ),
                    ]),
                    witness_recipes: BTreeMap::new(),
                },
                states: BTreeMap::new(),
                state_expansions: BTreeMap::new(),
                actor_enums: BTreeMap::new(),
                actors: ["Mux", "Pawn", "Knight", "Bishop"]
                    .into_iter()
                    .map(|actor| {
                        (
                            actor.to_string(),
                            ActorArtifact {
                                state: "BoardState".to_string(),
                                abi: ActorAbiRefArtifact { contract: actor.to_string() },
                                leader_for: Vec::new(),
                                entries: BTreeMap::new(),
                            },
                        )
                    })
                    .collect(),
            },
            sil_abi: SilAbiArtifact {
                schema_version: SIL_ABI_SCHEMA_VERSION,
                compiler_version: "test".to_string(),
                structs: BTreeMap::new(),
                contracts: BTreeMap::from([
                    (
                        "Mux".to_string(),
                        test_contract(
                            "Mux",
                            "BoardState",
                            vec![RuntimeFieldArtifact {
                                name: "gen__mux_routes".to_string(),
                                ty: TypeArtifact::FixedBytes { len: 32 },
                            }],
                            &template_hash_hex,
                        ),
                    ),
                    ("Pawn".to_string(), test_contract("Pawn", "BoardState", Vec::new(), &template_hash_hex)),
                    (
                        "Knight".to_string(),
                        test_contract(
                            "Knight",
                            "BoardState",
                            vec![RuntimeFieldArtifact {
                                name: "gen__knight_routes".to_string(),
                                ty: TypeArtifact::FixedBytes { len: 32 },
                            }],
                            &template_hash_hex,
                        ),
                    ),
                    ("Bishop".to_string(), test_contract("Bishop", "BoardState", Vec::new(), &template_hash_hex)),
                ]),
            },
        };

        let err = artifact.check_template_plan_consistency().expect_err("nested family tables must be rejected");
        assert_eq!(
            err,
            TemplatePlanError::NestedRouteFamilyLeaf {
                id: "route_family/BoardState/mux".to_string(),
                table_id: "route_table/BoardState/gen__mux_routes".to_string(),
                family_id: inner_family_id
            }
        );
    }

    fn artifact_with_route_families(route_families: BTreeMap<String, RouteTemplateFamilyArtifact>) -> Artifact {
        let mut artifact = empty_artifact();
        artifact.argent.template_plan.route_families = route_families;
        let hash = silverscript_abi::template_hash(&[], &[]);
        for (actor, state) in [("Mux", "BoardState"), ("Player", "PlayerState")] {
            artifact.argent.actors.insert(
                actor.to_string(),
                ActorArtifact {
                    state: state.to_string(),
                    abi: ActorAbiRefArtifact { contract: actor.to_string() },
                    leader_for: Vec::new(),
                    entries: BTreeMap::new(),
                },
            );
            artifact.argent.states.insert(state.to_string(), ArgentStateArtifact { fields: Vec::new() });
            artifact.sil_abi.contracts.insert(actor.to_string(), test_contract(actor, state, Vec::new(), &encode_hex(&hash)));
            artifact.argent.template_plan.templates.insert(
                test_template_receipt_id(actor),
                TemplateReceiptArtifact {
                    actor: actor.to_string(),
                    contract: actor.to_string(),
                    symbol: format!("gen__{}_template", actor.to_ascii_lowercase()),
                    sil_template_hash: hash,
                    fixed_p2sh: None,
                    actor_type_handle: ActorTypeHandleArtifact {
                        state: state.to_string(),
                        context_fields: Vec::new(),
                        template: ActorTemplateArtifact { prefix: Vec::new(), suffix: Vec::new(), hash },
                    },
                },
            );
        }
        artifact
    }

    fn empty_artifact() -> Artifact {
        Artifact {
            schema_version: ARTIFACT_SCHEMA_VERSION,
            id: String::new(),
            generator: GeneratorArtifact { name: "argentc".to_string(), version: "0.1.0".to_string() },
            app: "Tiny".to_string(),
            dependencies: BTreeMap::new(),
            root: "tiny.ag".to_string(),
            modules: Vec::new(),
            argent: ArgentArtifact {
                dispatch_methods: Vec::new(),
                open_lineage: false,
                template_plan: TemplatePlanArtifact::default(),
                interfaces: InterfaceSetArtifact::default(),
                states: BTreeMap::new(),
                state_expansions: BTreeMap::new(),
                actor_enums: BTreeMap::new(),
                actors: BTreeMap::new(),
            },
            sil_abi: SilAbiArtifact {
                schema_version: SIL_ABI_SCHEMA_VERSION,
                compiler_version: "test".to_string(),
                structs: BTreeMap::new(),
                contracts: BTreeMap::new(),
            },
        }
    }

    fn test_contract(name: &str, state: &str, fields: Vec<RuntimeFieldArtifact>, template_hash: &str) -> SilContractArtifact {
        SilContractArtifact {
            source_path: format!("sil/{name}.sil"),
            runtime_state: RuntimeStateArtifact { source: state.to_string(), fields },
            entries: BTreeMap::new(),
            cov_decl_to_abi: BTreeMap::new(),
            delegate_entry_abi: None,
            compiled: CompiledContractArtifact {
                bytecode: Vec::new(),
                template_hash: decode_hash_hex(name, template_hash).expect("test template hash is valid"),
                state_span: StateSpanArtifact { offset: 0, len: 0 },
            },
        }
    }

    fn test_template_receipt_id(actor: &str) -> String {
        format!("template/{}", actor.to_ascii_lowercase())
    }

    #[test]
    fn structure_consistency_checks_serving_entries_and_dispatch_prefix() {
        use dispatch::{BUS_PARAMETER, DISPATCH_CODEC_VERSION, DispatchBus, DispatchMethod, DispatchType, bus_parameter_name};

        let method = DispatchMethod {
            version: DISPATCH_CODEC_VERSION,
            interface: "Service".to_string(),
            method: "read".to_string(),
            params: Vec::new(),
            result: DispatchType::Int,
        };
        let bus_name = bus_parameter_name(0);
        let mut artifact = empty_artifact();
        artifact.argent.dispatch_methods.push(method.clone());
        let mut contract = test_contract("Foo", "State", Vec::new(), &"11".repeat(32));
        contract.entries.insert(
            "run".to_string(),
            SilEntryArtifact {
                dispatch_tag: DispatchTag::from([1, 2, 3, 4]),
                params: vec![ParamArtifact { name: bus_name, ty: TypeArtifact::Bytes }],
            },
        );
        artifact.sil_abi.contracts.insert("Foo".to_string(), contract);
        let mut entry = EntryArtifact {
            kind: EntryKindArtifact::Leader,
            abi: EntryAbiRefArtifact { contract: "Foo".to_string(), entry: "run".to_string() },
            hidden_params: Vec::new(),
            dispatch_bus: Some(DispatchBus::Serve { method }),
            template_selectors: Vec::new(),
            observes: Vec::new(),
            spawns: vec![SpawnArtifact { name: "spawn".to_string(), covenant: "child".to_string(), outputs: Vec::new() }],
            consumes: vec![ConsumeArtifact {
                name: "peer".to_string(),
                actor: "Foo".to_string(),
                cardinality: CardinalityArtifact::Range { minimum: 0, maximum: 2 },
            }],
            emits: EmitArtifact::None,
            routes: Vec::new(),
        };
        artifact.argent.actors.insert(
            "Foo".to_string(),
            ActorArtifact {
                state: "State".to_string(),
                abi: ActorAbiRefArtifact { contract: "Foo".to_string() },
                leader_for: Vec::new(),
                entries: BTreeMap::from([("run".to_string(), entry.clone())]),
            },
        );
        artifact.check_structure_consistency().expect("serving leader with optional consumes and a spawn is valid");

        let check_entry = |entry| {
            let mut candidate = artifact.clone();
            candidate.argent.actors.get_mut("Foo").unwrap().entries.insert("run".to_string(), entry);
            candidate.check_structure_consistency()
        };
        entry.kind = EntryKindArtifact::Delegate;
        assert!(matches!(
            check_entry(entry.clone()),
            Err(StructureVerificationError::InvalidDispatch(message)) if message.contains("must be a leader")
        ));
        entry.kind = EntryKindArtifact::Leader;

        for cardinality in [CardinalityArtifact::One, CardinalityArtifact::Range { minimum: 1, maximum: 2 }] {
            entry.consumes[0].cardinality = cardinality;
            check_entry(entry.clone()).expect("serving leader with required consumes is valid");
        }

        entry.hidden_params.push(HiddenParamArtifact {
            name: "gen__suffix".to_string(),
            ty: TypeArtifact::Bytes,
            recipe_id: "recipe/0".to_string(),
            subject: HiddenParamSubjectArtifact::Actor { actor: "Foo".to_string() },
            purpose: HiddenParamPurposeArtifact::TemplateSuffixBytes,
            usage: HiddenParamUsage::default(),
            route_proof_id: None,
        });
        assert_eq!(
            check_entry(entry.clone()),
            Err(StructureVerificationError::HiddenParamsAbiMismatch {
                actor: "Foo".to_string(),
                entry: "run".to_string(),
                abi_entry: "run".to_string(),
                message: "Sil entry has 1 total params, but the dispatch prefix requires 1 and the hidden suffix requires 1"
                    .to_string(),
            })
        );

        entry.hidden_params.clear();
        entry.dispatch_bus = Some(DispatchBus::Empty);
        artifact.argent.actors.get_mut("Foo").unwrap().entries.insert("run".to_string(), entry);
        artifact.sil_abi.contracts.get_mut("Foo").unwrap().entries.get_mut("run").unwrap().params[0].name = BUS_PARAMETER.to_string();
        assert!(matches!(
            artifact.check_structure_consistency(),
            Err(StructureVerificationError::InvalidDispatch(message)) if message.contains("at least one serving entry")
        ));
    }

    #[test]
    fn structure_consistency_rejects_invalid_expansions_and_abi_drift() {
        let mut base = empty_artifact();
        let base_fields = vec![ArgentFieldArtifact {
            name: "slot".to_string(),
            ty: TypeArtifact::FixedBytes { len: 32 },
            source_type: None,
            virtual_slot: true,
        }];
        base.argent.states.insert("Base".to_string(), ArgentStateArtifact { fields: base_fields.clone() });
        base.argent.states.insert(
            "Mem".to_string(),
            ArgentStateArtifact {
                fields: vec![ArgentFieldArtifact {
                    name: "n".to_string(),
                    ty: TypeArtifact::Int,
                    source_type: None,
                    virtual_slot: false,
                }],
            },
        );
        base.argent.states.insert("Exp1".to_string(), ArgentStateArtifact { fields: base_fields.clone() });
        base.argent.states.insert("Exp2".to_string(), ArgentStateArtifact { fields: base_fields });
        let mut contract = test_contract("Foo", "Base", Vec::new(), &"11".repeat(32));
        contract.entries.insert(
            "run".to_string(),
            SilEntryArtifact {
                dispatch_tag: DispatchTag::from([1, 2, 3, 4]),
                params: vec![ParamArtifact { name: "x".to_string(), ty: TypeArtifact::Int }],
            },
        );
        base.sil_abi.contracts.insert("Foo".to_string(), contract);
        let actor = ActorArtifact {
            state: "Base".to_string(),
            abi: ActorAbiRefArtifact { contract: "Foo".to_string() },
            leader_for: Vec::new(),
            entries: BTreeMap::from([(
                "run".to_string(),
                EntryArtifact {
                    kind: EntryKindArtifact::Leader,
                    abi: EntryAbiRefArtifact { contract: "Foo".to_string(), entry: "run".to_string() },
                    hidden_params: Vec::new(),
                    dispatch_bus: None,
                    template_selectors: Vec::new(),
                    observes: Vec::new(),
                    spawns: Vec::new(),
                    consumes: Vec::new(),
                    emits: EmitArtifact::None,
                    routes: Vec::new(),
                },
            )]),
        };
        base.argent.actors.insert("Foo".to_string(), actor);
        base.check_structure_consistency().expect("baseline structure is valid");

        // Self-cyclic expansion
        let mut cyclic = base.clone();
        cyclic
            .argent
            .state_expansions
            .insert("Base".to_string(), StateExpansionArtifact { base: "Base".to_string(), digests: Vec::new() });
        assert!(matches!(cyclic.check_structure_consistency(), Err(StructureVerificationError::InvalidStateExpansion { .. })));

        // Chained multi-hop expansion
        let mut chained = base.clone();
        chained.argent.state_expansions.insert(
            "Exp1".to_string(),
            StateExpansionArtifact {
                base: "Base".to_string(),
                digests: vec![StateDigestExpansionArtifact { field: "slot".to_string(), state: "Mem".to_string() }],
            },
        );
        chained
            .argent
            .state_expansions
            .insert("Exp2".to_string(), StateExpansionArtifact { base: "Exp1".to_string(), digests: Vec::new() });
        assert!(matches!(chained.check_structure_consistency(), Err(StructureVerificationError::InvalidStateExpansion { .. })));

        // Missing entry ABI
        let mut bad_abi = base.clone();
        bad_abi.argent.actors.get_mut("Foo").unwrap().entries.get_mut("run").unwrap().abi.entry = "missing".to_string();
        assert!(matches!(bad_abi.check_structure_consistency(), Err(StructureVerificationError::InvalidEntryAbi { .. })));

        // Cross-mapped entry ABI to a different existing Sil entry
        let mut cross_abi = base.clone();
        cross_abi.sil_abi.contracts.get_mut("Foo").unwrap().entries.insert(
            "other".to_string(),
            SilEntryArtifact {
                dispatch_tag: DispatchTag::from([5, 6, 7, 8]),
                params: vec![ParamArtifact { name: "x".to_string(), ty: TypeArtifact::Int }],
            },
        );
        cross_abi.argent.actors.get_mut("Foo").unwrap().entries.get_mut("run").unwrap().abi.entry = "other".to_string();
        assert!(matches!(cross_abi.check_structure_consistency(), Err(StructureVerificationError::InvalidEntryAbi { .. })));

        // Mismatched trailing hidden_params
        let mut bad_hidden = base.clone();
        bad_hidden.argent.actors.get_mut("Foo").unwrap().entries.get_mut("run").unwrap().hidden_params.push(HiddenParamArtifact {
            name: "gen__missing".to_string(),
            ty: TypeArtifact::Bytes,
            recipe_id: "recipe/0".to_string(),
            subject: HiddenParamSubjectArtifact::Actor { actor: "Foo".to_string() },
            purpose: HiddenParamPurposeArtifact::TemplatePrefixBytes,
            usage: HiddenParamUsage::default(),
            route_proof_id: None,
        });
        assert!(matches!(bad_hidden.check_structure_consistency(), Err(StructureVerificationError::HiddenParamsAbiMismatch { .. })));

        // Incomplete hidden_params omitting an earlier gen__* Sil parameter
        let mut partial_hidden = base.clone();
        partial_hidden.sil_abi.contracts.get_mut("Foo").unwrap().entries.get_mut("run").unwrap().params.extend([
            ParamArtifact { name: "gen__prefix".to_string(), ty: TypeArtifact::Bytes },
            ParamArtifact { name: "gen__suffix".to_string(), ty: TypeArtifact::Bytes },
        ]);
        partial_hidden.argent.actors.get_mut("Foo").unwrap().entries.get_mut("run").unwrap().hidden_params.push(HiddenParamArtifact {
            name: "gen__suffix".to_string(),
            ty: TypeArtifact::Bytes,
            recipe_id: "recipe/1".to_string(),
            subject: HiddenParamSubjectArtifact::Actor { actor: "Foo".to_string() },
            purpose: HiddenParamPurposeArtifact::TemplateSuffixBytes,
            usage: HiddenParamUsage::default(),
            route_proof_id: None,
        });
        assert!(matches!(
            partial_hidden.check_structure_consistency(),
            Err(StructureVerificationError::HiddenParamsAbiMismatch { .. })
        ));

        // Valid 1-hop expansion (memory state uses explicit byte[32], not virtual)
        let mut valid_exp = base.clone();
        valid_exp.argent.states.insert(
            "MemWithDigest".to_string(),
            ArgentStateArtifact {
                fields: vec![ArgentFieldArtifact {
                    name: "inner_digest".to_string(),
                    ty: TypeArtifact::FixedBytes { len: 32 },
                    source_type: None,
                    virtual_slot: false,
                }],
            },
        );
        valid_exp.argent.state_expansions.insert(
            "Exp1".to_string(),
            StateExpansionArtifact {
                base: "Base".to_string(),
                digests: vec![StateDigestExpansionArtifact { field: "slot".to_string(), state: "MemWithDigest".to_string() }],
            },
        );
        valid_exp.check_structure_consistency().expect("valid 1-hop expansion with concrete memory state passes");

        // Expanded state storage fields disagree with base state
        let mut mismatched_storage = valid_exp.clone();
        mismatched_storage.argent.states.get_mut("Exp1").unwrap().fields.push(ArgentFieldArtifact {
            name: "extra".to_string(),
            ty: TypeArtifact::Int,
            source_type: None,
            virtual_slot: false,
        });
        assert!(matches!(
            mismatched_storage.check_structure_consistency(),
            Err(StructureVerificationError::InvalidStateExpansion { .. })
        ));

        // Digest memory target itself is an expanded state (2-hop through memory target)
        let mut expanded_memory = valid_exp.clone();
        expanded_memory.argent.state_expansions.insert(
            "Exp2".to_string(),
            StateExpansionArtifact {
                base: "Base".to_string(),
                digests: vec![StateDigestExpansionArtifact { field: "slot".to_string(), state: "Exp1".to_string() }],
            },
        );
        assert!(matches!(
            expanded_memory.check_structure_consistency(),
            Err(StructureVerificationError::InvalidStateExpansion { .. })
        ));

        // Empty expansion digests
        let mut empty_digests = base.clone();
        empty_digests
            .argent
            .state_expansions
            .insert("Exp1".to_string(), StateExpansionArtifact { base: "Base".to_string(), digests: Vec::new() });
        assert!(matches!(empty_digests.check_structure_consistency(), Err(StructureVerificationError::InvalidStateExpansion { .. })));

        // Empty memory state
        let mut empty_mem = base.clone();
        empty_mem.argent.states.insert("EmptyMem".to_string(), ArgentStateArtifact { fields: Vec::new() });
        empty_mem.argent.state_expansions.insert(
            "Exp1".to_string(),
            StateExpansionArtifact {
                base: "Base".to_string(),
                digests: vec![StateDigestExpansionArtifact { field: "slot".to_string(), state: "EmptyMem".to_string() }],
            },
        );
        assert!(matches!(empty_mem.check_structure_consistency(), Err(StructureVerificationError::InvalidStateExpansion { .. })));

        // Memory state containing a virtual field
        let mut virtual_mem = base;
        virtual_mem.argent.states.insert(
            "VirtualMem".to_string(),
            ArgentStateArtifact {
                fields: vec![
                    ArgentFieldArtifact { name: "count".to_string(), ty: TypeArtifact::Int, source_type: None, virtual_slot: false },
                    ArgentFieldArtifact {
                        name: "nested_virtual".to_string(),
                        ty: TypeArtifact::FixedBytes { len: 32 },
                        source_type: None,
                        virtual_slot: true,
                    },
                ],
            },
        );
        virtual_mem.argent.state_expansions.insert(
            "Exp1".to_string(),
            StateExpansionArtifact {
                base: "Base".to_string(),
                digests: vec![StateDigestExpansionArtifact { field: "slot".to_string(), state: "VirtualMem".to_string() }],
            },
        );
        assert!(matches!(
            virtual_mem.check_structure_consistency(),
            Err(StructureVerificationError::InvalidStateExpansion { ref message, .. }) if message.contains("cannot contain virtual field `nested_virtual`")
        ));
    }
}
