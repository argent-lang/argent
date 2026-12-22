//! Lowers structured Argent entry bodies into generated Sil statements.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

use crate::compiler::model::{
    AppCompilationContext, BoundRouteActor, CallableId, ClauseActorTypeRef, CovenantGroup, CovenantIdSource, CurrentInputGroupPolicy,
    EntryInputReferenceId, EntryInteraction, EntryOutputPlan, InputReferenceOrigin, InteractionId, InteractionLocation,
    InteractionSource, ObservedOutputFieldWitnessSpec, ObservedTemplateSource, OutputProofRequirement, ResolvedSuccessor,
    SourceStateId, StaticActorId, TemplateSelector, TemplateWitnessSource, WitnessAbiType, WitnessPlan, observed_is_dynamic_binding,
};
use crate::compiler::resolve::{Binding, LocalId, ResolvedName};
use crate::compiler::syntax::body::RouteArity;
use crate::compiler::syntax::node::{ChildEdge, EntryId, RootSlot, SourceNodeCursor, SymbolKind};
use crate::compiler::syntax::word;
use crate::compiler::syntax::*;
use crate::error::{ArgentError, Result};
// Body lowering uses model plans and Sil-local materialization helpers.
use super::ast as sil;
use super::contract::ContractLowerer;
use super::expr::CoSpentLowerer;
use super::names::*;
use super::state_boundary::{
    EntryInputReferencePlan, OutputStateTarget, OutputValidationContext, PlannedEntryInputReference, PlannedOutputValidation,
    authored_state_payload_digest_ast, output_state_target, plan_actor_output_state, plan_entry_input_references,
    plan_output_validation, plan_selector_output_state,
};
use super::state_types::StateValueTypes;
use super::state_types::{lower_bound_type, source_type_ref};
use sil::visit::{AstVisitorMut, walk_expr_mut, walk_statement_mut};

// Genesis output validation uses version-0 P2SH scripts of fixed length.
pub(in crate::compiler::codegen) const P2SH_SPK_VERSION: [u8; 2] = [0, 0];
pub(in crate::compiler::codegen) const SPK_VERSION_LEN: usize = P2SH_SPK_VERSION.len();
pub(in crate::compiler::codegen) const P2SH_SCRIPT_LEN: usize = 35;

#[cfg(test)]
#[path = "body/range_tests.rs"]
mod range_tests;

pub(in crate::compiler::codegen) struct LoweredEntryBody<'src> {
    pub(in crate::compiler::codegen) digest_helpers: BTreeSet<SourceStateId>,
    pub(in crate::compiler::codegen) authored_statements: Vec<sil::Statement<'src>>,
}

/// One entry function and its contract-level helper requirements.
pub(in crate::compiler::codegen) struct LoweredEntry<'src> {
    pub(in crate::compiler::codegen) function: sil::FunctionAst<'src>,
    pub(in crate::compiler::codegen) digest_helpers: BTreeSet<SourceStateId>,
}

impl<'src> LoweredEntryBody<'src> {
    /// Join generated entry checks with the authored body in one entrypoint AST.
    pub(in crate::compiler::codegen) fn take_entrypoint(
        &mut self,
        name: String,
        params: Vec<sil::ParamAst<'static>>,
        prefix: Vec<sil::Statement<'static>>,
    ) -> sil::FunctionAst<'src> {
        let mut statements: Vec<sil::Statement<'src>> = prefix;
        statements.extend(std::mem::take(&mut self.authored_statements));
        sil::entrypoint_fn(name, params, statements)
    }
}

impl<'m, 'src> ContractLowerer<'m, 'src> {
    /// Join planned entry authentication, authored operations, and output checks.
    pub(in crate::compiler::codegen) fn lower_entry(&self, entry_id: EntryId, entry: &'m EntryDecl) -> Result<LoweredEntry<'m>> {
        let input_references = plan_entry_input_references(entry_id, self.actor, entry, self.model, &self.state_values)?;
        let mut lowered_body = lower_entry_body(entry_id, self.actor, entry, self.model, &input_references, &self.state_values)?;
        let witnesses = self.model.witness_plan_by_id(entry_id)?;
        let params = self.entry_params(entry_id, entry, witnesses)?;
        let imported = ImportedTemplateSpec::from_witness_plan(witnesses, self.model)?;
        let mut prefix = super::dispatch::bus_prelude(self.model, entry_id);
        prefix.extend(self.entry_template_prelude(witnesses, &imported));
        let uses = self.model.entry_template_uses(entry_id)?;
        // Sil inlines constants at every use, including every unrolled loop iteration.
        for target in uses.fixed_scripts() {
            let actor = self.model.static_actor_reference(target)?;
            prefix.push(sil::let_var(
                sil::ty_fixed_bytes(SPK_VERSION_LEN + P2SH_SCRIPT_LEN),
                fixed_actor_spk_name(&actor),
                sil::ident(fixed_actor_spk_const_name(&actor)),
            ));
        }
        if uses.reads().contains(&StaticActorId::InApp(self.actor_id)) {
            for (part, name) in [
                ("prefix", hidden_witness_prefix_len_name(&self.actor.name)),
                ("suffix", hidden_witness_suffix_len_name(&self.actor.name)),
            ] {
                prefix.push(sil::let_var(
                    sil::ty_int(),
                    name,
                    sil::call("int", [sil::ident(current_template_length_const_name(&self.actor.name, part))]),
                ));
            }
        }
        prefix.extend(self.current_input_prelude(entry_id, &input_references)?);
        if !entry.observes.is_empty() {
            prefix.extend(self.observed_input_prelude(entry_id, entry, &input_references)?);
        }
        prefix.extend(self.authenticated_expansion_prelude()?);
        prefix.extend(self.current_output_prelude(entry_id)?);
        prefix.extend(self.spawn_prelude(entry_id)?);
        let function = lowered_body.take_entrypoint(entry.name.clone(), params, prefix);
        Ok(LoweredEntry { function, digest_helpers: lowered_body.digest_helpers })
    }

    /// Project ordered authored and hidden ABI roles into one entry signature.
    pub(in crate::compiler::codegen) fn entry_params(
        &self,
        entry_id: EntryId,
        entry: &EntryDecl,
        witness_specs: &WitnessPlan,
    ) -> Result<Vec<sil::ParamAst<'static>>> {
        let mut params = Vec::new();
        if let Some(parameter) = super::dispatch::bus_parameter(self.model, entry_id) {
            params.push(sil::param(sil::ty_bytes(), parameter));
        }
        for (index, param) in entry.params.iter().enumerate() {
            let resolved = self.model.types.entry_params.get(&(entry_id.actor, entry_id.index, index)).ok_or_else(|| {
                ArgentError::new(format!(
                    "entry `{}::{}` has no resolved type for parameter `{}`",
                    self.actor.name, entry.name, param.name
                ))
            })?;
            let mut type_ref = lower_bound_type(&param.ty, resolved);
            if let Some(value) = self.state_values.entry_param(entry_id, index) {
                type_ref = self.state_values.sil_type_ref(value);
            }
            params.push(sil::param(type_ref, &param.name));
        }
        for &role in &witness_specs.roles {
            let type_ref = match witness_specs.role_type(role) {
                WitnessAbiType::Bytes => sil::ty_bytes(),
                WitnessAbiType::Int => sil::ty_int(),
                WitnessAbiType::IntArray => sil::ty_int_array(),
                WitnessAbiType::FixedBytes(len) => sil::ty_fixed_bytes(len),
            };
            let name = witness_role_name(witness_specs, role);
            params.push(sil::param(type_ref, name));
        }
        Ok(params)
    }

    /// Materialize the completed witness plan's route tables and linked templates.
    pub(in crate::compiler::codegen) fn entry_template_prelude(
        &self,
        witnesses: &WitnessPlan,
        imported: &[ImportedTemplateSpec],
    ) -> Vec<sil::Statement<'static>> {
        let mut statements = Vec::new();
        for spec in imported {
            statements.push(sil::let_var(
                sil::ty_bytes32(),
                hidden_imported_template_name(spec),
                sil::ident(hidden_imported_template_const_name(spec)),
            ));
        }
        for spec in &witnesses.families {
            let table = hidden_route_family_table_name_by_id(&spec.family_id);
            let commitment = hidden_route_family_commitment_name_by_id(&spec.family_id);
            statements
                .push(sil::require(sil::eq(sil::call("blake3", [sil::call("byte[]", [sil::ident(table)])]), sil::ident(commitment))));
        }
        for spec in &witnesses.templates {
            let TemplateWitnessSource::FamilyTable { family_id, offset } = &spec.source else {
                continue;
            };
            let start = *offset;
            let table = hidden_route_family_table_name_by_id(family_id);
            statements.push(sil::let_var(
                sil::ty_bytes32(),
                hidden_template_name(&spec.actor),
                sil::call("byte[32]", [sil::slice(sil::ident(table), sil::int(start as i64), sil::int((start + 32) as i64))]),
            ));
        }
        statements
    }
    /// Lower current-covenant output count, index and coordinated leader checks.
    pub(in crate::compiler::codegen) fn current_output_prelude(&self, entry_id: EntryId) -> Result<Vec<sil::Statement<'static>>> {
        let current = self.model.entry_model_by_id(entry_id)?.current();
        let outputs = self.model.entry_output_plan_by_id(entry_id)?;
        let mut statements = Vec::new();
        if let Some(count) = outputs.exact_current_output_count() {
            statements.push(sil::require(sil::eq(sil::op::auth_output_count(sil::active_input()), sil::int(count as i64))));
        }
        for interaction in current.outputs() {
            let handle = interaction.handle();
            if let Some(bounds) = outputs.current_output_range(interaction.id()) {
                statements.extend(Self::ranged_output_count(
                    hidden_output_count_name(handle),
                    sil::op::auth_output_count(sil::active_input()),
                    bounds,
                ));
                continue;
            }
            let index = match interaction.location() {
                InteractionLocation::FromStart(index) => sil::int(index as i64),
                InteractionLocation::FromEnd(distance) => {
                    sil::sub(sil::op::auth_output_count(sil::active_input()), sil::int(distance as i64))
                }
                InteractionLocation::Range { .. } => unreachable!("singleton output has no range location"),
            };
            statements.push(sil::let_var(
                sil::ty_int(),
                hidden_output_idx_name(handle),
                sil::op::auth_output_idx(sil::active_input(), index),
            ));
        }
        // The coordinated leader authorizes every current-covenant continuation.
        if outputs.coordinates_current_outputs() {
            statements.push(sil::require(sil::eq(
                sil::op::cov_output_count(sil::ident(hidden_cov_id_name())),
                sil::op::auth_output_count(sil::active_input()),
            )));
        }
        Ok(statements)
    }

    fn ranged_output_count(
        name: String,
        count: sil::Expr<'static>,
        (minimum, maximum, singleton_count): (i64, i64, usize),
    ) -> [sil::Statement<'static>; 3] {
        let value = if singleton_count == 0 { count } else { sil::sub(count, sil::int(singleton_count as i64)) };
        [
            sil::let_var(sil::ty_int(), &name, value),
            sil::require(sil::ge(sil::ident(&name), sil::int(minimum))),
            sil::require(sil::le(sil::ident(&name), sil::int(maximum))),
        ]
    }

    /// Authenticate the planned existing-covenant groups before authored statements.
    pub(in crate::compiler::codegen) fn observed_input_prelude(
        &self,
        entry_id: EntryId,
        entry: &EntryDecl,
        input_references: &EntryInputReferencePlan,
    ) -> Result<Vec<sil::Statement<'static>>> {
        let entry_model = self.model.entry_model_by_id(entry_id)?;
        let inputs = self.model.input_plan_by_id(entry_id)?;
        let outputs = self.model.entry_output_plan_by_id(entry_id)?;
        let mut statements = Vec::new();
        for group in entry_model.existing_groups() {
            let observe = group.observe().expect("existing covenant group retains its observe clause");
            let cov_id = hidden_observe_cov_id_name(&observe.name);
            let source = match inputs.observed_covenant_source(group.id())? {
                CovenantIdSource::StateField { field } => {
                    input_references.active().project_field_ast(field.field()).ok_or_else(|| {
                        ArgentError::new(format!(
                            "observed covenant `{}` has no authenticated active field `{}`",
                            observe.name,
                            field.field()
                        ))
                    })?
                }
                CovenantIdSource::EntryArgument { index } => {
                    let argument = entry.params.get(*index).ok_or_else(|| {
                        ArgentError::new(format!("observed covenant `{}` has no entry argument at index {index}", observe.name))
                    })?;
                    sil::ident(&argument.name)
                }
            };
            statements.push(sil::let_var(sil::ty_bytes32(), &cov_id, source));
            for (count_op, items) in
                [(sil::op::cov_input_count as fn(_) -> _, group.inputs()), (sil::op::cov_output_count, group.outputs())]
            {
                if items.iter().any(|item| item.location().is_range()) {
                    // The range bounds check covers the full side, including its singletons.
                    continue;
                }
                statements.push(sil::require(sil::eq(count_op(sil::ident(&cov_id)), sil::int(items.len() as i64))));
            }
            // Check the observed output count before computing any output indices.
            for output in group.outputs() {
                if let (InteractionLocation::Range { singleton_count, .. }, Some((minimum, maximum))) =
                    (output.location(), output.cardinality().range_bounds())
                {
                    let stem = range_output_stem(output.id(), output.handle());
                    statements.extend(Self::ranged_output_count(
                        hidden_output_count_name(&stem),
                        sil::op::cov_output_count(sil::ident(&cov_id)),
                        (minimum, maximum, singleton_count),
                    ));
                }
            }
            // Prove the ranged side's full cardinality before reading any member,
            // but emit the reads in declaration order.
            let mut range_read = None;
            for interaction in group.inputs() {
                if let Some(bounds) = interaction.cardinality().range_bounds() {
                    let reference = input_references.observed(interaction.id())?;
                    let (checks, read) = self.ranged_input(interaction, bounds, &cov_id, 0, reference)?;
                    statements.extend(checks);
                    range_read = Some(read);
                }
            }
            let mut materialized_open_bindings = BTreeSet::new();
            for interaction in group.outputs() {
                let InteractionSource::ObserveOutput(output) = interaction.source() else {
                    unreachable!("existing covenant outputs are observations")
                };
                if !observed_is_dynamic_binding(entry_id, observe, output, self.model)? {
                    continue;
                }
                let OutputProofRequirement::BoundObserved(id) = outputs.observed(interaction.id())? else { continue };
                if !materialized_open_bindings.insert(*id) {
                    continue;
                }
                let input = match inputs.reference(*id).map(|reference| &reference.origin) {
                    Some(InputReferenceOrigin::Observed(input)) => *input,
                    _ => return Err(ArgentError::new("dynamic observed output has no bound input")),
                };
                let witness = inputs
                    .observed(input)?
                    .observed_witness
                    .as_ref()
                    .ok_or_else(|| ArgentError::new("dynamic observed input has no planned witness descriptor"))?;
                statements.push(sil::let_var(
                    sil::ty_bytes32(),
                    &output.actor,
                    sil::ident(hidden_observed_actor_template_name(witness)),
                ));
            }
            for interaction in group.inputs() {
                let InteractionSource::ObserveInput(input) = interaction.source() else {
                    unreachable!("existing covenant inputs are observed inputs");
                };
                let reference = input_references.observed(interaction.id())?;
                if interaction.location().is_range() {
                    statements.push(range_read.take().expect("ranged input has one planned read"));
                    continue;
                }
                let index = match interaction.location() {
                    InteractionLocation::FromStart(index) => sil::int(index as i64),
                    InteractionLocation::FromEnd(distance) => {
                        sil::sub(sil::op::cov_input_count(sil::ident(&cov_id)), sil::int(distance as i64))
                    }
                    InteractionLocation::Range { .. } => unreachable!("observed input has no range location"),
                };
                statements.push(sil::let_var(
                    sil::ty_int(),
                    hidden_observed_input_idx_name(&observe.name, &input.name),
                    sil::op::cov_input_idx(sil::ident(&cov_id), index),
                ));
                statements.push(reference.authentication_statement());
            }
            for interaction in group.outputs() {
                let InteractionSource::ObserveOutput(output) = interaction.source() else {
                    unreachable!("existing covenant outputs are observed outputs");
                };
                let index = match interaction.location() {
                    InteractionLocation::FromStart(index) => sil::int(index as i64),
                    InteractionLocation::FromEnd(distance) => {
                        sil::sub(sil::op::cov_output_count(sil::ident(&cov_id)), sil::int(distance as i64))
                    }
                    InteractionLocation::Range { .. } => continue,
                };
                statements.push(sil::let_var(
                    sil::ty_int(),
                    hidden_observed_output_idx_name(&observe.name, &output.name),
                    sil::op::cov_output_idx(sil::ident(&cov_id), index),
                ));
            }
        }
        Ok(statements)
    }

    /// Lower current-covenant input authentication and group-position rules.
    pub(in crate::compiler::codegen) fn current_input_prelude(
        &self,
        entry_id: EntryId,
        input_references: &EntryInputReferencePlan,
    ) -> Result<Vec<sil::Statement<'static>>> {
        let entry_model = self.model.entry_model_by_id(entry_id)?;
        let input_plan = self.model.input_plan_by_id(entry_id)?;
        let mut statements = Vec::new();
        if input_plan.current_group_policy() != CurrentInputGroupPolicy::Batchable {
            let cov_id = hidden_cov_id_name();
            statements.push(sil::let_var(sil::ty_bytes32(), &cov_id, sil::op::input_covenant_id(sil::active_input())));
            match input_plan.current_group_policy() {
                CurrentInputGroupPolicy::LeaderRanged => statements
                    .push(sil::require(sil::eq(sil::op::cov_input_idx(sil::ident(&cov_id), sil::int(0)), sil::active_input()))),
                CurrentInputGroupPolicy::LeaderFixed { count } => {
                    statements.push(sil::require(sil::eq(sil::op::cov_input_count(sil::ident(&cov_id)), sil::int(count as i64))));
                    if count > 1 {
                        statements.push(sil::require(sil::eq(
                            sil::op::cov_input_idx(sil::ident(&cov_id), sil::int(0)),
                            sil::active_input(),
                        )));
                    }
                }
                CurrentInputGroupPolicy::Delegate => {
                    let [leader] = entry_model.current().inputs() else {
                        let actor = self.model.actor_by_decl(entry_id.actor)?;
                        return Err(ArgentError::new(format!(
                            "delegate `{}::{}` codegen only supports a single leader consume at `cov[0]`; slots `>= 1` contain `self` at an unknown covenant index",
                            actor.name,
                            entry_model.source().name
                        )));
                    };
                    // Leader at `cov[0]` plus at least this delegate (`self`) at some slot `>= 1`.
                    statements.push(sil::require(sil::ge(sil::op::cov_input_count(sil::ident(&cov_id)), sil::int(2))));
                    statements
                        .push(sil::require(sil::ne(sil::op::cov_input_idx(sil::ident(&cov_id), sil::int(0)), sil::active_input())));
                    statements.push(sil::let_var(
                        sil::ty_int(),
                        hidden_input_idx_name(leader.handle()),
                        sil::op::cov_input_idx(sil::ident(&cov_id), sil::int(0)),
                    ));
                    statements.push(input_references.consumed(leader.id())?.authentication_statement());
                    debug_assert!(
                        !input_plan.requires_optional_delegate_guard(),
                        "optional delegate guard only applies to batchable leader entries"
                    );
                    return Ok(statements);
                }
                CurrentInputGroupPolicy::Batchable => unreachable!("batchable current input has no group check"),
            }
            // Leader `self` occupies `cov[0]`, so consumed inputs start at `cov[1]`.
            let slot_offset = 1;
            for interaction in entry_model.current().inputs() {
                if let Some(bounds) = input_plan.consumed_range(interaction.id()) {
                    let (checks, read) =
                        self.ranged_input(interaction, bounds, &cov_id, slot_offset, input_references.consumed(interaction.id())?)?;
                    statements.extend(checks);
                    statements.push(read);
                    continue;
                }
                let name = hidden_input_idx_name(interaction.handle());
                let index = match interaction.location() {
                    InteractionLocation::FromStart(index) => sil::int((slot_offset + index) as i64),
                    InteractionLocation::FromEnd(distance) => {
                        sil::sub(sil::op::cov_input_count(sil::ident(&cov_id)), sil::int(distance as i64))
                    }
                    InteractionLocation::Range { .. } => unreachable!("singleton input has no range location"),
                };
                statements.push(sil::let_var(sil::ty_int(), name, sil::op::cov_input_idx(sil::ident(&cov_id), index)));
                statements.push(input_references.consumed(interaction.id())?.authentication_statement());
            }
        }
        // A zero-minimum leader entry cannot replace a delegate at a consumed
        // group position, even when independent inputs may be batched.
        if input_plan.requires_optional_delegate_guard() {
            let cov_id = hidden_cov_id_name();
            statements.push(sil::let_var(sil::ty_bytes32(), &cov_id, sil::op::input_covenant_id(sil::active_input())));
            statements.push(sil::require(sil::eq(sil::op::cov_input_idx(sil::ident(cov_id), sil::int(0)), sil::active_input())));
        }
        Ok(statements)
    }

    /// Authenticate each member before appending its available authored fields to a private cache.
    fn ranged_input(
        &self,
        interaction: &crate::compiler::model::EntryInteraction<'_>,
        (minimum, maximum): (i64, i64),
        cov_id: &str,
        slot_offset: usize,
        input_reference: &PlannedEntryInputReference,
    ) -> Result<(Vec<sil::Statement<'static>>, sil::Statement<'static>)> {
        let InteractionLocation::Range { start, singleton_count } = interaction.location() else {
            unreachable!("ranged input has a ranged location");
        };
        let excluded = slot_offset + singleton_count;
        let stem = range_input_stem(interaction.id(), interaction.handle());
        let count = hidden_input_count_name(&stem);
        let group_count = sil::op::cov_input_count(sil::ident(cov_id));
        let count_value = if excluded == 0 { group_count } else { sil::sub(group_count, sil::int(excluded as i64)) };
        let mut checks = vec![
            sil::let_var(sil::ty_int(), &count, count_value),
            sil::require(sil::ge(sil::ident(&count), sil::int(minimum))),
            sil::require(sil::le(sil::ident(&count), sil::int(maximum))),
        ];
        checks.extend(input_reference.range_cache_declarations(&stem));
        let position = hidden_input_position_name(&stem);
        let first_cov_index = slot_offset + start;
        let cov_index = if first_cov_index == 0 {
            sil::ident(&position)
        } else {
            sil::add(sil::int(first_cov_index as i64), sil::ident(&position))
        };
        let mut body =
            vec![sil::let_var(sil::ty_int(), hidden_input_idx_name(&stem), sil::op::cov_input_idx(sil::ident(cov_id), cov_index))];
        body.push(input_reference.authentication_statement());
        body.extend(input_reference.range_cache_append(&stem)?);
        let read = sil::for_stmt(position, sil::int(0), sil::ident(count), sil::int(maximum), body);
        Ok((checks, read))
    }

    /// Authenticate each declared genesis group from transaction-derived output data.
    ///
    /// Scripts cannot enumerate genesis outputs authorized by an input. The
    /// witnessed global output indices select candidates, while the active
    /// outpoint and each candidate's value and script bytes come from the
    /// transaction. The preimage commits to the declared count and indices in
    /// source order, using the version-0 P2SH script shape checked elsewhere.
    /// Consensus derives a genesis covenant ID from the complete output group
    /// ordered by global index. Matching the reconstructed ID against one
    /// selected member proves the witnessed sequence is that complete group
    /// under hash collision resistance. Strictly increasing first indices
    /// keep separate spawn clauses on distinct groups in declaration order.
    pub(in crate::compiler::codegen) fn spawn_prelude(&self, entry_id: EntryId) -> Result<Vec<sil::Statement<'static>>> {
        let mut statements = Vec::new();
        let mut previous_first_output_idx = None;
        for group in self.model.entry_model_by_id(entry_id)?.genesis_groups() {
            let spawn = group.spawn().expect("genesis group has a spawn declaration");
            let outputs = group.outputs();
            let preimage = hidden_spawn_preimage_name(&spawn.name);
            let ranged = outputs.iter().find_map(|output| {
                let (minimum, maximum) = output.cardinality().range_bounds()?;
                Some((output, SpawnedOutputRange::new(output, minimum), maximum))
            });
            let count = if let Some((_, range, maximum)) = &ranged {
                statements.extend(Self::ranged_output_count(
                    range.location.count.clone(),
                    sil::len(sil::ident(&range.indices)),
                    (range.location.minimum, *maximum, 0),
                ));
                let range_count = sil::ident(&range.location.count);
                if outputs.len() == 1 { range_count } else { sil::add(sil::int((outputs.len() - 1) as i64), range_count) }
            } else {
                sil::int(outputs.len() as i64)
            };
            let mut parts = vec![
                sil::op::outpoint_tx_id(sil::active_input()),
                spawn_index_bytes(sil::op::outpoint_index(sil::active_input())),
                spawn_int_bytes(count),
            ];
            if ranged.is_none() {
                for output in outputs {
                    let output_idx = hidden_spawn_output_idx_name(&spawn.name, output.handle());
                    parts.extend(spawn_preimage_output(&output_idx));
                }
            }
            statements.push(sil::let_var(sil::ty_bytes(), &preimage, sil::concat_bytes(parts)));
            let first_output = outputs.first().expect("spawn outputs checked during model validation");
            let first_output_idx = if let Some((output, range, maximum)) = ranged {
                statements.extend(Self::ranged_spawn_records(&spawn.name, &preimage, outputs, output, &range, maximum));
                let name = hidden_spawn_first_index_name(&spawn.name);
                let value = if output.id() != first_output.id() {
                    sil::ident(hidden_spawn_output_idx_name(&spawn.name, first_output.handle()))
                } else if range.location.minimum > 0 {
                    range.index(sil::int(0))
                } else {
                    let fallback = outputs.get(1).expect("spawn with optional leading range has a singleton");
                    // The empty array branch must not evaluate the ranged element access.
                    sil::ternary(
                        sil::gt(sil::ident(&range.location.count), sil::int(0)),
                        range.index(sil::int(0)),
                        sil::ident(hidden_spawn_output_idx_name(&spawn.name, fallback.handle())),
                    )
                };
                statements.push(sil::let_var(sil::ty_int(), &name, value));
                name
            } else {
                hidden_spawn_output_idx_name(&spawn.name, first_output.handle())
            };
            statements.push(sil::let_var(
                sil::ty_bytes32(),
                &spawn.covenant,
                sil::call("blake2bWithKey", [sil::ident(preimage), sil::call("byte[]", [sil::string("CovenantID")])]),
            ));
            if let Some(previous_first_output_idx) = &previous_first_output_idx {
                statements.push(sil::require(sil::lt(sil::ident(previous_first_output_idx), sil::ident(&first_output_idx))));
            }
            // Consensus commits to the complete group. Matching its first member proves
            // the witnessed sequence covers the group under hash collision resistance.
            statements
                .push(sil::require(sil::eq(sil::op::output_covenant_id(sil::ident(&first_output_idx)), sil::ident(&spawn.covenant))));
            previous_first_output_idx = Some(first_output_idx);
        }
        Ok(statements)
    }

    fn ranged_spawn_records(
        spawn: &str,
        preimage: &str,
        outputs: &[EntryInteraction<'_>],
        ranged: &EntryInteraction<'_>,
        range: &SpawnedOutputRange,
        maximum: i64,
    ) -> Vec<sil::Statement<'static>> {
        let previous = hidden_spawn_previous_index_name(spawn);
        // Carry the previous global index across both singleton records and range iterations.
        // `sil::int(-1)` compiles to Op1Negate, but Sil parses `-1` as unary negation,
        // which compiles to Op1 followed by OpNegate. Use that AST shape so the emitted
        // Sil recompiles to the same bytes as the artifact.
        let mut statements = vec![sil::let_var(sil::ty_int(), &previous, sil::neg(sil::int(1)))];
        let append_record = |output_index: &str| {
            let mut parts = vec![sil::ident(preimage)];
            parts.extend(spawn_preimage_output(output_index));
            [
                sil::require(sil::lt(sil::ident(&previous), sil::ident(output_index))),
                sil::assign(preimage, sil::concat_bytes(parts)),
                sil::assign(&previous, sil::ident(output_index)),
            ]
        };
        for output in outputs {
            if output.id() != ranged.id() {
                statements.extend(append_record(&hidden_spawn_output_idx_name(spawn, output.handle())));
                continue;
            }
            let stem = range_output_stem(output.id(), output.handle());
            let position = hidden_output_position_name(&stem);
            let index = hidden_output_idx_name(&stem);
            let mut body = vec![sil::let_var(sil::ty_int(), &index, range.index(sil::ident(&position)))];
            body.extend(append_record(&index));
            statements.push(sil::for_stmt(position, sil::int(0), sil::ident(&range.location.count), sil::int(maximum), body));
        }
        statements
    }

    /// Generate the checked range index function when an entry needs it.
    pub(in crate::compiler::codegen) fn checked_range_index_helper(&self) -> Result<Option<sil::FunctionAst<'static>>> {
        let mut uses_ranges = false;
        for (index, _) in self.actor.entries.iter().enumerate() {
            let id = EntryId { actor: self.actor_id, index };
            let entry_model = self.model.entry_model_by_id(id)?;
            uses_ranges = self.model.input_plan_by_id(id)?.requires_checked_range_index()
                || entry_model
                    .existing_groups()
                    .chain(entry_model.genesis_groups())
                    .flat_map(CovenantGroup::outputs)
                    .any(|output| output.location().is_range());
            if uses_ranges {
                break;
            }
        }
        if !uses_ranges {
            return Ok(None);
        }

        let index = hidden_range_index_arg_name();
        let count = hidden_range_count_arg_name();
        Ok(Some(sil::helper_fn(
            hidden_checked_range_index_name(),
            vec![sil::param(sil::ty_int(), &index), sil::param(sil::ty_int(), &count)],
            vec![sil::ty_int()],
            vec![
                sil::require(sil::ge(sil::ident(&index), sil::int(0))),
                sil::require(sil::lt(sil::ident(&index), sil::ident(&count))),
                sil::ret([sil::ident(index)]),
            ],
        )))
    }
}

fn spawn_int_bytes(value: sil::Expr<'static>) -> sil::Expr<'static> {
    sil::call("__as_cast_byte[8]", [value])
}

fn spawn_index_bytes(value: sil::Expr<'static>) -> sil::Expr<'static> {
    sil::slice(spawn_int_bytes(value), sil::int(0), sil::int(4))
}

/// One canonical KIP-20 genesis output record. Successor validation checks the version-0 P2SH.
fn spawn_preimage_output(index: &str) -> [sil::Expr<'static>; 5] {
    [
        spawn_index_bytes(sil::ident(index)),
        spawn_int_bytes(sil::output_value(sil::ident(index))),
        sil::bytes(P2SH_SPK_VERSION),
        spawn_int_bytes(sil::int(P2SH_SCRIPT_LEN as i64)),
        sil::op::tx_output_spk_substr(
            sil::ident(index),
            sil::int(SPK_VERSION_LEN as i64),
            sil::int((SPK_VERSION_LEN + P2SH_SCRIPT_LEN) as i64),
        ),
    ]
}

pub(in crate::compiler::codegen) fn lower_entry_body<'src>(
    entry_id: EntryId,
    actor: &'src ActorDecl,
    entry: &'src EntryDecl,
    model: &AppCompilationContext<'src>,
    input_references: &EntryInputReferencePlan,
    state_values: &StateValueTypes,
) -> Result<LoweredEntryBody<'src>> {
    BodyLowerer::new(entry_id, actor, entry, model, input_references, state_values)?.lower()
}

/// Source details needed while lowering one non-current covenant output.
#[derive(Clone, Copy)]
enum CovenantOutputContext<'a> {
    Existing { observe: &'a ObserveDecl, output: &'a ObservedActorDecl },
    Genesis { spawn: &'a SpawnDecl, output: &'a SpawnOutputDecl },
}

impl<'a> CovenantOutputContext<'a> {
    fn group_name(self) -> &'a str {
        match self {
            Self::Existing { observe, .. } => &observe.name,
            Self::Genesis { spawn, .. } => &spawn.name,
        }
    }

    fn output_name(self) -> &'a str {
        match self {
            Self::Existing { output, .. } => &output.name,
            Self::Genesis { output, .. } => &output.name,
        }
    }
}

struct BodyLowerer<'a, 'm, 'p> {
    entry_id: EntryId,
    actor: &'a ActorDecl,
    entry: &'a EntryDecl,
    model: &'m AppCompilationContext<'a>,
    input_references: &'p EntryInputReferencePlan,
    active_reference: PlannedEntryInputReference,
    state_values: &'p StateValueTypes<'m>,
    bindings: BodyBindings,
    output_plan: &'m EntryOutputPlan,
    output_values: BTreeMap<InteractionId, String>,
    observed_output_fields: Vec<ObservedOutputFieldWitnessSpec>,
    // Expression lowering records contract-level helpers without making the
    // otherwise read-only lowering API mutable.
    digest_helpers: RefCell<BTreeSet<SourceStateId>>,
}

struct EntryInputStateAstLowerer<'n, 'm, 'p, 'src> {
    actor: &'src ActorDecl,
    entry_id: EntryId,
    names: &'n SilNames<'m, 'src>,
    references: &'p EntryInputReferencePlan,
    model: &'m AppCompilationContext<'src>,
    state_values: &'p StateValueTypes<'m>,
    output_plan: &'m EntryOutputPlan,
    output_values: &'m BTreeMap<InteractionId, String>,
    bindings: &'m BodyBindings,
    active_reference: &'m PlannedEntryInputReference,
    digest_helpers: &'m RefCell<BTreeSet<SourceStateId>>,
    error: Option<ArgentError>,
}

impl EntryInputStateAstLowerer<'_, '_, '_, '_> {
    fn input_range(&self, expr: &sil::Expr<'_>) -> Option<(&PlannedEntryInputReference, &InputRangeLocation)> {
        let reference = self.references.reference_ast(expr)?;
        Some((reference, self.bindings.input_ranges.get(&reference.id())?))
    }

    fn spawned_output_range(&self, expr: &sil::Expr<'_>) -> Option<&SpawnedOutputRange> {
        let sil::ExprKind::FieldAccess { source, field: handle, .. } = &expr.kind else { return None };
        let sil::ExprKind::FieldAccess { source: root, field, .. } = &source.kind else { return None };
        if field != word::OUTPUTS || !matches!(root.kind, sil::ExprKind::Identifier(_)) {
            return None;
        }
        let Some(Binding::Local(id)) = self.names.binding(root.span) else { return None };
        self.bindings.spawned_output_ranges.get(id)?.get(handle)
    }

    fn observed_output_range(&self, expr: &sil::Expr<'_>) -> Option<&ObservedOutputRange> {
        let sil::ExprKind::FieldAccess { source, field: handle, .. } = &expr.kind else { return None };
        let sil::ExprKind::FieldAccess { source: root, field, .. } = &source.kind else { return None };
        if field != word::OUTPUTS || !matches!(root.kind, sil::ExprKind::Identifier(_)) {
            return None;
        }
        let Some(Binding::Local(id)) = self.names.binding(root.span) else { return None };
        self.bindings.observed_output_ranges.get(id)?.get(handle)
    }

    fn observed_singleton_output(&self, expr: &sil::Expr<'_>) -> Option<&String> {
        let sil::ExprKind::FieldAccess { source, field: handle, .. } = &expr.kind else { return None };
        let sil::ExprKind::FieldAccess { source: root, field, .. } = &source.kind else { return None };
        if field != word::OUTPUTS || !matches!(root.kind, sil::ExprKind::Identifier(_)) {
            return None;
        }
        let Some(Binding::Local(id)) = self.names.binding(root.span) else { return None };
        self.bindings.observed_singleton_outputs.get(id)?.get(handle)
    }

    fn input_range_requires_index(reference: &PlannedEntryInputReference) -> ArgentError {
        ArgentError::new(format!("input range `{}` requires an index to select an input reference", reference.reference()))
    }

    fn lower_state_name(&mut self, name: &mut String, span: sil::Span<'_>) {
        match self.names.state_type_source(span) {
            Ok(Some(source)) => {
                if let Some(authored) = self.state_values.authored_sil_type(&source) {
                    *name = authored.to_string();
                } else {
                    self.error.get_or_insert_with(|| {
                        ArgentError::new(format!("bound state `{}` has no authored Sil representation", source.as_str()))
                    });
                }
            }
            Ok(None) => {
                let bound = self.names.type_name(name, span);
                if span.as_str().is_empty() || self.names.is_builtin(span) {
                    *name = bound;
                    return;
                }
                self.error.get_or_insert_with(|| ArgentError::new(format!("state type `{bound}` has no bound source identity")));
            }
            Err(err) => {
                self.error.get_or_insert(err);
            }
        }
    }

    fn lower_type(&mut self, type_ref: &mut sil::TypeRef, span: sil::Span<'_>) {
        self.names.lower_type_dimensions(type_ref, span);
        if self.names.is_actor_handle_type(span) {
            type_ref.base = sil::TypeBase::Byte;
            type_ref.array_dims.insert(0, sil::ArrayDim::Fixed(32));
            return;
        }
        if let sil::TypeBase::Custom(name) = &mut type_ref.base {
            let bound = self.names.type_name(name, span);
            if matches!(bound.as_str(), word::COVENANT_ID | word::P2SH) {
                type_ref.base = sil::TypeBase::Byte;
                type_ref.array_dims.insert(0, sil::ArrayDim::Fixed(32));
                return;
            }
            if matches!(self.names.type_target(span), Some(id) if id.kind() == SymbolKind::ActorEnum) {
                type_ref.base = sil::TypeBase::Int;
                return;
            }
            self.lower_state_name(name, span);
        }
    }

    fn checked_range_index<'a>(index: sil::Expr<'a>, range: &RangeValueLocation) -> sil::Expr<'a> {
        let literal = match &index.kind {
            sil::ExprKind::Int(value) => Some(*value),
            _ => None,
        };
        if literal.is_some_and(|value| value >= 0 && value < range.minimum) {
            index
        } else {
            sil::call(hidden_checked_range_index_name(), [index, sil::ident(&range.count)])
        }
    }
}

impl<'ast> AstVisitorMut<'ast> for EntryInputStateAstLowerer<'_, '_, '_, '_> {
    fn visit_statement(&mut self, statement: &mut sil::Statement<'ast>) {
        match statement {
            sil::Statement::VariableDefinition { type_ref, type_span, .. } => self.lower_type(type_ref, *type_span),
            sil::Statement::TupleAssignment { left_type_ref, left_type_span, right_type_ref, right_type_span, .. } => {
                self.lower_type(left_type_ref, *left_type_span);
                self.lower_type(right_type_ref, *right_type_span);
            }
            sil::Statement::FunctionCallAssign { bindings, .. } => {
                for binding in bindings {
                    self.lower_type(&mut binding.type_ref, binding.type_span);
                }
            }
            sil::Statement::StateFunctionCallAssign { target_struct, target_struct_span, bindings, .. } => {
                self.lower_state_name(target_struct, *target_struct_span);
                for binding in bindings {
                    self.lower_type(&mut binding.type_ref, binding.type_span);
                }
            }
            sil::Statement::StructDestructure { struct_name, struct_name_span, bindings, expr, .. } => {
                if let sil::ExprKind::Identifier(field_name) = &expr.kind
                    && matches!(self.names.binding(expr.span), Some(Binding::ActorField))
                    && let Ok(state) = self.model.state(&self.actor.state)
                    && let Some(expansion) = &state.expansion
                    && let Some(digest) = expansion.digests.iter().find(|digest| digest.field == *field_name)
                {
                    let example = self.model.state(&digest.state).ok().and_then(|state| state.fields.first()).map_or_else(
                        || "; project its fields directly".to_string(),
                        |field| {
                            format!(
                                "; project its fields directly, for example `{} opened_{} = {field_name}.{};`",
                                source_type_ref(&field.ty),
                                field.name,
                                field.name
                            )
                        },
                    );
                    self.error = Some(ArgentError::new(format!(
                        "active expanded state field `{field_name}` cannot be destructured as a whole value{example}"
                    )));
                    return;
                }
                self.lower_state_name(struct_name, *struct_name_span);
                for binding in bindings {
                    self.lower_type(&mut binding.type_ref, binding.type_span);
                }
            }
            _ => {}
        }
        walk_statement_mut(self, statement);
    }

    fn visit_expr(&mut self, expr: &mut sil::Expr<'ast>) {
        if let sil::ExprKind::Call { name_span, args, .. } = &mut expr.kind
            && matches!(
                self.model.dispatch.call(self.entry_id.actor, *name_span),
                Some((_, crate::compiler::model::dispatch::DispatchTarget::P2shInput))
            )
            && let Some(target) = args.first_mut()
        {
            if let sil::ExprKind::ArrayIndex { source, index } = &mut target.kind
                && self.input_range(source).is_some()
            {
                self.visit_expr(index);
                let (_, location) = self.input_range(source).expect("planned consumed input range");
                *target = location.input_index(Self::checked_range_index((**index).clone(), &location.range));
            } else if let Some(reference) = self.references.reference_ast(target) {
                *target = reference.input_index_ast();
            }
        }
        if let sil::ExprKind::Call { name_span, args, .. } = &expr.kind {
            let callable = match self.names.binding(*name_span) {
                Some(Binding::Source(ResolvedName::Declaration(id))) if id.kind() == SymbolKind::Function => {
                    Some(CallableId { owner: *id, member: None })
                }
                Some(Binding::ActorHelper(member)) => Some(CallableId { owner: self.entry_id.actor, member: Some(*member) }),
                _ => None,
            };
            if let Some(signature) = callable.and_then(|id| self.state_values.signature_id(id)) {
                for (index, arg) in args.iter().enumerate() {
                    if signature.param(index).is_some()
                        && let sil::ExprKind::Identifier(handle) = &arg.kind
                        && self.references.reference_ast(arg).is_some()
                    {
                        self.error = Some(ArgentError::new(format!(
                            "input reference `{handle}` is not an authored state value; use `state({handle})`"
                        )));
                        return;
                    }
                }
            }
        }
        if let sil::ExprKind::Call { name, args, .. } = &expr.kind
            && name == word::DIGEST
            && args.len() != 1
        {
            self.error = Some(ArgentError::new("`digest(...)` requires exactly one authored state value"));
            return;
        }
        if let sil::ExprKind::Call { name, args, .. } = &expr.kind
            && name == word::STATE
            && args.len() != 1
        {
            self.error = Some(ArgentError::new("`state(...)` requires exactly one input reference"));
            return;
        }
        match &mut expr.kind {
            sil::ExprKind::Array { type_ref, type_span, .. } => self.lower_type(type_ref, *type_span),
            sil::ExprKind::StructLiteral { name, name_span, fields } => {
                if fields.iter().any(|field| field.name.is_empty()) {
                    self.error = Some(ArgentError::new("state constructor component requires a named field"));
                    return;
                }
                let source = match self.names.state_type_source(*name_span) {
                    Ok(source) => source,
                    Err(err) => {
                        self.error.get_or_insert(err);
                        return;
                    }
                };
                let bound = self.names.type_name(name, *name_span);
                let storage = match source.as_ref().map(|source| self.model.storage_state_by_source(source)).transpose() {
                    Ok(storage) => storage,
                    Err(err) => {
                        self.error.get_or_insert(err);
                        return;
                    }
                };
                if let Some(storage) = storage {
                    let expansion = source
                        .as_ref()
                        .and_then(|source| self.model.state_by_source(source).ok())
                        .and_then(|state| state.expansion.as_ref());
                    if let Some(expansion) = expansion {
                        for digest in &expansion.digests {
                            if fields.iter().any(|field| {
                                field.name == digest.field
                                    && matches!(&field.expr.kind, sil::ExprKind::StructLiteral { name, .. } if name.is_empty())
                            }) {
                                self.error = Some(ArgentError::new(format!(
                                    "state `{}` constructor slot `{}` must use `{} {{ ... }}`",
                                    bound, digest.field, digest.state
                                )));
                                return;
                            }
                        }
                    } else {
                        for provided in fields.iter() {
                            if storage.fields.iter().any(|candidate| candidate.name == provided.name && candidate.virtual_slot) {
                                self.error = Some(ArgentError::new(format!(
                                    "state `{bound}` field `{}` is virtual and cannot be constructed on an abstract state",
                                    provided.name
                                )));
                                return;
                            }
                        }
                    }
                    fields.sort_by_key(|field| storage.fields.iter().position(|candidate| candidate.name == field.name));
                }
                self.lower_state_name(name, *name_span);
            }
            sil::ExprKind::New { name, name_span, .. } => {
                self.lower_state_name(name, *name_span);
            }
            _ => {}
        }
        if let sil::ExprKind::FieldAccess { source, .. } = &mut expr.kind
            && let sil::ExprKind::ArrayIndex { source: array, index } = &mut source.kind
            && (self.input_range(array).is_some()
                || self.spawned_output_range(array).is_some()
                || self.observed_output_range(array).is_some()
                || (matches!(array.kind, sil::ExprKind::Identifier(_))
                    && self.bindings.output_range(self.names.binding(array.span)).is_some()))
        {
            self.visit_expr(index);
        }
        if let sil::ExprKind::Call { name, args, .. } = &mut expr.kind
            && name == word::STATE
            && let [reference] = args.as_mut_slice()
            && let sil::ExprKind::ArrayIndex { source, index } = &mut reference.kind
            && self.input_range(source).is_some()
        {
            self.visit_expr(index);
        }
        if let sil::ExprKind::Call { name, args, .. } = &expr.kind
            && name == word::DIGEST
            && let [state] = args.as_slice()
            && let sil::ExprKind::Call { name: state_name, args: state_args, .. } = &state.kind
            && state_name == word::STATE
            && let [reference] = state_args.as_slice()
            && let Some(planned) = self.references.reference_ast(reference)
            && self.input_range(reference).is_none()
        {
            if !planned.has_authored_state() {
                self.error = Some(planned.unavailable_authored_state());
                return;
            }
            if let Some(lowered) = planned.authored_payload_digest_ast(self.model) {
                *expr = lowered;
                return;
            }
        }
        if let sil::ExprKind::Call { name, args, .. } = &expr.kind
            && name == word::DIGEST
            && let [value] = args.as_slice()
        {
            if let sil::ExprKind::Call { name, args, .. } = &value.kind
                && name == word::STATE
                && let [reference] = args.as_slice()
            {
                if let Some((planned, _)) = self.input_range(reference) {
                    self.error = Some(Self::input_range_requires_index(planned));
                    return;
                }
                if let sil::ExprKind::ArrayIndex { source, .. } = &reference.kind
                    && let Some((planned, _)) = self.input_range(source)
                {
                    let source = planned.source_state().clone();
                    let mut authored = value.clone();
                    self.visit_expr(&mut authored);
                    if self.error.is_none() {
                        self.digest_helpers.borrow_mut().insert(source.clone());
                        *expr = sil::call(self.state_values.digest_helper_name(&source), [authored]);
                    }
                    return;
                }
            }
            if let sil::ExprKind::FieldAccess { source, field, .. } = &value.kind
                && field == word::STATE
                && let Some(reference) = self.references.reference_ast(source)
            {
                self.error = Some(if reference.has_authored_state() {
                    ArgentError::new(format!(
                        "input reference `{}` has no `.state` member; use `{}({})` for complete authored state or project a field directly",
                        reference.reference(),
                        word::STATE,
                        reference.reference()
                    ))
                } else {
                    reference.unavailable_authored_state()
                });
                return;
            }
            let Some(planned) = self.names.digest_operand(value.span).cloned() else {
                self.error = Some(ArgentError::new(format!(
                    "`{}(...)` requires a proven authored state value, but `{}` has no known source type",
                    word::DIGEST,
                    value.span.as_str().trim()
                )));
                return;
            };
            let mut value = value.clone();
            self.visit_expr(&mut value);
            if let Ok(lowering) = self.model.state_lowering_by_id(self.entry_id.actor)
                && lowering.source_representation(planned.source()).is_some_and(|repr| repr.source_to_storage().has_virtual_fields())
            {
                self.error = Some(ArgentError::new(format!(
                    "cannot compute `{}(...)` of abstract state `{}` with virtual fields",
                    word::DIGEST,
                    planned.source().as_str()
                )));
                return;
            }
            let inline = matches!(value.kind, sil::ExprKind::Identifier(_));
            let operand = if inline { value.clone() } else { sil::ident("gen__digest_value") };
            if let Ok(lowering) = self.model.state_lowering_by_id(self.entry_id.actor)
                && let Some(lowered) = authored_state_payload_digest_ast(planned.source(), operand, lowering, self.model)
            {
                if inline {
                    *expr = lowered;
                } else {
                    self.digest_helpers.borrow_mut().insert(planned.source().clone());
                    *expr = sil::call(self.state_values.digest_helper_name(planned.source()), [value]);
                }
                return;
            }
            self.error = Some(ArgentError::new(format!("cannot lower authored state digest for `{}`", planned.source().as_str())));
            return;
        }
        if let sil::ExprKind::Call { name, args, .. } = &expr.kind
            && name == word::STATE
            && let [reference] = args.as_slice()
            && let sil::ExprKind::ArrayIndex { source, index } = &reference.kind
            && let Some((planned, location)) = self.input_range(source)
        {
            let checked = Self::checked_range_index((**index).clone(), &location.range);
            if let Some(lowered) = planned.complete_range_item_ast(&location.stem, checked) {
                *expr = lowered;
            } else {
                self.error = Some(planned.unavailable_authored_state());
            }
            return;
        }
        if let sil::ExprKind::Call { name, args, .. } = &expr.kind
            && name == word::STATE
            && let [reference] = args.as_slice()
            && let Some((planned, _)) = self.input_range(reference)
        {
            self.error = Some(Self::input_range_requires_index(planned));
            return;
        }
        if let sil::ExprKind::Call { name, args, .. } = &expr.kind
            && name == word::STATE
            && let [reference] = args.as_slice()
            && let Some(planned) = self.references.reference_ast(reference)
            && let Some(lowered) = planned.complete_authored_ast()
        {
            *expr = lowered;
            return;
        }
        if let sil::ExprKind::FieldAccess { source, .. } = &expr.kind
            && let Some((planned, _)) = self.input_range(source)
        {
            self.error = Some(Self::input_range_requires_index(planned));
            return;
        }
        if let sil::ExprKind::Call { name, args, .. } = &expr.kind
            && name == word::STATE
            && let [reference] = args.as_slice()
            && let Some(planned) = self.references.reference_ast(reference)
        {
            self.error = Some(planned.unavailable_authored_state());
            return;
        }
        if let sil::ExprKind::Call { name, args, .. } = &expr.kind
            && name == word::STATE
            && let [reference] = args.as_slice()
        {
            self.error = Some(ArgentError::new(format!(
                "`state(...)` requires one visible entry input reference, but `{}` is not one",
                reference.span.as_str().trim()
            )));
            return;
        }
        if let sil::ExprKind::FieldAccess { source, field, .. } = &expr.kind
            && field == word::STATE
            && let Some(reference) = self.references.reference_ast(source)
        {
            self.error = Some(if reference.has_authored_state() {
                ArgentError::new(format!(
                    "input reference `{}` has no `.state` member; use `state({})` for complete authored state",
                    reference.reference(),
                    reference.reference()
                ))
            } else {
                reference.unavailable_authored_state()
            });
            return;
        }
        if let sil::ExprKind::FieldAccess { source, field, .. } = &expr.kind {
            let active_field = self.names.actor_field(source.span).map(crate::compiler::model::SourceFieldId::field);
            if let Some(lowered) = active_field.and_then(|name| self.active_reference.expanded_field_ast(name, field)) {
                *expr = lowered;
                return;
            }
        }
        if let sil::ExprKind::FieldAccess { source, field, .. } = &expr.kind
            && matches!(&source.kind, sil::ExprKind::Identifier(name) if name == word::SELF)
        {
            if let Some(lowered) = self.active_reference.project_field_ast(field) {
                *expr = lowered;
                return;
            }
            if self.active_reference.is_virtual_field(field) {
                self.error = Some(self.active_reference.unavailable_field(field));
                return;
            }
        }
        if let sil::ExprKind::Identifier(_) = &expr.kind
            && let Some(field) = self.names.actor_field(expr.span)
        {
            if let Some(lowered) = self.active_reference.project_field_ast(field.field()) {
                *expr = lowered;
                return;
            }
            if self.active_reference.is_virtual_field(field.field()) {
                self.error = Some(self.active_reference.unavailable_field(field.field()));
                return;
            }
        }
        if let sil::ExprKind::UnarySuffix { source, kind: sil::UnarySuffixKind::Length, .. } = &expr.kind
            && let Some((_, location)) = self.input_range(source)
        {
            *expr = sil::ident(&location.range.count);
            return;
        }
        if let sil::ExprKind::UnarySuffix { source, kind: sil::UnarySuffixKind::Length, .. } = &expr.kind
            && let sil::ExprKind::Identifier(_) = &source.kind
            && let Some(range) = self.bindings.output_range(self.names.binding(source.span))
        {
            *expr = sil::ident(&range.count);
            return;
        }
        if let sil::ExprKind::UnarySuffix { source, kind: sil::UnarySuffixKind::Length, .. } = &expr.kind
            && let Some(range) = self.spawned_output_range(source)
        {
            *expr = sil::ident(&range.location.count);
            return;
        }
        if let sil::ExprKind::UnarySuffix { source, kind: sil::UnarySuffixKind::Length, .. } = &expr.kind
            && let Some(range) = self.observed_output_range(source)
        {
            *expr = sil::ident(&range.location.count);
            return;
        }
        if let sil::ExprKind::FieldAccess { source, field, .. } = &expr.kind
            && let sil::ExprKind::ArrayIndex { source: array, index } = &source.kind
            && let Some((reference, location)) = self.input_range(array)
        {
            let checked = Self::checked_range_index((**index).clone(), &location.range);
            let lowered = match field.as_str() {
                word::VALUE => sil::input_value(location.input_index(checked)),
                word::COVENANT_ID => sil::op::input_covenant_id(location.input_index(checked)),
                field => match reference.range_field_ast(&location.stem, checked, field) {
                    Some(value) => value,
                    None => {
                        self.error = Some(reference.unavailable_field(field));
                        return;
                    }
                },
            };
            *expr = lowered;
            return;
        }
        if let sil::ExprKind::FieldAccess { source, field, .. } = &expr.kind
            && field == word::VALUE
            && let sil::ExprKind::ArrayIndex { source: array, index } = &source.kind
            && matches!(&array.kind, sil::ExprKind::Identifier(_))
            && let Some(range) = self.bindings.output_range(self.names.binding(array.span))
        {
            let checked = Self::checked_range_index((**index).clone(), range);
            let offset = if range.first_index == 0 { checked } else { sil::add(sil::int(range.first_index as i64), checked) };
            let output_index = sil::op::auth_output_idx(sil::active_input(), offset);
            *expr = sil::output_value(output_index);
            return;
        }
        if let sil::ExprKind::FieldAccess { source, field, .. } = &expr.kind
            && field == word::VALUE
            && let sil::ExprKind::ArrayIndex { source: array, index } = &source.kind
            && let Some(range) = self.spawned_output_range(array)
        {
            let checked = Self::checked_range_index((**index).clone(), &range.location);
            *expr = sil::output_value(range.index(checked));
            return;
        }
        if let sil::ExprKind::FieldAccess { source, field, .. } = &expr.kind
            && field == word::VALUE
            && let sil::ExprKind::ArrayIndex { source: array, index } = &source.kind
            && let Some(range) = self.observed_output_range(array)
        {
            let checked = Self::checked_range_index((**index).clone(), &range.location);
            let offset =
                if range.location.first_index == 0 { checked } else { sil::add(sil::int(range.location.first_index as i64), checked) };
            let output_index = sil::op::cov_output_idx(sil::ident(&range.covenant_id), offset);
            *expr = sil::output_value(output_index);
            return;
        }
        if let sil::ExprKind::FieldAccess { source, field, .. } = &expr.kind
            && field == word::VALUE
            && let Some(output_index) = self.observed_singleton_output(source)
        {
            *expr = sil::output_value(sil::ident(output_index));
            return;
        }
        if let sil::ExprKind::FieldAccess { field, .. } = &expr.kind
            && let Some(interaction) = self.output_plan.output_read(expr.span)
            && let Some(output_index) = self.output_values.get(&interaction)
        {
            let index = sil::ident(output_index);
            *expr = if field == "scriptPubKey" { sil::output_spk(index) } else { sil::output_value(index) };
            return;
        }
        if let sil::ExprKind::FieldAccess { source, field, .. } = &expr.kind
            && field == word::VALUE
            && let Some(planned) = self.references.reference_ast(source)
        {
            *expr = planned.native_value_ast();
            return;
        }
        if let sil::ExprKind::FieldAccess { source, field, .. } = &expr.kind
            && field == word::COVENANT_ID
            && let Some(planned) = self.references.reference_ast(source)
        {
            *expr = planned.covenant_id_ast();
            return;
        }
        if let sil::ExprKind::FieldAccess { source, field, .. } = &expr.kind
            && let Some(planned) = self.references.reference_ast(source)
        {
            if let Some(lowered) = planned.project_field_ast(field) {
                *expr = lowered;
                return;
            }
            if !planned.has_authored_state() || planned.is_virtual_field(field) {
                self.error = Some(planned.unavailable_field(field));
                return;
            }
        }
        if let sil::ExprKind::ArrayIndex { source, .. } = &expr.kind
            && self.input_range(source).is_some()
        {
            self.error = Some(ArgentError::new(format!(
                "ranged input item `{}` is an input reference; use `state({})` for an authored state value",
                expr.span.as_str().trim(),
                expr.span.as_str().trim()
            )));
            return;
        }
        if let Some((reference, _)) = self.input_range(expr) {
            self.error = Some(ArgentError::new(format!(
                "input range `{}` is not a state value; index it or use its length",
                reference.reference()
            )));
            return;
        }
        walk_expr_mut(self, expr);
    }
}

/// Generated transaction positions and resolved bounds for one ranged handle.
#[derive(Clone, Debug)]
struct RangeValueLocation {
    first_index: usize,
    count: String,
    minimum: i64,
}

struct SpawnedOutputRange {
    location: RangeValueLocation,
    indices: String,
}

impl SpawnedOutputRange {
    fn new(output: &EntryInteraction<'_>, minimum: i64) -> Self {
        let stem = range_output_stem(output.id(), output.handle());
        Self {
            location: RangeValueLocation { first_index: 0, count: hidden_output_count_name(&stem), minimum },
            indices: hidden_spawn_output_indices_name(output.id(), output.handle()),
        }
    }

    fn index<'i>(&self, position: sil::Expr<'i>) -> sil::Expr<'i> {
        sil::index(sil::ident(&self.indices), position)
    }
}

#[derive(Clone, Debug)]
struct ObservedOutputRange {
    covenant_id: String,
    location: RangeValueLocation,
}

#[derive(Clone, Debug)]
struct InputRangeLocation {
    covenant_id: String,
    range: RangeValueLocation,
    stem: String,
}

impl InputRangeLocation {
    fn input_index<'ast>(&self, checked: sil::Expr<'ast>) -> sil::Expr<'ast> {
        let index = if self.range.first_index == 0 { checked } else { sil::add(sil::int(self.range.first_index as i64), checked) };
        sil::op::cov_input_idx(sil::ident(&self.covenant_id), index)
    }
}

/// Materialized transaction locations for one entry.
struct BodyBindings {
    input_ranges: BTreeMap<EntryInputReferenceId, InputRangeLocation>,
    output_ranges: BTreeMap<LocalId, RangeValueLocation>,
    spawned_output_ranges: BTreeMap<LocalId, BTreeMap<String, SpawnedOutputRange>>,
    observed_output_ranges: BTreeMap<LocalId, BTreeMap<String, ObservedOutputRange>>,
    observed_singleton_outputs: BTreeMap<LocalId, BTreeMap<String, String>>,
}

impl BodyBindings {
    fn new() -> Self {
        Self {
            input_ranges: BTreeMap::new(),
            output_ranges: BTreeMap::new(),
            spawned_output_ranges: BTreeMap::new(),
            observed_output_ranges: BTreeMap::new(),
            observed_singleton_outputs: BTreeMap::new(),
        }
    }

    fn output_range(&self, binding: Option<&Binding>) -> Option<&RangeValueLocation> {
        match binding {
            Some(Binding::Local(id)) => self.output_ranges.get(id),
            _ => None,
        }
    }

    fn attach_output_range(&mut self, id: LocalId, output_range: RangeValueLocation) {
        self.output_ranges.insert(id, output_range);
    }
}

impl<'a, 'm, 'p> BodyLowerer<'a, 'm, 'p> {
    fn new(
        entry_id: EntryId,
        actor: &'a ActorDecl,
        entry: &'a EntryDecl,
        model: &'m AppCompilationContext<'a>,
        input_references: &'p EntryInputReferencePlan,
        state_values: &'p StateValueTypes<'m>,
    ) -> Result<Self> {
        let entry_model = model.entry_model_by_id(entry_id)?;
        let input_plan = model.input_plan_by_id(entry_id)?;
        let output_plan = model.entry_output_plan_by_id(entry_id)?;
        let active_reference = input_references.active().clone();
        let mut bindings = BodyBindings::new();
        let declaration_bindings = model.resolution.bindings(entry_model.id.actor);

        for group in entry_model.groups() {
            for interaction in group.inputs() {
                let Some((minimum, _)) = interaction.cardinality().range_bounds() else { continue };
                let InteractionLocation::Range { start, .. } = interaction.location() else {
                    unreachable!("ranged interaction retains a ranged location");
                };
                let (reference, covenant_id, slot_offset) = if let Some(observe) = group.observe() {
                    (input_references.observed(interaction.id())?, hidden_observe_cov_id_name(&observe.name), 0)
                } else {
                    debug_assert_ne!(
                        input_plan.current_group_policy(),
                        CurrentInputGroupPolicy::Delegate,
                        "delegate consumes cannot be ranged"
                    );
                    // Leader `self` occupies `cov[0]`, so consumed inputs start at `cov[1]`.
                    (input_references.consumed(interaction.id())?, hidden_cov_id_name(), 1)
                };
                let stem = range_input_stem(interaction.id(), interaction.handle());
                let location = InputRangeLocation {
                    covenant_id,
                    range: RangeValueLocation { first_index: slot_offset + start, count: hidden_input_count_name(&stem), minimum },
                    stem,
                };
                bindings.input_ranges.insert(reference.id(), location);
            }
        }

        let mut output_values = BTreeMap::new();
        for interaction in entry_model.current().outputs() {
            if let Some((minimum, _, _)) = output_plan.current_output_range(interaction.id()) {
                let InteractionLocation::Range { start, .. } = interaction.location() else {
                    unreachable!("ranged output retains a ranged location");
                };
                let crate::compiler::model::InteractionId::CurrentOutput(output) = interaction.id() else {
                    unreachable!("current output has an emit identity")
                };
                let id = *declaration_bindings
                    .entry_emits
                    .get(&(entry_model.id.index, output))
                    .ok_or_else(|| ArgentError::new("ranged output has no bound local identity"))?;
                bindings.attach_output_range(
                    id,
                    RangeValueLocation { first_index: start, count: hidden_output_count_name(interaction.handle()), minimum },
                );
            } else {
                let output_index = hidden_output_idx_name(interaction.handle());
                output_values.insert(interaction.id(), output_index);
            }
        }
        // This entry creates spawned outputs, so it owns their value policy.
        // Observed outputs remain the responsibility of their emitting contracts,
        // while their range lengths and output values remain readable in entry expressions.
        for group in entry_model.existing_groups() {
            let observe = group.observe().expect("existing covenant group retains its observe declaration");
            for interaction in group.outputs() {
                let InteractionId::ObservedOutput { observe: observe_index, .. } = interaction.id() else {
                    unreachable!("existing output has an observe identity")
                };
                let root = *declaration_bindings
                    .entry_observes
                    .get(&(entry_model.id.index, observe_index))
                    .ok_or_else(|| ArgentError::new("observe group has no bound local identity"))?;
                if let Some((minimum, _)) = interaction.cardinality().range_bounds() {
                    let InteractionLocation::Range { start, .. } = interaction.location() else {
                        unreachable!("ranged observed output retains a ranged location")
                    };
                    let stem = range_output_stem(interaction.id(), interaction.handle());
                    bindings.observed_output_ranges.entry(root).or_default().insert(
                        interaction.handle().to_string(),
                        ObservedOutputRange {
                            covenant_id: hidden_observe_cov_id_name(&observe.name),
                            location: RangeValueLocation { first_index: start, count: hidden_output_count_name(&stem), minimum },
                        },
                    );
                } else {
                    bindings.observed_singleton_outputs.entry(root).or_default().insert(
                        interaction.handle().to_string(),
                        hidden_observed_output_idx_name(&observe.name, interaction.handle()),
                    );
                }
            }
        }
        for group in entry_model.genesis_groups() {
            let spawn = group.spawn().expect("genesis group retains its spawn declaration");
            for interaction in group.outputs() {
                if let Some((minimum, _)) = interaction.cardinality().range_bounds() {
                    let InteractionId::SpawnedOutput { spawn: spawn_index, .. } = interaction.id() else {
                        unreachable!("genesis output has a spawn identity")
                    };
                    let root = *declaration_bindings
                        .entry_spawns
                        .get(&(entry_model.id.index, spawn_index))
                        .ok_or_else(|| ArgentError::new("spawn group has no bound local identity"))?;
                    bindings
                        .spawned_output_ranges
                        .entry(root)
                        .or_default()
                        .insert(interaction.handle().to_string(), SpawnedOutputRange::new(interaction, minimum));
                } else {
                    let output_index = hidden_spawn_output_idx_name(&spawn.name, interaction.handle());
                    output_values.insert(interaction.id(), output_index);
                }
            }
        }

        let observed_output_fields = model.witness_plan_by_id(entry_id)?.observed_output_fields.clone();

        Ok(Self {
            entry_id,
            actor,
            entry,
            model,
            input_references,
            active_reference,
            state_values,
            bindings,
            output_plan,
            output_values,
            observed_output_fields,
            digest_helpers: RefCell::new(BTreeSet::new()),
        })
    }

    fn lower(self) -> Result<LoweredEntryBody<'a>> {
        let entry_id = self.entry_id;
        let owner = entry_id.actor;
        let mut names = SilNames::new(self.model, owner, RootSlot::Entry(entry_id.index));
        let retained_body = self.model.resolution.entry_body(entry_id)?;
        let body_cursor = SourceNodeCursor::new(entry_id.actor, RootSlot::Entry(entry_id.index)).child(ChildEdge::Body);
        let mut authored_statements = self
            .direct_authored_statements(retained_body, &body_cursor, true, &mut BTreeSet::new())
            .ok_or_else(|| self.error("retained entry body has no direct Sil AST lowering"))?;
        super::dispatch::lower_input_bindings(self.model, entry_id, &mut authored_statements);
        {
            let statements = &mut authored_statements;
            let storage = self.model.storage_state_for_actor(owner)?;
            let actor_fields = storage.fields.iter().map(|field| field.name.clone()).collect();
            CoSpentLowerer::new(&names, &actor_fields)
                .lower_entry_statements(statements)
                .map_err(|err| self.error(err.to_string()))?;
            let mut input_states = EntryInputStateAstLowerer {
                actor: self.actor,
                entry_id,
                names: &names,
                references: self.input_references,
                model: self.model,
                state_values: self.state_values,
                output_plan: self.output_plan,
                output_values: &self.output_values,
                bindings: &self.bindings,
                active_reference: &self.active_reference,
                digest_helpers: &self.digest_helpers,
                error: None,
            };
            for statement in statements.iter_mut() {
                input_states.visit_statement(statement);
            }
            if let Some(error) = input_states.error {
                return Err(self.error(error.to_string()));
            }
            for statement in statements {
                names.visit_statement(statement);
            }
        }
        super::dispatch::lower_calls(self.model, owner, &mut authored_statements);
        Ok(LoweredEntryBody { digest_helpers: self.digest_helpers.into_inner(), authored_statements })
    }

    fn direct_authored_statements(
        &self,
        statements: &[AuthoredEntryStatement<'a>],
        cursor: &SourceNodeCursor,
        indexed: bool,
        materialized_selectors: &mut BTreeSet<String>,
    ) -> Option<Vec<sil::Statement<'a>>> {
        let mut result = Vec::with_capacity(statements.len());
        for (index, statement) in statements.iter().enumerate() {
            let statement_cursor = if indexed { cursor.child(ChildEdge::Statement(index)) } else { cursor.clone() };
            // The parser checked the unsafe tail. The prelude binds its output and authored code decides its script.
            if matches!(statement, AuthoredEntryStatement::UnsafeBecome { .. }) {
                continue;
            }
            if let AuthoredEntryStatement::ForeignBecome { routes, .. } = statement {
                let entry_model = self.model.entry_model_by_id(self.entry_id).ok()?;
                let group_site = self.model.resolution.nodes().find(&statement_cursor.child(ChildEdge::ForeignGroup).address)?;
                let group_id = entry_model.foreign_group(group_site)?;
                let covenant_group = entry_model.group(group_id)?;
                for route in routes {
                    let (route_group, output_id) = entry_model.route_output(route.id)?;
                    if route_group != group_id {
                        return None;
                    }
                    let output = covenant_group.outputs().iter().find(|output| output.id() == output_id)?;
                    let context = Self::covenant_output_context(covenant_group, output);
                    result.extend(self.covenant_output_route_ast(context, output, route)?);
                }
                continue;
            }
            if let AuthoredEntryStatement::Become { routes, .. } = statement {
                let entry_model = self.model.entry_model_by_id(self.entry_id).ok()?;
                let owner = entry_model.id.actor;
                let route_names = SilNames::new(self.model, owner, RootSlot::Entry(entry_model.id.index));
                for route in routes {
                    let resolved = entry_model.route(route.id)?;
                    if let ResolvedSuccessor::Constructed { arity: RouteArity::Many, .. } = &resolved.successor {
                        let (group_id, output_id) = entry_model.route_output(resolved.id)?;
                        if group_id != crate::compiler::model::CovenantGroupId::Current {
                            return None;
                        }
                        let output = entry_model.current().outputs().iter().find(|output| output.id() == output_id)?;
                        let target_id = self.model.route_static_target_id(resolved).ok()?;
                        let AuthoredSuccessor::Constructed { state, many: true, .. } = &route.successor else { return None };
                        // An argumentless self route can reuse the active input's complete SPK when its physical layout is empty.
                        let spk = if state.is_none()
                            && target_id == StaticActorId::InApp(owner)
                            && self.model.has_empty_physical_layout(owner).ok()?
                        {
                            Some(sil::input_spk(sil::active_input()))
                        } else {
                            self.fixed_output_spk(&target_id)
                        };
                        if let Some(spk) = spk {
                            let length = state.as_deref().map(|states| match &states.kind {
                                sil::ExprKind::Array { values, .. } => sil::int(values.len() as i64),
                                _ => sil::len(states.clone()),
                            });
                            result.extend(self.ranged_output_checks(output, length, |_, index| {
                                let index = sil::op::auth_output_idx(sil::active_input(), index);
                                Some(vec![sil::require(sil::eq(sil::output_spk(index), spk))])
                            })?);
                            continue;
                        }
                        let target = plan_actor_output_state(self.entry_id.actor, &target_id, self.model).ok()?;
                        let validation = plan_output_validation(
                            self.entry_id,
                            self.entry,
                            OutputValidationContext::Actor { target: target_id },
                            hidden_output_temporary_name(route.id, &resolved.output, OutputTemporaryRole::Physical),
                            self.model,
                        )
                        .ok()?;
                        result.extend(self.ranged_output_route_ast(output, route, &target, validation, |index| {
                            sil::op::auth_output_idx(sil::active_input(), index)
                        })?);
                        continue;
                    }
                    if let ResolvedSuccessor::Constructed { arity: RouteArity::One, bound: Some(bound), .. } = &resolved.successor {
                        let AuthoredSuccessor::Constructed { state, many: false, .. } = &route.successor else {
                            return None;
                        };
                        let selector = match bound.actor_target {
                            BoundRouteActor::Local(local) => {
                                self.model.entry_model_by_id(self.entry_id).ok()?.selector_for_local(local)
                            }
                            BoundRouteActor::Selector(_) => None,
                            BoundRouteActor::Fixed(_) | BoundRouteActor::Linked(_) => None,
                            BoundRouteActor::Expression(_) => return None,
                        };
                        let target_id = selector.is_none().then(|| self.model.route_static_target_id(resolved)).transpose().ok()?;
                        if target_id == Some(StaticActorId::InApp(owner)) && self.model.has_empty_physical_layout(owner).ok()? {
                            result.push(Self::exact_self_output_ast(&resolved.output));
                            continue;
                        }
                        if let Some(spk) = target_id.as_ref().and_then(|target| self.fixed_output_spk(target)) {
                            result.push(sil::require(sil::eq(
                                sil::output_spk(sil::ident(hidden_output_idx_name(&resolved.output))),
                                spk,
                            )));
                            continue;
                        }
                        let target = match selector {
                            Some(selector) => plan_selector_output_state(self.entry_id.actor, selector, self.model).ok()?,
                            None => plan_actor_output_state(self.entry_id.actor, target_id.as_ref()?, self.model).ok()?,
                        };
                        let physical_ast = self.scalar_output_state_ast(
                            &target,
                            state.as_deref(),
                            hidden_output_temporary_name(route.id, &resolved.output, OutputTemporaryRole::Source),
                            &BTreeMap::new(),
                            &mut result,
                        )?;
                        let context = match selector {
                            Some(selector) => OutputValidationContext::Selector {
                                selector,
                                template: hidden_template_selector_template_name(&selector.name),
                            },
                            None => OutputValidationContext::Actor { target: target_id? },
                        };
                        let validation = plan_output_validation(
                            self.entry_id,
                            self.entry,
                            context,
                            hidden_output_temporary_name(route.id, &resolved.output, OutputTemporaryRole::Physical),
                            self.model,
                        )
                        .ok()?;
                        let mut validation_statements = validation
                            .direct_ast_statements(&target, sil::ident(hidden_output_idx_name(&resolved.output)), physical_ast)?
                            .into_iter();
                        // Stabilize the physical state before selector checks, preserving the existing template bytecode.
                        if !target.is_unwrapped_authored_value() {
                            result.push(validation_statements.next()?);
                        }
                        if let Some(selector) = selector
                            && materialized_selectors.insert(selector.name.clone())
                        {
                            let index = if let Some(fixed_index) = selector.fixed_index {
                                sil::int(fixed_index as i64)
                            } else {
                                sil::ident(route_names.local_name(selector.binding?)?)
                            };
                            result.extend(self.selector_template_ast(selector, index)?);
                        }
                        result.extend(validation_statements);
                        continue;
                    }
                    if !matches!(resolved.successor, ResolvedSuccessor::ExactSelf) {
                        return None;
                    }
                    result.push(Self::exact_self_output_ast(&resolved.output));
                }
                continue;
            }
            result.push(match statement {
                AuthoredEntryStatement::Sil(statement) => (**statement).clone(),
                AuthoredEntryStatement::Serve { binders, prefix, answer, span, .. } => {
                    super::dispatch::serve(self.model, self.state_values, self.entry_id, binders, prefix, (**answer).clone(), *span)
                }
                AuthoredEntryStatement::Block { statements, span } => {
                    let mut nested_selectors = materialized_selectors.clone();
                    sil::Statement::Block {
                        body: self.direct_authored_statements(statements, &statement_cursor, true, &mut nested_selectors)?,
                        span: *span,
                    }
                }
                AuthoredEntryStatement::If { condition, then_branch, else_branch, span, .. } => {
                    let AuthoredEntryStatement::Block { statements: then_statements, span: then_span } = then_branch.as_ref() else {
                        return None;
                    };
                    let then_branch = self.direct_authored_statements(
                        then_statements,
                        &statement_cursor.child(ChildEdge::ThenBranch),
                        true,
                        &mut materialized_selectors.clone(),
                    )?;
                    let (else_branch, else_span) = match else_branch.as_deref() {
                        Some(AuthoredEntryStatement::Block { statements, span }) => (
                            Some(self.direct_authored_statements(
                                statements,
                                &statement_cursor.child(ChildEdge::ElseBranch),
                                true,
                                &mut materialized_selectors.clone(),
                            )?),
                            Some(*span),
                        ),
                        Some(other @ AuthoredEntryStatement::If { span, .. }) => (
                            Some(self.direct_authored_statements(
                                std::slice::from_ref(other),
                                &statement_cursor.child(ChildEdge::ElseBranch),
                                false,
                                &mut materialized_selectors.clone(),
                            )?),
                            Some(*span),
                        ),
                        None => (None, None),
                        Some(_) => return None,
                    };
                    sil::Statement::If {
                        condition: condition.clone(),
                        then_branch,
                        else_branch,
                        span: *span,
                        then_span: *then_span,
                        else_span,
                    }
                }
                AuthoredEntryStatement::Become { .. } | AuthoredEntryStatement::UnsafeBecome { .. } => {
                    unreachable!("current routes are handled above")
                }
                AuthoredEntryStatement::ForeignBecome { .. } => return None,
            });
        }
        Self::discard_unrestricted_markers(&mut result);
        Some(result)
    }

    /// `unrestricted(value)` records a compile-time output policy; it is not a Sil call.
    fn discard_unrestricted_markers(statements: &mut Vec<sil::Statement<'a>>) {
        statements.retain(|statement| !matches!(statement, sil::Statement::FunctionCall { name, .. } if name == word::UNRESTRICTED));
        for statement in statements {
            match statement {
                sil::Statement::Block { body, .. } | sil::Statement::For { body, .. } => Self::discard_unrestricted_markers(body),
                sil::Statement::If { then_branch, else_branch, .. } => {
                    Self::discard_unrestricted_markers(then_branch);
                    if let Some(else_branch) = else_branch {
                        Self::discard_unrestricted_markers(else_branch);
                    }
                }
                _ => {}
            }
        }
    }

    fn selector_template_ast<'i>(&self, selector: &TemplateSelector, selector_expr: sil::Expr<'i>) -> Option<Vec<sil::Statement<'i>>> {
        let spec =
            self.model.witness_plan_by_id(self.entry_id).ok()?.selectors.iter().find(|spec| Some(spec.binding) == selector.binding)?;
        let index = hidden_template_selector_index_name(&selector.name);
        let table = sil::ident(hidden_route_family_table_name_by_id(&spec.family_id));
        let start = sil::mul(sil::ident(&index), sil::int(32));
        let end = sil::add(sil::mul(sil::ident(&index), sil::int(32)), sil::int(32));
        let template = sil::call("byte[32]", [sil::slice(table, start, end)]);
        Some(vec![
            sil::let_var(sil::ty_int(), &index, selector_expr),
            sil::require(sil::ge(sil::ident(&index), sil::int(0))),
            sil::require(sil::lt(sil::ident(&index), sil::int(selector.variant_actor_ids().ok()?.len() as i64))),
            sil::let_var(sil::ty_bytes32(), hidden_template_selector_template_name(&selector.name), template),
        ])
    }

    /// Materialize each output with the target's planned context and proof.
    fn ranged_output_route_ast(
        &self,
        output: &EntryInteraction<'a>,
        route: &AuthoredEntryRoute<'a>,
        target: &OutputStateTarget,
        validation: PlannedOutputValidation,
        output_index: impl FnOnce(sil::Expr<'a>) -> sil::Expr<'a>,
    ) -> Option<Vec<sil::Statement<'a>>> {
        let AuthoredSuccessor::Constructed { state, many: true, .. } = &route.successor else { return None };
        let states = state.as_deref();
        if states.is_some_and(|states| !matches!(states.kind, sil::ExprKind::Identifier(_))) {
            return None;
        }
        self.ranged_output_checks(output, states.cloned().map(sil::len), |position, index| {
            let item = states.map(|states| sil::index(states.clone(), position));
            let mut body = Vec::new();
            let physical_ast = self.scalar_output_state_ast(
                target,
                item.as_ref(),
                hidden_output_temporary_name(route.id, output.handle(), OutputTemporaryRole::Source),
                &BTreeMap::new(),
                &mut body,
            )?;
            body.extend(validation.direct_ast_statements(target, output_index(index), physical_ast)?);
            Some(body)
        })
    }

    fn ranged_output_checks(
        &self,
        output: &EntryInteraction<'a>,
        state_count: Option<sil::Expr<'a>>,
        checks: impl FnOnce(sil::Expr<'a>, sil::Expr<'a>) -> Option<Vec<sil::Statement<'a>>>,
    ) -> Option<Vec<sil::Statement<'a>>> {
        let InteractionLocation::Range { start, .. } = output.location() else { return None };
        let (_, maximum) = output.cardinality().range_bounds()?;
        let stem = range_output_stem(output.id(), output.handle());
        let count = hidden_output_count_name(&stem);
        let position = hidden_output_position_name(&stem);
        let mut statements = Vec::new();
        if let Some(state_count) = state_count {
            statements.push(sil::require(sil::eq(state_count, sil::ident(&count))));
        }
        // Spawn witnesses already contain only this range's global output indices.
        let index = if start == 0 || matches!(output.id(), InteractionId::SpawnedOutput { .. }) {
            sil::ident(&position)
        } else {
            sil::add(sil::int(start as i64), sil::ident(&position))
        };
        let body = checks(sil::ident(&position), index)?;
        statements.push(sil::for_stmt(position, sil::int(0), sil::ident(count), sil::int(maximum), body));
        Some(statements)
    }

    fn covenant_output_route_ast(
        &self,
        context: CovenantOutputContext<'a>,
        output: &EntryInteraction<'a>,
        route: &AuthoredEntryRoute<'a>,
    ) -> Option<Vec<sil::Statement<'a>>> {
        let interaction_id = output.id();
        let outputs = self.model.entry_output_plan_by_id(self.entry_id).ok()?;
        let target_id = match context {
            CovenantOutputContext::Existing { .. } => outputs.observed_target(interaction_id).ok()?,
            CovenantOutputContext::Genesis { .. } => outputs.spawned_target(interaction_id).ok()?,
        };
        let target_plan = self.model.output_plan_by_id(self.entry_id.actor).ok()?.target(target_id).ok()?;
        let target = output_state_target(self.entry_id.actor, target_plan, self.model).ok()?;
        let observed_spec = match context {
            CovenantOutputContext::Existing { .. } => {
                Some(self.model.entry_output_plan_by_id(self.entry_id).ok()?.observed_witness(interaction_id).ok()?)
            }
            CovenantOutputContext::Genesis { .. } => None,
        };
        let (template, template_ast) = match context {
            CovenantOutputContext::Existing { output, .. } => {
                let spec = observed_spec?;
                match &spec.template_source {
                    ObservedTemplateSource::FixedInApp(id) => {
                        let name = hidden_template_name(&self.model.types.display_names[id]);
                        (name.clone(), sil::ident(name))
                    }
                    ObservedTemplateSource::FixedLinked(id) => {
                        let linked = self.model.linked_actors.get(id)?;
                        let name = hidden_imported_template_name(&ImportedTemplateSpec::from_linked(linked));
                        (name.clone(), sil::ident(name))
                    }
                    ObservedTemplateSource::DynamicBinding => (output.actor.clone(), sil::ident(&output.actor)),
                    ObservedTemplateSource::ActorTypeValue => {
                        let source = spec.source.as_ref()?;
                        let name = match source {
                            ClauseActorTypeRef::StateField { field, .. } => field.field(),
                            ClauseActorTypeRef::EntryArgument { name, .. } => name,
                        };
                        (name.to_string(), self.actor_type_value_ast(source)?)
                    }
                    ObservedTemplateSource::Witness => {
                        let name = hidden_observed_actor_template_name(spec);
                        (name.clone(), sil::ident(name))
                    }
                }
            }
            CovenantOutputContext::Genesis { .. } => match outputs.spawned_actor(interaction_id).ok()? {
                Some(StaticActorId::InApp(id)) => {
                    let name = hidden_template_name(&self.model.types.display_names[id]);
                    (name.clone(), sil::ident(name))
                }
                Some(StaticActorId::Linked(id)) => {
                    let actor = self.model.linked_actors.get(id)?;
                    let name = hidden_imported_template_name(&ImportedTemplateSpec::from_linked(actor));
                    (name.clone(), sil::ident(name))
                }
                None => {
                    let CovenantOutputContext::Genesis { .. } = context else { unreachable!() };
                    let source =
                        self.model.witness_plan_by_id(self.entry_id).ok()?.spawn_output(interaction_id).ok()?.source.as_ref()?;
                    let name = match source {
                        ClauseActorTypeRef::StateField { field, .. } => field.field(),
                        ClauseActorTypeRef::EntryArgument { name, .. } => name,
                    };
                    (name.to_string(), self.actor_type_value_ast(source)?)
                }
            },
        };
        let validation_context = match context {
            CovenantOutputContext::Existing { .. } => {
                OutputValidationContext::Observed { id: interaction_id, template, template_ast: Some(Box::new(template_ast)) }
            }
            CovenantOutputContext::Genesis { .. } => {
                OutputValidationContext::Spawned { id: interaction_id, template, template_ast: Some(Box::new(template_ast)) }
            }
        };
        let validation = plan_output_validation(
            self.entry_id,
            self.entry,
            validation_context,
            hidden_output_temporary_name(route.id, context.output_name(), OutputTemporaryRole::Physical),
            self.model,
        )
        .ok()?;
        if output.location().is_range() {
            return match context {
                CovenantOutputContext::Existing { observe, .. } => {
                    let cov_id = hidden_observe_cov_id_name(&observe.name);
                    self.ranged_output_route_ast(output, route, &target, validation, |index| {
                        sil::op::cov_output_idx(sil::ident(cov_id), index)
                    })
                }
                CovenantOutputContext::Genesis { .. } => {
                    let (minimum, _) = output.cardinality().range_bounds()?;
                    let range = SpawnedOutputRange::new(output, minimum);
                    self.ranged_output_route_ast(output, route, &target, validation, |index| range.index(index))
                }
            };
        }
        let AuthoredSuccessor::Constructed { state, many: false, .. } = &route.successor else {
            return None;
        };
        let mut statements = Vec::new();
        let virtual_fields = match context {
            CovenantOutputContext::Existing { observe, output } => self
                .observed_output_fields
                .iter()
                .filter(|spec| spec.observe == observe.name && spec.handle == output.name)
                .map(|spec| (spec.field.clone(), sil::ident(hidden_observed_output_field_name(spec))))
                .collect(),
            CovenantOutputContext::Genesis { .. } => BTreeMap::new(),
        };
        let physical_ast = self.scalar_output_state_ast(
            &target,
            state.as_deref(),
            hidden_output_temporary_name(route.id, context.output_name(), OutputTemporaryRole::Source),
            &virtual_fields,
            &mut statements,
        )?;
        let output_index = match context {
            CovenantOutputContext::Existing { .. } => hidden_observed_output_idx_name(context.group_name(), context.output_name()),
            CovenantOutputContext::Genesis { .. } => hidden_spawn_output_idx_name(context.group_name(), context.output_name()),
        };
        statements.extend(validation.direct_ast_statements(&target, sil::ident(output_index), physical_ast)?);
        Some(statements)
    }

    fn exact_self_output_ast(output: &str) -> sil::Statement<'static> {
        sil::require(sil::eq(sil::output_spk(sil::ident(hidden_output_idx_name(output))), sil::input_spk(sil::active_input())))
    }

    fn fixed_output_spk(&self, target: &StaticActorId) -> Option<sil::Expr<'static>> {
        self.model
            .fixed_current_target(self.entry_id.actor, target)
            .map(|id| sil::call("byte[]", [sil::ident(fixed_actor_spk_name(&self.model.types.display_names[&id]))]))
    }

    fn scalar_output_state_ast(
        &self,
        target: &OutputStateTarget,
        state: Option<&sil::Expr<'a>>,
        source_name: String,
        virtual_fields: &BTreeMap<String, sil::Expr<'static>>,
        statements: &mut Vec<sil::Statement<'a>>,
    ) -> Option<sil::Expr<'a>> {
        let lowering = self.model.state_lowering_by_id(self.entry_id.actor).ok()?;
        let Some(mut value) = state.cloned() else {
            return target.materialize_empty_ast(lowering, self.model);
        };
        let names = SilNames::new(self.model, self.entry_id.actor, RootSlot::Entry(self.entry_id.index));
        if let sil::ExprKind::Identifier(field) = &value.kind
            && matches!(names.binding(value.span), Some(Binding::ActorField))
            && let Some(projected) = self.active_reference.project_field_ast(field)
        {
            value = projected;
        }
        // Retain authored identifier spans for the later bound-name lowering pass.
        let source = match &mut value.kind {
            sil::ExprKind::Identifier(_) => value,
            _ => {
                if let sil::ExprKind::StructLiteral { name, .. } = &mut value.kind {
                    *name = target.authored_sil_type().to_string();
                }
                statements.push(sil::let_var(sil::ty_custom(target.authored_sil_type()), &source_name, value));
                sil::ident(source_name)
            }
        };
        target.materialize_authored_ast(source, virtual_fields, lowering, self.model)
    }

    fn actor_type_value_ast(&self, source: &ClauseActorTypeRef) -> Option<sil::Expr<'static>> {
        match source {
            ClauseActorTypeRef::StateField { field, .. } => self.active_reference.project_field_ast(field.field()),
            ClauseActorTypeRef::EntryArgument { name, .. } => Some(sil::ident(name)),
        }
    }

    fn covenant_output_context(group: &CovenantGroup<'a>, interaction: &EntryInteraction<'a>) -> CovenantOutputContext<'a> {
        match (group.observe(), group.spawn(), interaction.source()) {
            (Some(observe), None, InteractionSource::ObserveOutput(output)) => CovenantOutputContext::Existing { observe, output },
            (None, Some(spawn), InteractionSource::SpawnOutput(output)) => CovenantOutputContext::Genesis { spawn, output },
            _ => unreachable!("external covenant output retains its matching source clause"),
        }
    }
}

impl BodyLowerer<'_, '_, '_> {
    fn error(&self, message: impl Into<String>) -> ArgentError {
        ArgentError::new(format!("{} in `{}::{}`", message.into(), self.actor.name, self.entry.name))
    }
}
