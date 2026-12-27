//! Read the authored observation clauses, their bindings, and retained Sil nodes.

use argent_validator::check::observe::{self, Actor, Field, Group, Input, Layout, Output, Range, Slot, Syntax, Template};
use silverscript_lang::ast::{ExprKind, Statement};

use crate::compiler::codegen::sil::{
    hidden_observed_actor_prefix_len_name, hidden_observed_actor_suffix_len_name, hidden_observed_actor_template_name,
    hidden_template_name, hidden_witness_prefix_len_name, hidden_witness_prefix_name, hidden_witness_suffix_len_name,
    hidden_witness_suffix_name, render_sil_state_type,
};
use crate::compiler::model::{
    AppCompilationContext, ClauseActorTypeRef, ConstResolver, CovenantIdSource, EntryModel, InteractionId, ObservedActorSide,
    ObservedActorWitnessSpec, ObservedTemplateSource, StaticActorId, TemplateWitnessForm, observed_open_state_for_decl,
    resolve_observe_covenant_id_source,
};
use crate::compiler::resolve::ActorSourceBinding;
use crate::compiler::syntax::node::RootSlot;
use crate::compiler::syntax::{Cardinality, CardinalityBound, ObserveDecl, ObservedActorDecl};
use crate::error::{ArgentError, Result};

use super::{CompiledActors, Reader};

mod types;

impl Syntax for Reader<'_> {
    fn declaration_type(&self, stmt: &Self::S) -> Option<(Vec<u8>, usize)> {
        let Statement::VariableDefinition { type_ref, modifiers, .. } = stmt else { return None };
        Some((type_ref.type_name().into_bytes(), modifiers.len()))
    }

    fn assignment<'a>(&self, stmt: &'a Self::S) -> Option<(&'a [u8], &'a Self::E)> {
        let Statement::Assign { name, expr, .. } = stmt else { return None };
        Some((name.as_bytes(), expr))
    }

    fn append<'a>(&self, expr: &'a Self::E) -> Option<(&'a Self::E, &'a [Self::E])> {
        let ExprKind::Append { source, args, .. } = &expr.kind else { return None };
        Some((source, args))
    }

    fn record<'a>(&self, expr: &'a Self::E) -> Option<(&'a [u8], usize)> {
        let ExprKind::StructLiteral { name, fields, .. } = &expr.kind else { return None };
        Some((name.as_bytes(), fields.len()))
    }

    fn record_field<'a>(&self, expr: &'a Self::E, index: usize) -> Option<(&'a [u8], &'a Self::E)> {
        let ExprKind::StructLiteral { fields, .. } = &expr.kind else { return None };
        let field = fields.get(index)?;
        Some((field.name.as_bytes(), &field.expr))
    }
}

pub(super) fn validate(model: &AppCompilationContext<'_>, actors: &CompiledActors<'_>) -> Result<()> {
    let mut consts = None;
    let singleton = model.app_actors.iter().count() == 1;
    let reader = Reader::default();
    for (_, entry) in model.entries_in_app_order() {
        if entry.source().observes.is_empty() {
            continue;
        }
        let consts = consts.get_or_insert_with(|| ConstResolver::from_resolved(model.resolution, &model.types.display_names));
        let groups = groups(model, entry, consts)?;
        let contract = actors.contract(entry.id.actor)?;
        let target = argent_validator::check::matching::unique(&reader, contract, entry.source().name.as_bytes())
            .and_then(|position| contract.functions.get(position));
        if target.and_then(|target| observe::locate(&reader, &groups, &target.body, singleton)).is_none() {
            return Err(ArgentError::new(format!(
                "translation validation failed for `{}::{}`: observed covenant prelude mismatch",
                contract.name,
                entry.source().name
            )));
        }
    }
    Ok(())
}

pub(super) fn groups(model: &AppCompilationContext<'_>, entry: &EntryModel<'_>, consts: &ConstResolver) -> Result<Vec<Group>> {
    let source = Source { model, entry, consts };
    entry.source().observes.iter().enumerate().map(|(index, group)| source.group(index, group)).collect()
}

struct Source<'m, 's> {
    model: &'m AppCompilationContext<'s>,
    entry: &'m EntryModel<'s>,
    consts: &'m ConstResolver,
}

impl Source<'_, '_> {
    fn group(&self, observe: usize, declaration: &ObserveDecl) -> Result<Group> {
        let entry = self.entry.source();
        let owner = self.model.actor_by_decl(self.entry.id.actor)?;
        let covenant_source = match resolve_observe_covenant_id_source(self.entry.id, owner, entry, self.model, declaration)? {
            CovenantIdSource::StateField { field } => field.field().as_bytes().to_vec(),
            CovenantIdSource::EntryArgument { index } => entry.params[index].name.as_bytes().to_vec(),
        };
        let inputs = declaration
            .inputs
            .iter()
            .enumerate()
            .map(|(input, node)| self.input(declaration, node, InteractionId::ObservedInput { observe, input }))
            .collect::<Result<_>>()?;
        let outputs = declaration
            .outputs
            .iter()
            .enumerate()
            .map(|(output, node)| {
                let id = InteractionId::ObservedOutput { observe, output };
                Ok(Output { slot: self.slot(node, id)?, binding: self.binding(id)? })
            })
            .collect::<Result<_>>()?;
        Ok(Group { name: declaration.name.as_bytes().to_vec(), covenant_source, inputs, outputs })
    }

    fn slot(&self, node: &ObservedActorDecl, id: InteractionId) -> Result<Slot> {
        let range = match &node.cardinality {
            Cardinality::One => None,
            Cardinality::Range { minimum, maximum } => {
                let stem = match id {
                    InteractionId::ObservedInput { observe, input } => format!("{observe}_observed_{input}_{}", node.name),
                    InteractionId::ObservedOutput { observe, output } => format!("{observe}_observed_output_{output}_{}", node.name),
                    _ => return Err(ArgentError::new("invalid observed range site")),
                };
                Some(Range { minimum: self.bound(minimum)?, maximum: self.bound(maximum)?, stem: stem.into_bytes() })
            }
        };
        Ok(Slot { name: node.name.as_bytes().to_vec(), range })
    }

    fn bound(&self, bound: &CardinalityBound) -> Result<i64> {
        match bound {
            CardinalityBound::Literal(value) => Ok(*value),
            CardinalityBound::Const(name) => self
                .consts
                .resolve_int(name)
                .map_err(|error| ArgentError::new(format!("unresolved observed range bound `{name}`: {error:?}"))),
        }
    }

    fn binding(&self, id: InteractionId) -> Result<Option<usize>> {
        let site = id.actor_target_site(self.entry.id, self.model.resolution)?;
        let bindings = self.model.resolution.bindings(self.entry.id.actor);
        match bindings.local_actor_targets.get(&site) {
            Some(ActorSourceBinding::Local(local))
                if local.owner == self.entry.id.actor && local.callable == RootSlot::Entry(self.entry.id.index) =>
            {
                Ok(Some(local.index))
            }
            Some(ActorSourceBinding::Local(_)) => Err(ArgentError::new("observed actor has a binding from a different entry")),
            Some(ActorSourceBinding::StateField(_)) | None => Ok(None),
        }
    }

    fn input(&self, declaration: &ObserveDecl, node: &ObservedActorDecl, id: InteractionId) -> Result<Input> {
        let entry_id = self.entry.id;
        let owner = self.model.actor_by_decl(entry_id.actor)?;
        let entry = self.entry.source();
        let spec =
            ObservedActorWitnessSpec::for_decl(entry_id, owner, entry, declaration, ObservedActorSide::Input, node, self.model)?;
        let lowering = self.model.state_lowering_by_id(entry_id.actor)?;
        let static_id = match &spec.template_source {
            ObservedTemplateSource::FixedInApp(id) => Some(StaticActorId::InApp(*id)),
            ObservedTemplateSource::FixedLinked(id) => Some(StaticActorId::Linked(id.clone())),
            _ => None,
        };
        let target = if let Some(id) = &static_id {
            lowering.target_for_actor(id)
        } else {
            observed_open_state_for_decl(entry_id, owner, entry, declaration, node, self.model)?
                .and_then(|state| lowering.open_state_target(&state))
        }
        .ok_or_else(|| ArgentError::new("observed input has no resolved physical layout"))?;
        let authored = lowering
            .source_representation(target.source())
            .ok_or_else(|| ArgentError::new("observed input has no authored representation"))?;
        let slot = self.slot(node, id)?;
        let fields = if slot.range.is_some() {
            target
                .source_fields()?
                .into_iter()
                .map(|field| {
                    if field.is_identity() {
                        Ok(Field::Direct {
                            source: field.source().field().as_bytes().to_vec(),
                            physical: field.sil_name().as_bytes().to_vec(),
                            ty: types::field(self.model, entry_id.actor, field.source())?,
                        })
                    } else {
                        Ok(Field::Unavailable)
                    }
                })
                .collect::<Result<_>>()?
        } else {
            Vec::new()
        };
        let layout = Layout {
            physical_type: render_sil_state_type(target.sil_type())?.into_bytes(),
            authored_type: (!self.model.is_implicit_state(target.source()))
                .then(|| render_sil_state_type(authored.sil_type()).map(String::into_bytes))
                .transpose()?,
            identity: target.source_to_storage().is_identity() && target.storage_to_physical().is_identity(),
            fields,
        };
        let actor = self.actor(node, id, &spec, static_id)?;
        Ok(Input { slot, actor, layout })
    }

    fn actor(
        &self,
        node: &ObservedActorDecl,
        id: InteractionId,
        spec: &ObservedActorWitnessSpec,
        static_id: Option<StaticActorId>,
    ) -> Result<Actor> {
        if let Some(target) = static_id {
            let reference = self.model.static_actor_reference(&target)?;
            let witness = self.model.witness_plan_by_id(self.entry.id)?.template(&target);
            let template = witness.map(|witness| static_template(&reference, witness.form));
            return if target == StaticActorId::InApp(self.entry.id.actor) {
                Ok(Actor::Current(template))
            } else {
                template.map(Actor::Static).ok_or_else(|| ArgentError::new("observed static actor has no template ABI"))
            };
        }

        let template = |hash: String| Template {
            prefix: hidden_observed_actor_prefix_len_name(spec).into_bytes(),
            suffix: hidden_observed_actor_suffix_len_name(spec).into_bytes(),
            lengths_are_bytes: false,
            hash: hash.into_bytes(),
        };
        match &spec.template_source {
            ObservedTemplateSource::DynamicBinding => {
                let binding = self.binding(id)?.ok_or_else(|| ArgentError::new("inferred observed actor has no local identity"))?;
                Ok(Actor::Inferred {
                    binding,
                    hash_witness: hidden_observed_actor_template_name(spec).into_bytes(),
                    template: template(node.actor.clone()),
                })
            }
            ObservedTemplateSource::ActorTypeValue => {
                let source = match &spec.source {
                    Some(ClauseActorTypeRef::StateField { field, .. }) => field.field().to_owned(),
                    Some(ClauseActorTypeRef::EntryArgument { name, .. }) => name.clone(),
                    None => return Err(ArgentError::new("observed actor type has no source binding")),
                };
                Ok(Actor::Value(template(source)))
            }
            ObservedTemplateSource::Witness => Ok(Actor::Witness(template(hidden_observed_actor_template_name(spec)))),
            _ => Err(ArgentError::new("observed static actor has no bound identity")),
        }
    }
}

fn static_template(reference: &str, form: TemplateWitnessForm) -> Template {
    let (prefix, suffix) = match form {
        TemplateWitnessForm::Bytes => (hidden_witness_prefix_name(reference), hidden_witness_suffix_name(reference)),
        TemplateWitnessForm::Len => (hidden_witness_prefix_len_name(reference), hidden_witness_suffix_len_name(reference)),
    };
    Template {
        prefix: prefix.into_bytes(),
        suffix: suffix.into_bytes(),
        lengths_are_bytes: form == TemplateWitnessForm::Bytes,
        hash: hidden_template_name(reference).into_bytes(),
    }
}
