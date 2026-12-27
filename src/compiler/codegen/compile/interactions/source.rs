use argent_validator::ast::Emits;
use argent_validator::check::interactions::{
    ActorValue, Binding, Cardinality, Domain, FixedActor, ForeignActor, Handle, Observe, Side, Source, Spawn, Value,
};

use crate::compiler::codegen::sil::compact_expr;
use crate::compiler::model::{
    AppCompilationContext, ConstResolver, InteractionId, ResolvedType, ResolvedTypeBase, link::LinkedActorId,
};
use crate::compiler::resolve::{ActorSourceBinding, ClauseReference, DeclarationBindings, ResolvedName};
use crate::compiler::syntax::node::{DeclId, EntryId, NodeId, SymbolKind};
use crate::compiler::syntax::{
    self, CardinalityBound, ConsumeDecl, EmitOutput, EmitSpec, EntryDecl, ObserveDecl, ObservedActorDecl, SpawnDecl, SpawnOutputDecl,
};

pub(super) struct Authored<'a, 'm> {
    pub(super) model: &'a AppCompilationContext<'m>,
    pub(super) constants: &'a ConstResolver,
    pub(super) id: EntryId,
    pub(super) entry: &'a EntryDecl,
}

impl Source for Authored<'_, '_> {
    type Actor = DeclId;
    type Consume = ConsumeDecl;
    type Emit = EmitOutput;
    type Observe = ObserveDecl;
    type Observed = ObservedActorDecl;
    type Spawn = SpawnDecl;
    type Spawned = SpawnOutputDecl;

    fn consumes(&self) -> &[ConsumeDecl] {
        &self.entry.consumes
    }

    fn consume<'a>(&'a self, node: &'a ConsumeDecl) -> Option<(Handle<'a>, &'a [u8])> {
        // Consume metadata retains the authored actor spelling, including any alias.
        Some((self.handle(&node.name, &node.cardinality)?, node.actor.as_bytes()))
    }

    fn emits(&self) -> Emits<'_, EmitOutput> {
        match &self.entry.emits {
            EmitSpec::None => Emits::None,
            EmitSpec::DynamicScript { name } => Emits::Dynamic(name.as_bytes()),
            EmitSpec::Outputs(outputs) => Emits::Outputs(outputs),
        }
    }

    fn emit<'a>(&'a self, node: &'a EmitOutput) -> Option<(Handle<'a>, usize)> {
        Some((self.handle(&node.name, &node.cardinality)?, node.actors.len()))
    }

    fn emit_domain(&self, output: usize, member: usize) -> Option<Domain<'_, DeclId>> {
        let &id = self.bindings().entry_emit_targets.get(&(self.id.index, output, member))?;
        match id.kind() {
            SymbolKind::Actor => Some(Domain::Actor(id)),
            SymbolKind::ActorEnum => Some(Domain::Enumeration(self.model.types.enum_variants.get(&id)?)),
            _ => None,
        }
    }

    fn actor_name(&self, actor: DeclId) -> Option<&[u8]> {
        self.model.app_actors.name(actor).map(str::as_bytes)
    }

    fn observes(&self) -> &[ObserveDecl] {
        &self.entry.observes
    }

    fn observe<'a>(&self, node: &'a ObserveDecl) -> Observe<'a, ObservedActorDecl> {
        Observe { name: node.name.as_bytes(), inputs: &node.inputs, outputs: &node.outputs }
    }

    fn observed_covenant(&self, node: &ObserveDecl, group: usize) -> Option<(Vec<u8>, Value<'_>)> {
        let reference = self.bindings().observe_covenant_references.get(&(self.id.index, group))?.as_ref()?;
        Some((compact_expr(&node.covenant_expr).into_bytes(), clause_value(reference)?))
    }

    fn observed<'a>(
        &'a self,
        node: &'a ObservedActorDecl,
        group: usize,
        side: Side,
        index: usize,
    ) -> Option<(Handle<'a>, ForeignActor<'a>)> {
        let interaction = match side {
            Side::Input => InteractionId::ObservedInput { observe: group, input: index },
            Side::Output => InteractionId::ObservedOutput { observe: group, output: index },
        };
        let site = interaction.actor_target_site(self.id, self.model.resolution).ok()?;
        Some((self.handle(&node.name, &node.cardinality)?, self.foreign_actor(site)?))
    }

    fn spawns(&self) -> &[SpawnDecl] {
        &self.entry.spawns
    }

    fn spawn<'a>(&self, node: &'a SpawnDecl) -> Spawn<'a, SpawnOutputDecl> {
        Spawn { name: node.name.as_bytes(), covenant: node.covenant.as_bytes(), outputs: &node.outputs }
    }

    fn spawned<'a>(&'a self, node: &'a SpawnOutputDecl, group: usize, index: usize) -> Option<(Handle<'a>, ForeignActor<'a>)> {
        let site =
            InteractionId::SpawnedOutput { spawn: group, output: index }.actor_target_site(self.id, self.model.resolution).ok()?;
        Some((self.handle(&node.name, &node.cardinality)?, self.foreign_actor(site)?))
    }
}

impl Authored<'_, '_> {
    fn bindings(&self) -> &DeclarationBindings {
        self.model.resolution.bindings(self.id.actor)
    }

    fn handle<'a>(&self, name: &'a str, cardinality: &syntax::Cardinality) -> Option<Handle<'a>> {
        let cardinality = match cardinality {
            syntax::Cardinality::One => Cardinality::One,
            syntax::Cardinality::Range { minimum, maximum } => {
                Cardinality::Range { minimum: self.bound(minimum)?, maximum: self.bound(maximum)? }
            }
        };
        Some(Handle { name: name.as_bytes(), cardinality })
    }

    fn bound(&self, bound: &CardinalityBound) -> Option<i64> {
        match bound {
            CardinalityBound::Literal(value) => Some(*value),
            CardinalityBound::Const(name) => {
                let ResolvedName::Declaration(id) = self.bindings().names.get(name)? else { return None };
                self.constants.resolve_int(self.model.types.display_names.get(id)?).ok()
            }
        }
    }

    fn state_name(&self, id: DeclId) -> Option<&[u8]> {
        self.model.types.display_names.get(&id).map(String::as_bytes)
    }

    fn fixed_actor(&self, target: ResolvedName) -> Option<FixedActor<'_>> {
        match target {
            ResolvedName::Declaration(id) => {
                let actor = self.model.app_actors.name(id)?.as_bytes();
                let state = self.state_name(*self.model.types.actor_states.get(&id)?)?;
                Some(FixedActor { app: self.model.app_name.as_bytes(), actor, state, linked: false })
            }
            ResolvedName::AppMember(member) => {
                let id = LinkedActorId::from_member(member, self.model.resolution);
                let target = self.model.linked_actors.get(&id)?;
                Some(FixedActor {
                    app: target.app.as_bytes(),
                    actor: target.actor.as_bytes(),
                    state: target.state.as_bytes(),
                    linked: true,
                })
            }
            ResolvedName::Module(_) => None,
        }
    }

    fn foreign_actor(&self, site: NodeId) -> Option<ForeignActor<'_>> {
        let bindings = self.bindings();
        if let Some(binding) = bindings.local_actor_targets.get(&site) {
            let binding = match binding {
                ActorSourceBinding::Local(local) => Binding::Local(local.index),
                ActorSourceBinding::StateField(index) => Binding::Field(*index),
            };
            let open_state = match bindings.open_state_targets.get(&site) {
                Some(state) => Some(self.state_name(*state)?),
                None => None,
            };
            let value =
                bindings.clause_actor_references.get(&site).and_then(Option::as_ref).and_then(|reference| self.actor_value(reference));
            Some(ForeignActor::Local { binding, open_state, value })
        } else {
            Some(ForeignActor::Static(self.fixed_actor(*bindings.actor_targets.get(&site)?)?))
        }
    }

    fn actor_value<'a>(&'a self, reference: &'a ClauseReference) -> Option<ActorValue<'a>> {
        let ty = match reference {
            ClauseReference::StateField { index: Some(index), .. } => {
                let state = self.model.source_state_id_by_decl(self.bindings().actor_state?).ok()?;
                let storage = self.model.state_decl_id_by_source(self.model.storage_source_id(&state))?;
                self.model.types.state_fields.get(&(storage, *index))?
            }
            ClauseReference::EntryArgument { index, .. } => {
                self.model.types.entry_params.get(&(self.id.actor, self.id.index, *index))?
            }
            _ => return None,
        };
        let ResolvedType { base: ResolvedTypeBase::ActorHandle(declaration), .. } = ty else { return None };
        Some(ActorValue { state: self.state_name(*declaration)?, source: clause_value(reference)? })
    }
}

fn clause_value(reference: &ClauseReference) -> Option<Value<'_>> {
    match reference {
        ClauseReference::StateField { name, index: Some(_) } => Some(Value::Field(name.as_bytes())),
        ClauseReference::EntryArgument { name, index } => Some(Value::Argument { name: name.as_bytes(), index: *index }),
        _ => None,
    }
}
