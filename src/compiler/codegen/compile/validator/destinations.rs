//! Read authored binding sites and the selections used by transition validation.

use std::cell::OnceCell;

use argent_validator::check::destinations::{
    self, Actor, Cardinality, Child, Constructed, Declared, Group, Location, Output, OutputBinding, Resolved, Selected, Selector,
    SelectorSource, Source, Statement, Successor, Template,
};

use crate::compiler::{
    model::{
        AppCompilationContext, BoundRouteActor, ClauseActorTypeRef, ConstResolver, CovenantGroupId, EntryModel, InteractionId,
        InteractionLocation, InteractionSource, ObservedTemplateSource, ResolvedSuccessor, ResolvedTypeBase, StaticActorId,
        clause_actor_type_ref, link::LinkedActorId, observed_is_dynamic_binding,
    },
    resolve::{ActorSourceBinding, Binding, ClauseReference, LocalId, ResolvedName},
    syntax::{
        AuthoredEntryRoute, AuthoredEntryStatement, AuthoredSuccessor, Cardinality as AuthoredCardinality, CardinalityBound, EmitSpec,
        EntryDecl,
        body::RouteArity,
        node::{ChildEdge, DeclId, NodeId, ReferenceRole, RootSlot, SourceNodeCursor, SymbolKind},
    },
};
use crate::error::Result;

type RouteSuccessor = Successor<StaticActorId, LocalId, NodeId>;
type RouteActor = Actor<StaticActorId, LocalId>;
type RouteTemplate<'a> = Template<'a, StaticActorId, ClauseActorTypeRef>;

struct Reader<'m, 'i> {
    model: &'m AppCompilationContext<'i>,
    entry: &'m EntryModel<'i>,
    source: &'m EntryDecl,
    constants: OnceCell<ConstResolver>,
}

fn group(id: CovenantGroupId) -> Group {
    match id {
        CovenantGroupId::Current => Group::Current,
        CovenantGroupId::Existing(index) => Group::Observed(index),
        CovenantGroupId::Genesis(index) => Group::Spawned(index),
    }
}

fn output(id: InteractionId) -> Option<Output> {
    Some(match id {
        InteractionId::CurrentOutput(index) => Output { group: Group::Current, index },
        InteractionId::ObservedOutput { observe, output } => Output { group: Group::Observed(observe), index: output },
        InteractionId::SpawnedOutput { spawn, output } => Output { group: Group::Spawned(spawn), index: output },
        _ => return None,
    })
}

fn interaction(output: Output) -> InteractionId {
    let index = output.index;
    match output.group {
        Group::Current => InteractionId::CurrentOutput(index),
        Group::Observed(observe) => InteractionId::ObservedOutput { observe, output: index },
        Group::Spawned(spawn) => InteractionId::SpawnedOutput { spawn, output: index },
    }
}

impl Reader<'_, '_> {
    fn site(&self, cursor: &SourceNodeCursor, edge: ChildEdge) -> Option<NodeId> {
        self.model.resolution.nodes().find(&cursor.child(edge).address)
    }

    fn static_actor(&self, actor: ResolvedName) -> Option<StaticActorId> {
        match actor {
            ResolvedName::Declaration(id) if id.kind() == SymbolKind::Actor => Some(StaticActorId::InApp(id)),
            ResolvedName::AppMember(member) => Some(StaticActorId::Linked(LinkedActorId::from_member(member, self.model.resolution))),
            _ => None,
        }
    }

    fn actor_site(&self, site: NodeId) -> RouteActor {
        let bindings = self.model.resolution.bindings(self.entry.id.actor);
        let binding = bindings.sites.get(&site);
        match binding {
            Some(Binding::Source(actor)) => self.static_actor(*actor).map_or(Actor::Other, Actor::Static),
            Some(Binding::EnumVariant { actor, .. }) => Actor::Static(StaticActorId::InApp(*actor)),
            Some(Binding::Local(local)) => Actor::Local(*local),
            _ => match bindings.route_actor_references.get(&site).and_then(Option::as_ref) {
                Some(ClauseReference::StateField { index: Some(index), .. }) => Actor::Field(*index),
                Some(ClauseReference::BareStateField { index, .. }) if matches!(binding, Some(Binding::ActorField)) => {
                    Actor::Field(*index)
                }
                _ => Actor::Other,
            },
        }
    }

    fn clause_expression(&self, output: Output) -> Option<&str> {
        match output.group {
            Group::Current => None,
            Group::Observed(index) => Some(&self.source.observes.get(index)?.outputs.get(output.index)?.actor),
            Group::Spawned(index) => Some(&self.source.spawns.get(index)?.outputs.get(output.index)?.actor),
        }
    }

    fn bound(&self, bound: &CardinalityBound) -> Option<i64> {
        match bound {
            CardinalityBound::Literal(value) => Some(*value),
            CardinalityBound::Const(name) => self
                .constants
                .get_or_init(|| ConstResolver::from_resolved(self.model.resolution, &self.model.types.display_names))
                .resolve_int(name)
                .ok(),
        }
    }

    fn selector_declaration(&self, local: &LocalId) -> Option<(DeclId, Option<DeclId>)> {
        let id = self.entry.id;
        let bindings = self.model.resolution.bindings(id.actor);
        if let Some((&(_, index), _)) = bindings.parameter_ids.iter().find(|&(_, bound)| bound == local) {
            let ty = self.model.types.entry_params.get(&(id.actor, id.index, index))?;
            let ResolvedTypeBase::ActorEnum(enumeration) = ty.base else { return None };
            return Some((enumeration, None));
        }
        let nodes = self.model.resolution.nodes();
        let mut address = bindings.sites.iter().find_map(|(site, binding)| {
            let node = nodes.node(*site);
            (matches!(binding, Binding::Local(bound) if bound == local)
                && node.address.children.last() == Some(&ChildEdge::BindingName))
            .then(|| node.address.clone())
        })?;
        address.children.pop();
        let cursor = SourceNodeCursor { address };
        let ty = self.site(&cursor, ChildEdge::TypeUse)?;
        let enumeration = match bindings.sites.get(&ty)? {
            Binding::Source(ResolvedName::Declaration(id)) => *id,
            Binding::Source(ResolvedName::AppMember(member)) => member.actor,
            _ => return None,
        };
        let initializer = self.site(&cursor, ChildEdge::Expression).and_then(|site| match bindings.sites.get(&site) {
            Some(Binding::EnumVariant { actor, .. }) => Some(*actor),
            _ => None,
        });
        Some((enumeration, initializer))
    }
}

impl<'i> Source for Reader<'_, 'i> {
    type Statement = AuthoredEntryStatement<'i>;
    type Route = AuthoredEntryRoute<'i>;
    type Cursor = SourceNodeCursor;
    type Actor = StaticActorId;
    type Local = LocalId;
    type Site = NodeId;
    type ActorType = ClauseActorTypeRef;

    fn same_actor(&self, left: &Self::Actor, right: &Self::Actor) -> bool {
        left == right
    }

    fn same_local(&self, left: &Self::Local, right: &Self::Local) -> bool {
        left == right
    }

    fn same_site(&self, left: &Self::Site, right: &Self::Site) -> bool {
        left == right
    }

    fn same_actor_type(&self, left: &Self::ActorType, right: &Self::ActorType) -> bool {
        left == right
    }

    fn statement<'a>(&self, s: &'a Self::Statement) -> Statement<'a, Self::Statement, Self::Route> {
        match s {
            AuthoredEntryStatement::Block { statements, .. } => Statement::Block(statements),
            AuthoredEntryStatement::If { then_branch, else_branch, .. } => Statement::If(then_branch, else_branch.as_deref()),
            AuthoredEntryStatement::Become { routes, .. } => Statement::Current(routes),
            AuthoredEntryStatement::ForeignBecome { routes, .. } => Statement::Foreign(routes),
            AuthoredEntryStatement::Sil(_) | AuthoredEntryStatement::Serve { .. } | AuthoredEntryStatement::UnsafeBecome { .. } => {
                Statement::Other
            }
        }
    }

    fn child(&self, cursor: &Self::Cursor, child: Child) -> Self::Cursor {
        let edge = match child {
            Child::Statement(index) => ChildEdge::Statement(index),
            Child::Then => ChildEdge::ThenBranch,
            Child::Else => ChildEdge::ElseBranch,
            Child::Route(index) => ChildEdge::Route(index),
        };
        cursor.child(edge)
    }

    fn foreign_binding(&self, cursor: &Self::Cursor) -> Option<Group> {
        let id = self.entry.id;
        let bindings = self.model.resolution.bindings(id.actor);
        let site = self.site(cursor, ChildEdge::ForeignGroup)?;
        let Binding::Local(local) = bindings.sites.get(&site)? else { return None };
        bindings
            .entry_observes
            .iter()
            .find_map(|(&(entry, observe), binding)| (entry == id.index && binding == local).then_some(Group::Observed(observe)))
            .or_else(|| {
                bindings
                    .entry_spawns
                    .iter()
                    .find_map(|(&(entry, spawn), binding)| (entry == id.index && binding == local).then_some(Group::Spawned(spawn)))
            })
    }

    fn selected_group(&self, cursor: &Self::Cursor) -> Option<Group> {
        Some(group(self.entry.foreign_group(self.site(cursor, ChildEdge::ForeignGroup)?)?))
    }

    fn group_name(&self, group: Group) -> Option<&[u8]> {
        match group {
            Group::Current => None,
            Group::Observed(index) => Some(self.source.observes.get(index)?.name.as_bytes()),
            Group::Spawned(index) => Some(self.source.spawns.get(index)?.name.as_bytes()),
        }
    }

    fn route_id(&self, route: &Self::Route) -> usize {
        route.id.0
    }

    fn output_name<'a>(&self, route: &'a Self::Route) -> Option<&'a [u8]> {
        let [name] = route.output.segments.as_slice() else { return None };
        Some(name.as_bytes())
    }

    fn output_binding(&self, cursor: &Self::Cursor) -> Option<OutputBinding> {
        let id = self.entry.id;
        let bindings = self.model.resolution.bindings(id.actor);
        match bindings.sites.get(&self.site(cursor, ChildEdge::RouteOutput)?)? {
            Binding::Local(local) => bindings
                .entry_emits
                .iter()
                .find_map(|(&(entry, emit), binding)| (entry == id.index && binding == local).then_some(OutputBinding::Current(emit))),
            Binding::ClauseMember => Some(OutputBinding::Foreign),
            _ => None,
        }
    }

    fn output_count(&self, group: Group) -> usize {
        match group {
            Group::Current => match &self.source.emits {
                EmitSpec::Outputs(outputs) => outputs.len(),
                _ => 0,
            },
            Group::Observed(index) => self.source.observes.get(index).map_or(0, |decl| decl.outputs.len()),
            Group::Spawned(index) => self.source.spawns.get(index).map_or(0, |decl| decl.outputs.len()),
        }
    }

    fn declaration(&self, output: Output) -> Option<Declared<'_>> {
        let index = output.index;
        let (name, cardinality) = match output.group {
            Group::Current => {
                let EmitSpec::Outputs(outputs) = &self.source.emits else { return None };
                let decl = outputs.get(index)?;
                (&decl.name, &decl.cardinality)
            }
            Group::Observed(group) => {
                let decl = self.source.observes.get(group)?.outputs.get(index)?;
                (&decl.name, &decl.cardinality)
            }
            Group::Spawned(group) => {
                let decl = self.source.spawns.get(group)?.outputs.get(index)?;
                (&decl.name, &decl.cardinality)
            }
        };
        let cardinality = match cardinality {
            AuthoredCardinality::One => Cardinality::One,
            AuthoredCardinality::Range { minimum, maximum } => Cardinality::Range(self.bound(minimum)?, self.bound(maximum)?),
        };
        Some(Declared { name: name.as_bytes(), cardinality })
    }

    fn selected(&self, route: &Self::Route) -> Option<Selected<'_>> {
        let (group_id, id) = self.entry.route_output(route.id)?;
        let covenant = self.entry.group(group_id)?;
        let interaction = covenant.outputs().iter().find(|item| item.id() == id)?;
        let (name, group_name) = match interaction.source() {
            InteractionSource::CurrentOutput(decl) => (&decl.name, None),
            InteractionSource::ObserveOutput(decl) => (&decl.name, Some(covenant.observe()?.name.as_bytes())),
            InteractionSource::SpawnOutput(decl) => (&decl.name, Some(covenant.spawn()?.name.as_bytes())),
            _ => return None,
        };
        let cardinality = match interaction.cardinality().range_bounds() {
            Some((minimum, maximum)) => Cardinality::Range(minimum, maximum),
            None => Cardinality::One,
        };
        let location = match interaction.location() {
            InteractionLocation::FromStart(index) => Location::FromStart(index),
            InteractionLocation::FromEnd(index) => Location::FromEnd(index),
            InteractionLocation::Range { start, singleton_count } => Location::Range { start, singleton_count },
        };
        Some(Selected {
            group: group(covenant.id()),
            group_name,
            output: output(id)?,
            handle: interaction.handle().as_bytes(),
            declaration: Declared { name: name.as_bytes(), cardinality },
            location,
        })
    }

    fn authored(&self, cursor: &Self::Cursor, route: &Self::Route) -> Option<RouteSuccessor> {
        let actor_site = self.site(cursor, ChildEdge::RouteActor)?;
        Some(match &route.successor {
            AuthoredSuccessor::SelfRef { .. } => Successor::ExactSelf,
            AuthoredSuccessor::Constructed { state, many, .. } => {
                let state_site = if state.is_some() { Some(self.site(cursor, ChildEdge::RouteState)?) } else { None };
                Successor::Constructed(Constructed { actor: self.actor_site(actor_site), actor_site, state_site, many: *many })
            }
        })
    }

    fn resolved(&self, route: &Self::Route) -> Option<Resolved<'_, StaticActorId, LocalId, NodeId>> {
        let resolved = self.entry.route(route.id)?;
        let successor = match &resolved.successor {
            ResolvedSuccessor::ExactSelf => Successor::ExactSelf,
            ResolvedSuccessor::Constructed { arity, bound: Some(bound), .. } => {
                let actor = match bound.actor_target {
                    BoundRouteActor::Fixed(id) => Actor::Static(StaticActorId::InApp(id)),
                    BoundRouteActor::Linked(member) => Actor::Static(self.static_actor(ResolvedName::AppMember(member))?),
                    BoundRouteActor::Local(local) => Actor::Local(local),
                    _ => Actor::Other,
                };
                Successor::Constructed(Constructed {
                    actor,
                    actor_site: bound.actor_site,
                    state_site: bound.state_site,
                    many: *arity == RouteArity::Many,
                })
            }
            _ => return None,
        };
        Some(Resolved { id: resolved.id.0, output: resolved.output.as_bytes(), successor })
    }

    fn owner(&self) -> StaticActorId {
        StaticActorId::InApp(self.entry.id.actor)
    }

    fn selector_source(&self, local: &LocalId) -> Option<SelectorSource<'_, StaticActorId>> {
        let bindings = self.model.resolution.bindings(self.entry.id.actor);
        let (enumeration, initializer) = self.selector_declaration(local)?;
        let variants = self.model.types.enum_variants.get(&enumeration)?;
        let initializer = match initializer {
            Some(actor) => Some(variants.iter().position(|variant| *variant == actor)?),
            None => None,
        };
        let assigned = bindings.sites.iter().any(|(site, binding)| {
            matches!(binding, Binding::Local(bound) if bound == local)
                && self.model.resolution.nodes().node(*site).reference_role == Some(ReferenceRole::AssignmentTarget)
        });
        Some(SelectorSource {
            name: bindings.local_names.get(local)?.as_bytes(),
            enumeration: self.model.types.display_names.get(&enumeration)?.as_bytes(),
            variants: variants.iter().copied().map(StaticActorId::InApp).collect(),
            initializer,
            assigned,
        })
    }

    fn selector(&self, local: &LocalId) -> Option<Selector<'_, StaticActorId, LocalId>> {
        let selector = self.entry.selector_for_local(*local)?;
        let witness = self.model.witness_plan_by_id(self.entry.id).ok()?.selectors.iter().find(|item| item.binding == *local)?;
        let family = self.model.route_family(&witness.family_id)?;
        Some(Selector {
            local: selector.binding?,
            name: selector.name.as_bytes(),
            enumeration: selector.actor_enum.as_bytes(),
            variants: selector.variant_actor_ids().ok()?.to_vec(),
            fixed_index: selector.fixed_index,
            family: family.actor_ids.iter().copied().map(StaticActorId::InApp).collect(),
            table: family.table_actor_ids.iter().copied().map(StaticActorId::InApp).collect(),
        })
    }

    fn clause_actor(&self, output: Output) -> Option<RouteActor> {
        let site = interaction(output).actor_target_site(self.entry.id, self.model.resolution).ok()?;
        let bindings = self.model.resolution.bindings(self.entry.id.actor);
        match (bindings.actor_targets.get(&site), bindings.local_actor_targets.get(&site)) {
            (Some(actor), None) => Some(Actor::Static(self.static_actor(*actor)?)),
            (None, Some(ActorSourceBinding::Local(local))) => Some(Actor::Local(*local)),
            (None, Some(ActorSourceBinding::StateField(index))) => Some(Actor::Field(*index)),
            _ => None,
        }
    }

    fn open_binding(&self, output: Output) -> Option<&[u8]> {
        let Group::Observed(index) = output.group else { return None };
        let observe = self.source.observes.get(index)?;
        let decl = observe.outputs.get(output.index)?;
        observed_is_dynamic_binding(self.entry.id, observe, decl, self.model).ok()?.then_some(decl.actor.as_bytes())
    }

    fn actor_type(&self, output: Output) -> Option<ClauseActorTypeRef> {
        let id = self.entry.id;
        let actor = self.model.actor_by_decl(id.actor).ok()?;
        clause_actor_type_ref(id, interaction(output), self.clause_expression(output)?, actor, self.source, self.model).ok()?
    }

    fn selected_template(&self, output: Output) -> Option<RouteTemplate<'_>> {
        let outputs = self.model.entry_output_plan_by_id(self.entry.id).ok()?;
        let id = interaction(output);
        match output.group {
            Group::Current => None,
            Group::Observed(index) => {
                let witness = outputs.observed_witness(id).ok()?;
                Some(match &witness.template_source {
                    ObservedTemplateSource::FixedInApp(actor) => Template::Static(StaticActorId::InApp(*actor)),
                    ObservedTemplateSource::FixedLinked(actor) => Template::Static(StaticActorId::Linked(actor.clone())),
                    ObservedTemplateSource::DynamicBinding => {
                        let group = self.entry.group(CovenantGroupId::Existing(index))?;
                        let interaction = group.outputs().iter().find(|item| item.id() == id)?;
                        let InteractionSource::ObserveOutput(decl) = interaction.source() else { return None };
                        Template::Binding(decl.actor.as_bytes())
                    }
                    ObservedTemplateSource::ActorTypeValue => Template::ActorType(witness.source.clone()?),
                    ObservedTemplateSource::Witness => return None,
                })
            }
            Group::Spawned(_) => match outputs.spawned_actor(id).ok()? {
                Some(actor) => Some(Template::Static(actor.clone())),
                None => {
                    let witness = self.model.witness_plan_by_id(self.entry.id).ok()?.spawn_output(id).ok()?;
                    Some(Template::ActorType(witness.source.clone()?))
                }
            },
        }
    }
}

pub(super) fn entry(model: &AppCompilationContext<'_>, entry: &EntryModel<'_>) -> Result<bool> {
    let id = entry.id;
    let Some(source) = model.actor_by_decl(id.actor)?.entries.get(id.index) else { return Ok(false) };
    let root = SourceNodeCursor::new(id.actor, RootSlot::Entry(id.index)).child(ChildEdge::Body);
    let reader = Reader { model, entry, source, constants: OnceCell::new() };
    Ok(destinations::check(&reader, &root, model.resolution.entry_body(id)?))
}
