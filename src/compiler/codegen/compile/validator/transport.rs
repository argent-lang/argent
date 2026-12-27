//! Read the app's physical layouts and the same recipe and prelude facts
//! consumed by the ordered retained-Sil checks.

use std::collections::BTreeMap;

use argent_validator::check::transport::{self, Actor, App, Destinations, Entry, PhysicalField, Role, Route};

use crate::compiler::codegen::sil::hidden_template_name;
use crate::compiler::model::{
    AppCompilationContext, BoundRouteActor, EntryModel, GeneratedFieldId, PhysicalFieldId, ResolvedSuccessor, StaticActorId,
};
use crate::compiler::syntax::AuthoredEntryRoute;
use crate::compiler::syntax::node::{DeclId, EntryId};
use crate::error::{ArgentError, Result};

use super::{Reader, diagnostic, prelude::templates, transition};

type Actors = BTreeMap<DeclId, usize>;

pub(super) fn check(model: &AppCompilationContext<'_>) -> Result<()> {
    let facts = read(model)?;
    transport::check(&facts.app, &facts.entries).map_err(|failure| {
        let id = facts.ids[failure.entry];
        diagnostic(
            model,
            argent_validator::check::Error::Entry(id.actor, id.index, "current route does not preserve destination routing fields"),
        )
    })
}

pub(super) struct Facts {
    pub(super) app: App,
    pub(super) ids: Vec<EntryId>,
    pub(super) entries: Vec<Entry>,
}

pub(super) fn read(model: &AppCompilationContext<'_>) -> Result<Facts> {
    let indices = model.app_actors.iter_with_ids().enumerate().map(|(i, (id, _))| (id, i)).collect();
    let actors = model.app_actors.iter_with_ids().map(|(id, name)| actor(model, &indices, id, name)).collect::<Result<Vec<_>>>()?;
    let families = templates::families(model)?;
    let app = App { name: model.app_name.as_bytes().to_vec(), families, actors };

    let mut ids = Vec::new();
    let mut entries = Vec::new();
    for (_, entry) in model.entries_in_app_order() {
        ids.push(entry.id);
        entries.push(read_entry(model, &indices, entry)?);
    }
    Ok(Facts { app, ids, entries })
}

fn actor_index(indices: &Actors, actor: &StaticActorId) -> Result<usize> {
    let StaticActorId::InApp(id) = actor else {
        return Err(ArgentError::new("typed current-covenant route references an actor outside the app"));
    };
    indices.get(id).copied().ok_or_else(|| ArgentError::new("unknown actor in physical routing layout"))
}

fn actor(model: &AppCompilationContext<'_>, indices: &Actors, id: DeclId, name: &str) -> Result<Actor> {
    let lower = model.state_lowering_by_id(id)?;
    let fields = lower
        .active()
        .physical()
        .fields()
        .iter()
        .map(|field| {
            let role = match field.id() {
                PhysicalFieldId::Storage(_) => Role::Storage,
                PhysicalFieldId::Generated(id) => match id {
                    GeneratedFieldId::Template(actor) => Role::Template(actor_index(indices, actor.identity())?),
                    GeneratedFieldId::RouteFamilyTable { app, family, actors } => Role::Table {
                        app: app.as_bytes().to_vec(),
                        family: family.as_bytes().to_vec(),
                        actors: actors.iter().map(|actor| actor_index(indices, actor.identity())).collect::<Result<_>>()?,
                    },
                    GeneratedFieldId::RouteFamilyDigest { app, family } => {
                        Role::Commitment { app: app.as_bytes().to_vec(), family: family.as_bytes().to_vec() }
                    }
                },
            };
            Ok(PhysicalField { name: field.sil_name().as_bytes().to_vec(), encoding: field.sil_type().as_bytes().to_vec(), role })
        })
        .collect::<Result<_>>()?;
    Ok(Actor { name: name.as_bytes().to_vec(), template: hidden_template_name(name).into_bytes(), fields })
}

fn read_entry(model: &AppCompilationContext<'_>, indices: &Actors, entry: &EntryModel<'_>) -> Result<Entry> {
    let reader = EntryReader { model, indices, entry };
    let routes = transport::authored_routes(&Reader::default(), &reader, model.resolution.entry_body(entry.id)?)?;
    let plan = templates::read(model, entry.id)?;
    Ok(Entry {
        caller: actor_index(indices, &StaticActorId::InApp(entry.id.actor))?,
        openings: plan.openings,
        templates: plan.templates,
        routes,
    })
}

struct EntryReader<'a, 'i> {
    model: &'a AppCompilationContext<'i>,
    indices: &'a Actors,
    entry: &'a EntryModel<'i>,
}

impl<'s> transport::RouteReader<AuthoredEntryRoute<'s>> for EntryReader<'_, '_> {
    type Error = ArgentError;

    fn route(&self, route: &AuthoredEntryRoute<'s>) -> Result<Route> {
        read_route(self.model, self.indices, self.entry, route)
    }
}

fn read_route(
    model: &AppCompilationContext<'_>,
    indices: &Actors,
    entry: &EntryModel<'_>,
    route: &AuthoredEntryRoute<'_>,
) -> Result<Route> {
    let resolved = entry.route(route.id).ok_or_else(|| ArgentError::new("missing resolved current-covenant route"))?;
    let destinations = match &resolved.successor {
        ResolvedSuccessor::ExactSelf => Destinations::Static(actor_index(indices, &StaticActorId::InApp(entry.id.actor))?),
        ResolvedSuccessor::Constructed { bound, .. } => {
            let selector = match bound.map(|bound| bound.actor_target) {
                Some(BoundRouteActor::Local(local)) => entry.selector_for_local(local),
                _ => None,
            };
            if let Some(selector) = selector {
                Destinations::Selector {
                    variants: selector.variant_actor_ids()?.iter().map(|actor| actor_index(indices, actor)).collect::<Result<_>>()?,
                    fixed: selector.fixed_index,
                }
            } else {
                Destinations::Static(actor_index(indices, &model.route_static_target_id(resolved)?)?)
            }
        }
    };
    let facts = transition::facts(model, entry, route).ok_or_else(|| {
        diagnostic(
            model,
            argent_validator::check::Error::Entry(entry.id.actor, entry.id.index, "missing checked current route recipe"),
        )
    })?;
    Ok(Route { destinations, recipe: facts.route })
}
