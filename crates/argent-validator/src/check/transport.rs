//! Inductive preservation of the app's routing fields.
//!
//! The input invariant assigns each template field its actor's template,
//! each table its family's ordered templates, and each commitment the hash
//! of that table. The physical schema and artifact checks identify these
//! fields. The prefix check authenticates openings and template slices, and
//! the body check matches each route recipe to its exact retained statements.
//! Given those checks, this relation verifies every typed current-covenant
//! continuation against the destination's own physical layout. Genesis,
//! authorized open-lineage handoffs and launches in other covenants supply
//! their own initial routing invariant.

use crate::ast::{Authored, Source};
use alloc::vec::Vec;

use super::{
    prelude::{Family, Opening, Template},
    transition::{self, FieldValue, Materialized, Name, Ordinal, Output, Proof, Script},
};

mod providers;

pub struct App {
    pub name: Name,
    pub families: Vec<Family>,
    pub actors: Vec<Actor>,
}

pub struct Actor {
    pub name: Name,
    pub template: Name,
    pub fields: Vec<PhysicalField>,
}

pub struct PhysicalField {
    pub name: Name,
    pub encoding: Name,
    pub role: Role,
}

pub enum Role {
    Storage,
    Template(usize),
    Table { app: Name, family: Name, actors: Vec<usize> },
    Commitment { app: Name, family: Name },
}

pub struct Entry {
    pub caller: usize,
    pub openings: Vec<Opening>,
    pub templates: Vec<Template>,
    pub routes: Vec<Route>,
}

pub struct Route {
    pub destinations: Destinations,
    pub recipe: transition::Route,
}

pub enum Destinations {
    Static(usize),
    Selector { variants: Vec<usize>, fixed: Option<usize> },
}

/// Mechanical projection of one authored current-covenant route. It supplies
/// the resolved destination and the recipe also used by the body validator.
pub trait RouteReader<R> {
    type Error;
    fn route(&self, route: &R) -> Result<Route, Self::Error>;
}

/// Enumerate typed current-covenant routes in source order, including both
/// arms of every branch. Authored foreign constraints and dynamic handoffs
/// have their own checks and do not create typed current-covenant routes.
pub fn authored_routes<A: Source, R: RouteReader<A::Route>>(syntax: &A, reader: &R, body: &[A::Auth]) -> Result<Vec<Route>, R::Error> {
    let mut routes = Vec::new();
    match read_block(syntax, reader, body, &mut routes) {
        Ok(()) => Ok(routes),
        Err(error) => Err(error),
    }
}

fn read_block<A: Source, R: RouteReader<A::Route>>(
    syntax: &A,
    reader: &R,
    body: &[A::Auth],
    routes: &mut Vec<Route>,
) -> Result<(), R::Error> {
    let mut i = 0;
    while i < body.len() {
        if let Err(error) = read_statement(syntax, reader, &body[i], routes) {
            return Err(error);
        }
        i += 1;
    }
    Ok(())
}

fn read_statement<A: Source, R: RouteReader<A::Route>>(
    syntax: &A,
    reader: &R,
    statement: &A::Auth,
    routes: &mut Vec<Route>,
) -> Result<(), R::Error> {
    match syntax.authored(statement) {
        Authored::Become(authored) => read_routes(reader, authored, routes),
        Authored::Block(body) => read_block(syntax, reader, body, routes),
        Authored::If(then_branch, else_branch) => {
            if let Err(error) = read_statement(syntax, reader, then_branch, routes) {
                return Err(error);
            }
            match else_branch {
                Some(branch) => read_statement(syntax, reader, branch, routes),
                None => Ok(()),
            }
        }
        Authored::ForeignBecome | Authored::UnsafeBecome | Authored::Serve | Authored::Sil(_) => Ok(()),
    }
}

fn read_routes<R, M: RouteReader<R>>(reader: &M, authored: &[R], routes: &mut Vec<Route>) -> Result<(), M::Error> {
    let mut i = 0;
    while i < authored.len() {
        match reader.route(&authored[i]) {
            Ok(route) => routes.push(route),
            Err(error) => return Err(error),
        }
        i += 1;
    }
    Ok(())
}

#[derive(Debug, PartialEq, Eq)]
pub struct Failure {
    pub entry: usize,
    pub route: usize,
}

/// Each row is one source entry in app order. Its routes are the typed
/// current-covenant routes visited by the ordered body check.
pub fn check(app: &App, entries: &[Entry]) -> Result<(), Failure> {
    let mut e = 0;
    while e < entries.len() {
        if let Some(route) = invalid_route(app, &entries[e]) {
            return Err(Failure { entry: e, route });
        }
        e += 1;
    }
    Ok(())
}

fn invalid_route(app: &App, entry: &Entry) -> Option<usize> {
    let mut r = 0;
    while r < entry.routes.len() {
        if !edge(app, entry, &entry.routes[r]) {
            return Some(r);
        }
        r += 1;
    }
    None
}

/// Preservation for one matched route, including all reachable selector
/// destinations. A ranged route uses the same assignments for every item.
pub fn edge(app: &App, entry: &Entry, route: &Route) -> bool {
    let Some(input) = app.actors.get(entry.caller) else { return false };
    match &route.destinations {
        Destinations::Static(id) => static_route(app, entry, input, *id, &route.recipe),
        Destinations::Selector { variants, fixed } => selector_route(app, entry, input, variants, *fixed, &route.recipe),
    }
}

fn static_route(app: &App, entry: &Entry, input: &Actor, id: usize, route: &transition::Route) -> bool {
    let Some(target) = app.actors.get(id) else { return false };
    match &route.output {
        // The output script, including its initialized state, equals self.
        Output::ExactSelf => id == entry.caller,
        Output::Current(current) => match script_route(route, current) {
            Some(Script::ActiveInput) => id == entry.caller && target.fields.is_empty(),
            Some(Script::Fixed) => target.fields.is_empty(),
            None => {
                let Some(facts) = &current.materialized else { return false };
                facts.selector.is_none()
                    && static_template(app, entry, input, id, &facts.proof)
                    && establishes(app, entry, input, target, facts)
            }
        },
        Output::Foreign(_) => false,
    }
}

fn script_route(route: &transition::Route, current: &transition::CurrentActor) -> Option<Script> {
    let ranged = matches!(route.location, transition::Location::Range(_));
    let has_state = !matches!(route.state, transition::State::Absent);
    transition::current_script(current.empty_self, ranged, has_state, current.fixed.is_some())
}

fn static_template(app: &App, entry: &Entry, input: &Actor, id: usize, proof: &Proof) -> bool {
    match proof {
        Proof::Current => id == entry.caller,
        Proof::Input { template, .. } | Proof::Witness { template, .. } => match template {
            transition::Template::Binding(name) => providers::template(app, entry, input, id, name),
            transition::Template::Expanded { .. } => false,
        },
    }
}

fn selector_route(
    app: &App,
    entry: &Entry,
    input: &Actor,
    variants: &[usize],
    fixed: Option<usize>,
    route: &transition::Route,
) -> bool {
    let Output::Current(current) = &route.output else { return false };
    if script_route(route, current).is_some() {
        return false;
    }
    let Some(facts) = &current.materialized else { return false };
    let Some(selector) = &facts.selector else { return false };
    let Proof::Witness { template: transition::Template::Binding(name), .. } = &facts.proof else { return false };
    if !same(name, &selector.template) || selector.variants < 0 || selector.variants as u64 != variants.len() as u64 {
        return false;
    }
    let Some(family) = providers::available_table(app, entry, input, &selector.table) else { return false };
    if variants.len() < 2 || !providers::slot_prefix(app, variants, family) {
        return false;
    }
    match (fixed, &selector.value) {
        (Some(i), Ordinal::Fixed(n)) if *n >= 0 && *n as u64 == i as u64 && i < variants.len() => {
            establishes_for(app, entry, input, variants[i], facts)
        }
        (None, Ordinal::Binding(_)) => all_variants(app, entry, input, variants, facts),
        _ => false,
    }
}

fn all_variants(app: &App, entry: &Entry, input: &Actor, variants: &[usize], facts: &Materialized) -> bool {
    let mut i = 0;
    while i < variants.len() {
        if !establishes_for(app, entry, input, variants[i], facts) {
            return false;
        }
        i += 1;
    }
    true
}

fn establishes_for(app: &App, entry: &Entry, input: &Actor, id: usize, facts: &Materialized) -> bool {
    let Some(target) = app.actors.get(id) else { return false };
    establishes(app, entry, input, target, facts)
}

fn establishes(app: &App, entry: &Entry, input: &Actor, target: &Actor, facts: &Materialized) -> bool {
    let layout = &facts.layout;
    if target.fields.len() != layout.fields.len() {
        return false;
    }
    let wrapped = !layout.source_storage_identity || !layout.storage_physical_identity || !same(&layout.ty, &facts.source_type);
    let mut i = 0;
    while i < target.fields.len() {
        let field = &target.fields[i];
        let assignment = &layout.fields[i];
        if !establishes_field(app, entry, input, field, assignment, wrapped) {
            return false;
        }
        i += 1;
    }
    true
}

fn establishes_field(
    app: &App,
    entry: &Entry,
    input: &Actor,
    field: &PhysicalField,
    assignment: &transition::Field,
    wrapped: bool,
) -> bool {
    same(&field.name, &assignment.name)
        && (matches!(field.role, Role::Storage) || (wrapped && assigned(app, entry, input, field, &assignment.value)))
}

fn assigned(app: &App, entry: &Entry, input: &Actor, field: &PhysicalField, value: &FieldValue) -> bool {
    match &field.role {
        Role::Storage => true,
        Role::Template(id) => match value {
            FieldValue::Generated(name) => same(&field.name, name) && providers::template(app, entry, input, *id, name),
            _ => false,
        },
        Role::Table { app: owner, family, actors } => {
            let Some(expected) = providers::family(app, owner, family) else { return false };
            if !same(&field.name, &expected.table.name) || !providers::table_order(app, actors, expected) {
                return false;
            }
            match value {
                FieldValue::Generated(name) => providers::table(app, entry, input, expected, name),
                FieldValue::TemplateTable { ty, templates } => {
                    same(ty, &field.encoding) && providers::ordered_templates(app, entry, input, expected, templates)
                }
                _ => false,
            }
        }
        Role::Commitment { app: owner, family } => {
            let Some(expected) = providers::family(app, owner, family) else { return false };
            if !same(&field.name, &expected.commitment.name) {
                return false;
            }
            match value {
                FieldValue::Generated(name) => providers::commitment(app, input, expected, name),
                FieldValue::DigestTable(name) => providers::table(app, entry, input, expected, name),
                FieldValue::DigestTemplates(templates) => providers::ordered_templates(app, entry, input, expected, templates),
                _ => false,
            }
        }
    }
}

fn same(left: &[u8], right: &[u8]) -> bool {
    left == right
}
