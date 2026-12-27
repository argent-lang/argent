//! Tie each route consumed by body validation to its authored destination.

use alloc::vec::Vec;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Group {
    Current,
    Observed(usize),
    Spawned(usize),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Output {
    pub group: Group,
    pub index: usize,
}

pub enum Child {
    Statement(usize),
    Then,
    Else,
    Route(usize),
}

pub enum Statement<'a, S, R> {
    Block(&'a [S]),
    If(&'a S, Option<&'a S>),
    Current(&'a [R]),
    Foreign(&'a [R]),
    Other,
}

pub enum OutputBinding {
    Current(usize),
    Foreign,
}

pub enum Actor<A, L> {
    Static(A),
    Local(L),
    Field(usize),
    Other,
}

pub struct Constructed<A, L, N> {
    pub actor: Actor<A, L>,
    pub actor_site: N,
    pub state_site: Option<N>,
    pub many: bool,
}

pub enum Successor<A, L, N> {
    ExactSelf,
    Constructed(Constructed<A, L, N>),
}

pub struct Declared<'a> {
    pub name: &'a [u8],
    pub cardinality: Cardinality,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Cardinality {
    One,
    Range(i64, i64),
}

#[derive(PartialEq, Eq)]
pub enum Location {
    FromStart(usize),
    FromEnd(usize),
    Range { start: usize, singleton_count: usize },
}

pub struct Selected<'a> {
    pub group: Group,
    pub group_name: Option<&'a [u8]>,
    pub output: Output,
    pub handle: &'a [u8],
    pub declaration: Declared<'a>,
    pub location: Location,
}

pub enum Template<'a, A, T> {
    Static(A),
    Binding(&'a [u8]),
    ActorType(T),
}

pub struct Resolved<'a, A, L, N> {
    pub id: usize,
    pub output: &'a [u8],
    pub successor: Successor<A, L, N>,
}

pub struct SelectorSource<'a, A> {
    pub name: &'a [u8],
    pub enumeration: &'a [u8],
    pub variants: Vec<A>,
    pub initializer: Option<usize>,
    pub assigned: bool,
}

pub struct Selector<'a, A, L> {
    pub local: L,
    pub name: &'a [u8],
    pub enumeration: &'a [u8],
    pub variants: Vec<A>,
    pub fixed_index: Option<usize>,
    pub family: Vec<A>,
    pub table: Vec<A>,
}

pub trait Source {
    type Statement;
    type Route;
    type Cursor;
    type Actor;
    type Local;
    type Site;
    type ActorType;

    fn same_actor(&self, left: &Self::Actor, right: &Self::Actor) -> bool;
    fn same_local(&self, left: &Self::Local, right: &Self::Local) -> bool;
    fn same_site(&self, left: &Self::Site, right: &Self::Site) -> bool;
    fn same_actor_type(&self, left: &Self::ActorType, right: &Self::ActorType) -> bool;
    fn statement<'a>(&self, s: &'a Self::Statement) -> Statement<'a, Self::Statement, Self::Route>;
    fn child(&self, cursor: &Self::Cursor, child: Child) -> Self::Cursor;
    fn foreign_binding(&self, cursor: &Self::Cursor) -> Option<Group>;
    fn selected_group(&self, cursor: &Self::Cursor) -> Option<Group>;
    fn group_name(&self, group: Group) -> Option<&[u8]>;
    fn route_id(&self, route: &Self::Route) -> usize;
    fn output_name<'a>(&self, route: &'a Self::Route) -> Option<&'a [u8]>;
    fn output_binding(&self, cursor: &Self::Cursor) -> Option<OutputBinding>;
    fn output_count(&self, group: Group) -> usize;
    fn declaration(&self, output: Output) -> Option<Declared<'_>>;
    fn selected(&self, route: &Self::Route) -> Option<Selected<'_>>;
    fn authored(&self, cursor: &Self::Cursor, route: &Self::Route) -> Option<Successor<Self::Actor, Self::Local, Self::Site>>;
    fn resolved(&self, route: &Self::Route) -> Option<Resolved<'_, Self::Actor, Self::Local, Self::Site>>;
    fn owner(&self) -> Self::Actor;
    fn selector_source(&self, local: &Self::Local) -> Option<SelectorSource<'_, Self::Actor>>;
    fn selector(&self, local: &Self::Local) -> Option<Selector<'_, Self::Actor, Self::Local>>;
    fn clause_actor(&self, output: Output) -> Option<Actor<Self::Actor, Self::Local>>;
    fn open_binding(&self, output: Output) -> Option<&[u8]>;
    fn actor_type(&self, output: Output) -> Option<Self::ActorType>;
    fn selected_template(&self, output: Output) -> Option<Template<'_, Self::Actor, Self::ActorType>>;
}

/// Check the supplied authored statement sequence before using the route model.
pub fn check<A: Source>(a: &A, root: &A::Cursor, body: &[A::Statement]) -> bool {
    let mut index = 0;
    while index < body.len() {
        if !statement(a, &a.child(root, Child::Statement(index)), &body[index]) {
            return false;
        }
        index += 1;
    }
    true
}

fn statement<A: Source>(a: &A, cursor: &A::Cursor, stmt: &A::Statement) -> bool {
    match a.statement(stmt) {
        Statement::Block(body) => check(a, cursor, body),
        Statement::If(then_branch, else_branch) => {
            if !statement(a, &a.child(cursor, Child::Then), then_branch) {
                return false;
            }
            match else_branch {
                Some(other) => statement(a, &a.child(cursor, Child::Else), other),
                None => true,
            }
        }
        Statement::Current(routes) => route_list(a, cursor, Group::Current, routes),
        Statement::Foreign(routes) => {
            let Some(group) = a.foreign_binding(cursor) else { return false };
            let Some(selected) = a.selected_group(cursor) else { return false };
            if group == Group::Current || selected != group {
                return false;
            }
            route_list(a, cursor, group, routes)
        }
        Statement::Other => true,
    }
}

fn route_list<A: Source>(a: &A, cursor: &A::Cursor, group: Group, routes: &[A::Route]) -> bool {
    let mut index = 0;
    while index < routes.len() {
        if !route(a, &a.child(cursor, Child::Route(index)), group, &routes[index]) {
            return false;
        }
        index += 1;
    }
    true
}

fn output<A: Source>(a: &A, cursor: &A::Cursor, group: Group, name: &[u8]) -> Option<Output> {
    match (group, a.output_binding(cursor)) {
        (Group::Current, Some(OutputBinding::Current(index))) => Some(Output { group, index }),
        (Group::Observed(_) | Group::Spawned(_), Some(OutputBinding::Foreign)) => {
            let count = a.output_count(group);
            let mut index = 0;
            while index < count {
                let candidate = Output { group, index };
                let Some(declaration) = a.declaration(candidate) else { return None };
                if declaration.name == name {
                    return Some(candidate);
                }
                index += 1;
            }
            None
        }
        _ => None,
    }
}

fn same_actor<A: Source>(a: &A, authored: &Actor<A::Actor, A::Local>, resolved: &Actor<A::Actor, A::Local>) -> bool {
    match (authored, resolved) {
        (Actor::Static(first), Actor::Static(second)) => a.same_actor(first, second),
        (Actor::Local(first), Actor::Local(second)) => a.same_local(first, second),
        (Actor::Field(first), Actor::Field(second)) => first == second,
        _ => false,
    }
}

fn same_state_site<A: Source>(a: &A, left: &Option<A::Site>, right: &Option<A::Site>) -> bool {
    match (left, right) {
        (None, None) => true,
        (Some(left), Some(right)) => a.same_site(left, right),
        _ => false,
    }
}

fn same_name(left: Option<&[u8]>, right: Option<&[u8]>) -> bool {
    match (left, right) {
        (None, None) => true,
        (Some(left), Some(right)) => left == right,
        _ => false,
    }
}

fn contains_actor<A: Source>(a: &A, variants: &[A::Actor], actor: &A::Actor) -> bool {
    let mut index = 0;
    while index < variants.len() {
        if a.same_actor(&variants[index], actor) {
            return true;
        }
        index += 1;
    }
    false
}

fn fixed_index(initializer: Option<usize>, assigned: bool, selected: Option<usize>) -> bool {
    match (initializer, selected) {
        (None, None) => true,
        (Some(_), None) => assigned,
        (Some(expected), Some(actual)) => !assigned && expected == actual,
        (None, Some(_)) => false,
    }
}

fn selector<A: Source>(a: &A, local: &A::Local) -> bool {
    let Some(source) = a.selector_source(local) else { return false };
    let Some(selected) = a.selector(local) else { return false };
    if !a.same_local(&selected.local, local)
        || source.name != selected.name
        || source.enumeration != selected.enumeration
        || !contains_actor(a, &selected.family, &a.owner())
        || !fixed_index(source.initializer, source.assigned, selected.fixed_index)
    {
        return false;
    }
    source.variants.len() == selected.variants.len()
        && matches_prefix(a, &source.variants, &selected.variants)
        && matches_prefix(a, &source.variants, &selected.table)
}

fn matches_prefix<A: Source>(a: &A, variants: &[A::Actor], table: &[A::Actor]) -> bool {
    if variants.len() > table.len() {
        return false;
    }
    let mut index = 0;
    while index < variants.len() {
        if !a.same_actor(&variants[index], &table[index]) {
            return false;
        }
        index += 1;
    }
    true
}

fn location<A: Source>(a: &A, output: Output) -> Option<Location> {
    let count = a.output_count(output.group);
    let mut index = 0;
    while index < count {
        let Some(decl) = a.declaration(Output { group: output.group, index }) else { return None };
        if matches!(decl.cardinality, Cardinality::Range(_, _)) {
            return Some(if output.index < index {
                Location::FromStart(output.index)
            } else if output.index == index {
                Location::Range { start: index, singleton_count: count - 1 }
            } else {
                Location::FromEnd(count - output.index)
            });
        }
        index += 1;
    }
    Some(Location::FromStart(output.index))
}

fn current<A: Source>(a: &A, route: &A::Route, name: &[u8], source: Successor<A::Actor, A::Local, A::Site>) -> bool {
    let Some(resolved) = a.resolved(route) else { return false };
    if resolved.id != a.route_id(route) || resolved.output != name {
        return false;
    }
    let (source, actual) = match (source, resolved.successor) {
        (Successor::ExactSelf, Successor::ExactSelf) => return true,
        (Successor::Constructed(source), Successor::Constructed(actual)) => (source, actual),
        _ => return false,
    };
    if !a.same_site(&source.actor_site, &actual.actor_site)
        || !same_state_site(a, &source.state_site, &actual.state_site)
        || source.many != actual.many
        || !same_actor(a, &source.actor, &actual.actor)
    {
        return false;
    }
    match &actual.actor {
        Actor::Static(_) => true,
        Actor::Local(local) => !source.many && selector(a, local),
        _ => false,
    }
}

fn foreign<A: Source>(a: &A, output: Output, source: &Actor<A::Actor, A::Local>) -> bool {
    let Some(expected) = a.clause_actor(output) else { return false };
    if !same_actor(a, source, &expected) {
        return false;
    }
    match (expected, a.selected_template(output)) {
        (Actor::Static(expected), Some(Template::Static(selected))) => a.same_actor(&expected, &selected),
        (Actor::Local(_), Some(Template::Binding(selected))) => {
            matches!(output.group, Group::Observed(_)) && same_name(a.open_binding(output), Some(selected))
        }
        (Actor::Local(_) | Actor::Field(_), Some(Template::ActorType(selected))) => {
            if a.open_binding(output).is_some() {
                return false;
            }
            let Some(expected) = a.actor_type(output) else { return false };
            a.same_actor_type(&expected, &selected)
        }
        _ => false,
    }
}

fn route<A: Source>(a: &A, cursor: &A::Cursor, group: Group, route: &A::Route) -> bool {
    let Some(name) = a.output_name(route) else { return false };
    let Some(output) = output(a, cursor, group, name) else { return false };
    if output.index >= a.output_count(group) {
        return false;
    }
    let Some(declared) = a.declaration(output) else { return false };
    let Some(selected) = a.selected(route) else { return false };
    let Some(location) = location(a, output) else { return false };
    if selected.group != group
        || !same_name(selected.group_name, a.group_name(group))
        || selected.output != output
        || selected.handle != name
        || selected.declaration.name != name
        || declared.name != name
        || selected.declaration.cardinality != declared.cardinality
        || selected.location != location
    {
        return false;
    }
    let Some(source) = a.authored(cursor, route) else { return false };
    let ranged = matches!(declared.cardinality, Cardinality::Range(_, _));
    match (group, &source) {
        (Group::Current, Successor::ExactSelf) => !ranged && current(a, route, name, source),
        (_, Successor::Constructed(value)) if value.many != ranged => false,
        (Group::Current, Successor::Constructed(_)) => current(a, route, name, source),
        (_, Successor::Constructed(value)) => foreign(a, output, &value.actor),
        (_, Successor::ExactSelf) => false,
    }
}
