use alloc::vec::Vec;

use super::{
    LocalType, RouteActor, RouteName, Syntax, constant, digest, local, parameter, slice, state_field, unchanged, unique_local,
};
use crate::ast::{named, unary};

pub(super) const HASH_WIDTH: usize = 32;
const SCRIPT_WIDTH: usize = 37;
const LENGTH_WIDTH: usize = 4;

pub struct Alias {
    pub local: Vec<u8>,
    pub constant: Vec<u8>,
    pub value: Option<Vec<u8>>,
}

pub struct Family {
    pub id: Vec<u8>,
    pub state: Vec<u8>,
    pub table: RouteName,
    pub commitment: RouteName,
    pub members: Vec<RouteActor>,
    /// Ordered template actors, one per 32-byte slot.
    pub slots: Vec<Vec<u8>>,
}

pub struct Opening {
    pub family: Vec<u8>,
    pub width: usize,
}

pub struct Slot {
    pub family: Vec<u8>,
    pub offset: usize,
}

pub struct Template {
    pub actor: Vec<u8>,
    pub witness_actor: Vec<u8>,
    pub local: Vec<u8>,
    pub slot: Option<Slot>,
}

pub struct Target {
    pub actor: Vec<u8>,
    pub linked: bool,
    pub current: bool,
    pub read: bool,
    pub write: bool,
    /// Openings listed on the route transition to this target, if present.
    pub transition: Option<Vec<Vec<u8>>>,
}

pub struct Imported {
    pub actor: Vec<u8>,
    pub alias: Alias,
}

pub struct TemplatePlan {
    pub owner_state: Vec<u8>,
    pub targets: Vec<Target>,
    pub openings: Vec<Opening>,
    pub templates: Vec<Template>,
    pub imported: Vec<Imported>,
    pub fixed: Vec<Alias>,
    pub current_lengths: [Alias; 2],
}

/// Match the entire template segment, starting just after dispatch.
pub fn templates<A: Syntax>(
    a: &A,
    contract: &A::Contract,
    func: &A::Func,
    start: usize,
    families: &[Family],
    plan: &TemplatePlan,
) -> Option<usize> {
    let Some(at) = template_bindings(a, contract, func, start, families, plan) else { return None };
    local_aliases(a, contract, func, at, plan)
}

/// Consume imported templates, route openings and table slices.
pub(in crate::check) fn template_bindings<A: Syntax>(
    a: &A,
    contract: &A::Contract,
    func: &A::Func,
    start: usize,
    families: &[Family],
    plan: &TemplatePlan,
) -> Option<usize> {
    if start > a.body(func).len() || !covers_targets(plan) {
        return None;
    }
    let Some(at) = imports(a, contract, func, start, &plan.imported) else { return None };
    let Some(at) = openings(a, contract, func, at, families, plan) else { return None };
    slices(a, contract, func, at, families, plan)
}

/// Check constant providers and exclusivity for the current covenant's locals.
pub(in crate::check) fn local_aliases<A: Syntax>(
    a: &A,
    contract: &A::Contract,
    func: &A::Func,
    at: usize,
    plan: &TemplatePlan,
) -> Option<usize> {
    let Some(at) = aliases(a, contract, func, at, &plan.fixed, SCRIPT_WIDTH, false) else { return None };
    if reads_current(&plan.targets) { aliases(a, contract, func, at, &plan.current_lengths, LENGTH_WIDTH, true) } else { Some(at) }
}

fn reads_current(targets: &[Target]) -> bool {
    let mut i = 0;
    while i < targets.len() {
        if targets[i].current && targets[i].read {
            return true;
        }
        i += 1;
    }
    false
}

fn covers_targets(plan: &TemplatePlan) -> bool {
    let mut i = 0;
    let mut linked = 0;
    while i < plan.targets.len() {
        let target = &plan.targets[i];
        let Some(required) = transition(target) else { return false };
        if !unique_template(&plan.templates, &target.actor) || !covers_openings(&plan.openings, required) {
            return false;
        }
        if target.linked {
            if linked >= plan.imported.len() || *plan.imported[linked].actor != *target.actor {
                return false;
            }
            linked += 1;
        }
        i += 1;
    }
    linked == plan.imported.len()
}

fn transition(target: &Target) -> Option<&[Vec<u8>]> {
    if target.write && !target.current && !target.linked {
        match &target.transition {
            Some(opens) => Some(opens),
            None => None,
        }
    } else {
        Some(&[])
    }
}

fn unique_template(templates: &[Template], actor: &[u8]) -> bool {
    let mut seen = false;
    let mut i = 0;
    while i < templates.len() {
        if &*templates[i].actor == actor {
            if seen {
                return false;
            }
            seen = true;
        }
        i += 1;
    }
    seen
}

fn covers_openings(openings: &[Opening], required: &[Vec<u8>]) -> bool {
    let mut i = 0;
    while i < required.len() {
        if !has_opening(openings, &required[i]) {
            return false;
        }
        i += 1;
    }
    true
}

fn has_opening(openings: &[Opening], family: &[u8]) -> bool {
    let mut i = 0;
    while i < openings.len() {
        if &*openings[i].family == family {
            return true;
        }
        i += 1;
    }
    false
}

fn target_linked(targets: &[Target], actor: &[u8]) -> Option<bool> {
    let mut i = 0;
    while i < targets.len() {
        if &*targets[i].actor == actor {
            return Some(targets[i].linked);
        }
        i += 1;
    }
    None
}

pub(super) fn has_key(names: &[Vec<u8>], name: &[u8]) -> bool {
    let mut i = 0;
    while i < names.len() {
        if &*names[i] == name {
            return true;
        }
        i += 1;
    }
    false
}

fn required_opening(targets: &[Target], family: &[u8]) -> bool {
    let mut i = 0;
    while i < targets.len() {
        let Some(required) = transition(&targets[i]) else { return false };
        if has_key(required, family) {
            return true;
        }
        i += 1;
    }
    false
}

pub(super) fn family_index(families: &[Family], id: &[u8]) -> Option<usize> {
    let mut i = 0;
    while i < families.len() {
        if &*families[i].id == id {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn opening<A: Syntax>(a: &A, contract: &A::Contract, func: &A::Func, at: usize, family: &Family, width: usize) -> bool {
    let table = &*family.table.name;
    let commitment = &*family.commitment.name;
    let body = a.body(func);
    let Some(expected) = table_width(family) else { return false };
    expected == width
        && parameter(a, func, table, Some(width))
        && parameter(a, func, commitment, None)
        && state_field(a, contract, table, None)
        && state_field(a, contract, commitment, Some(HASH_WIDTH))
        && constant(a, contract, table, None, None)
        && constant(a, contract, commitment, None, None)
        && digest(a, body, at, table, commitment)
        && unchanged(a, body, at, table)
        && unchanged(a, body, at, commitment)
}

fn openings<A: Syntax>(
    a: &A,
    contract: &A::Contract,
    func: &A::Func,
    mut at: usize,
    families: &[Family],
    plan: &TemplatePlan,
) -> Option<usize> {
    let mut i = 0;
    while i < plan.openings.len() {
        let claim = &plan.openings[i];
        let id = &*claim.family;
        if (i > 0 && !ordered(&plan.openings[i - 1].family, id)) || !required_opening(&plan.targets, id) {
            return None;
        }
        let Some(family) = family_index(families, id) else { return None };
        if !opening(a, contract, func, at, &families[family], claim.width) {
            return None;
        }
        at += 1;
        i += 1;
    }
    Some(at)
}

fn ordered(left: &[u8], right: &[u8]) -> bool {
    // The certificate sorts its openings by family ID.
    let mut i = 0;
    while i < left.len() && i < right.len() {
        if left[i] != right[i] {
            return left[i] < right[i];
        }
        i += 1;
    }
    left.len() < right.len()
}

pub(super) fn table_width(family: &Family) -> Option<usize> {
    if family.slots.len() > i64::MAX as usize / HASH_WIDTH {
        return None;
    }
    Some(family.slots.len() * HASH_WIDTH)
}

fn table_slot(actors: &[Vec<u8>], actor: &[u8]) -> Option<usize> {
    let mut found = None;
    let mut i = 0;
    while i < actors.len() {
        if &*actors[i] == actor {
            if found.is_some() {
                return None;
            }
            found = Some(i);
        }
        i += 1;
    }
    found
}

// Availability comes from the route layout and the entry's opened families.
// In-app targets belonging to other states can only use an opened table.
fn provider(families: &[Family], owner_state: &[u8], openings: &[Opening], actor: &[u8]) -> Option<usize> {
    let mut i = 0;
    while i < families.len() {
        if provides(&families[i], owner_state, openings, actor) {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn provides(family: &Family, owner_state: &[u8], openings: &[Opening], actor: &[u8]) -> bool {
    super::layout::member(&family.members, actor)
        && has_key(&family.slots, actor)
        && (&*family.state == owner_state || has_opening(openings, &family.id))
}

fn slices<A: Syntax>(
    a: &A,
    contract: &A::Contract,
    func: &A::Func,
    mut at: usize,
    families: &[Family],
    plan: &TemplatePlan,
) -> Option<usize> {
    let mut i = 0;
    while i < plan.templates.len() {
        let Some(next) = template_at(a, contract, func, at, families, plan, &plan.templates[i]) else { return None };
        at = next;
        i += 1;
    }
    Some(at)
}

fn template_at<A: Syntax>(
    a: &A,
    contract: &A::Contract,
    func: &A::Func,
    at: usize,
    families: &[Family],
    plan: &TemplatePlan,
    template: &Template,
) -> Option<usize> {
    if *template.actor != *template.witness_actor {
        return None;
    }
    let Some(linked) = target_linked(&plan.targets, &template.actor) else { return None };
    let provider = if linked { None } else { provider(families, &plan.owner_state, &plan.openings, &template.actor) };
    match (provider, &template.slot) {
        (None, None) => Some(at),
        (Some(index), Some(slot)) => {
            let family = &families[index];
            let carried = !has_opening(&plan.openings, &family.id);
            if *slot.family == *family.id && one_slice(a, contract, func, at, template, family, slot.offset, carried) {
                Some(at + 1)
            } else {
                None
            }
        }
        _ => None,
    }
}

#[allow(clippy::too_many_arguments, reason = "Keep the independently borrowed inputs explicit for extraction")]
fn one_slice<A: Syntax>(
    a: &A,
    contract: &A::Contract,
    func: &A::Func,
    at: usize,
    template: &Template,
    family: &Family,
    offset: usize,
    carried: bool,
) -> bool {
    let Some(width) = table_width(family) else { return false };
    let Some(index) = table_slot(&family.slots, &template.actor) else { return false };
    if offset != index * HASH_WIDTH {
        return false;
    }
    let table = &*family.table.name;
    let body = a.body(func);
    let Some(value) = local(a, body, at, &template.local) else { return false };
    let Some(value) = unary(a, value, b"byte[32]") else { return false };
    a.local_type(&body[at]) == LocalType::FixedBytes(HASH_WIDTH)
        && slice(a, value, table, offset, offset + HASH_WIDTH)
        && unique_local(a, contract, func, at, &template.local)
        && (!carried
            || (parameter(a, func, table, None)
                && state_field(a, contract, table, Some(width))
                && constant(a, contract, table, None, None)))
        && unchanged(a, body, at, table)
}

fn alias<A: Syntax>(a: &A, contract: &A::Contract, func: &A::Func, at: usize, alias: &Alias, width: usize, cast_int: bool) -> bool {
    let body = a.body(func);
    let Some(expr) = local(a, body, at, &alias.local) else { return false };
    let (expr, ty) = if cast_int {
        let Some(inner) = unary(a, expr, b"int") else { return false };
        (inner, LocalType::Int)
    } else {
        (expr, LocalType::FixedBytes(width))
    };
    #[allow(clippy::manual_map, reason = "Keep the Option branches explicit for extraction")]
    let expected = match &alias.value {
        Some(value) => Some(&**value),
        None => None,
    };
    let name = &*alias.constant;
    a.local_type(&body[at]) == ty
        && named(a, expr, name)
        && unique_local(a, contract, func, at, &alias.local)
        && constant(a, contract, name, Some(width), expected)
        && parameter(a, func, name, None)
        && state_field(a, contract, name, None)
        && unchanged(a, body, at, name)
}

fn aliases<A: Syntax>(
    a: &A,
    contract: &A::Contract,
    func: &A::Func,
    mut at: usize,
    aliases: &[Alias],
    width: usize,
    cast_int: bool,
) -> Option<usize> {
    let mut i = 0;
    while i < aliases.len() {
        if !alias(a, contract, func, at, &aliases[i], width, cast_int) {
            return None;
        }
        at += 1;
        i += 1;
    }
    Some(at)
}

fn imports<A: Syntax>(a: &A, contract: &A::Contract, func: &A::Func, mut at: usize, imported: &[Imported]) -> Option<usize> {
    let mut i = 0;
    while i < imported.len() {
        let binding = &imported[i].alias;
        if binding.value.is_none() || !alias(a, contract, func, at, binding, HASH_WIDTH, false) {
            return None;
        }
        at += 1;
        i += 1;
    }
    Some(at)
}
