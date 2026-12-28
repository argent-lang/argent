use super::{Actor, App, Entry, Family, Name, PhysicalField, Role, same};

const TEMPLATE_WIDTH: usize = 32;

pub(super) fn family<'a>(app: &'a App, owner: &[u8], id: &[u8]) -> Option<&'a Family> {
    if !same(owner, &app.name) {
        return None;
    }
    let mut i = 0;
    while i < app.families.len() {
        let family = &app.families[i];
        if same(&family.id, id) {
            return Some(family);
        }
        i += 1;
    }
    None
}

fn physical<'a>(input: &'a Actor, name: &[u8]) -> Option<&'a PhysicalField> {
    let mut i = 0;
    while i < input.fields.len() {
        let field = &input.fields[i];
        if same(&field.name, name) {
            return Some(field);
        }
        i += 1;
    }
    None
}

pub(super) fn commitment(app: &App, input: &Actor, expected: &Family, name: &[u8]) -> bool {
    if !same(&expected.commitment.name, name) {
        return false;
    }
    let Some(field) = physical(input, name) else { return false };
    matches!(&field.role, Role::Commitment { app: owner, family } if same(owner, &app.name) && same(family, &expected.id))
}

pub(super) fn table_order(app: &App, actors: &[usize], expected: &Family) -> bool {
    actors.len() == expected.slots.len() && slot_prefix(app, actors, expected)
}

pub(super) fn slot_prefix(app: &App, actors: &[usize], expected: &Family) -> bool {
    if actors.len() > expected.slots.len() {
        return false;
    }
    let mut i = 0;
    while i < actors.len() {
        let Some(actor) = app.actors.get(actors[i]) else { return false };
        if !same(&actor.name, &expected.slots[i]) {
            return false;
        }
        i += 1;
    }
    true
}

pub(super) fn table(app: &App, entry: &Entry, input: &Actor, expected: &Family, name: &[u8]) -> bool {
    if !same(&expected.table.name, name) {
        return false;
    }
    if let Some(field) = physical(input, name) {
        return matches!(&field.role, Role::Table { app: owner, family, actors }
            if same(owner, &app.name) && same(family, &expected.id) && table_order(app, actors, expected));
    }
    // Prefix validation authenticated the argument of this exact opening.
    // The matching commitment must come from the caller's physical input.
    let mut i = 0;
    while i < entry.openings.len() {
        let opening = &entry.openings[i];
        if same(&opening.family, &expected.id) {
            let slots = opening.width / TEMPLATE_WIDTH;
            return slots == expected.slots.len()
                && opening.width == slots * TEMPLATE_WIDTH
                && commitment(app, input, expected, &expected.commitment.name);
        }
        i += 1;
    }
    false
}

pub(super) fn available_table<'a>(app: &'a App, entry: &Entry, input: &Actor, name: &[u8]) -> Option<&'a Family> {
    let mut i = 0;
    while i < app.families.len() {
        let candidate = &app.families[i];
        if table(app, entry, input, candidate, name) {
            return Some(candidate);
        }
        i += 1;
    }
    None
}

pub(super) fn template(app: &App, entry: &Entry, input: &Actor, id: usize, name: &[u8]) -> bool {
    let Some(actor) = app.actors.get(id) else { return false };
    if !same(&actor.template, name) {
        return false;
    }
    if let Some(field) = physical(input, name) {
        return matches!(field.role, Role::Template(actual) if actual == id);
    }
    let mut i = 0;
    while i < entry.templates.len() {
        let binding = &entry.templates[i];
        if same(&binding.local, name) && same(&binding.actor, &actor.name) {
            let Some(slot) = &binding.slot else { return false };
            let Some(expected) = family(app, &app.name, &slot.family) else { return false };
            // The prefix check relates the ordinal to the exact Sil slice.
            let index = slot.offset / TEMPLATE_WIDTH;
            return slot.offset == index * TEMPLATE_WIDTH
                && index < expected.slots.len()
                && same(&expected.slots[index], &actor.name)
                && table(app, entry, input, expected, &expected.table.name);
        }
        i += 1;
    }
    false
}

pub(super) fn ordered_templates(app: &App, entry: &Entry, input: &Actor, family: &Family, names: &[Name]) -> bool {
    if names.len() != family.slots.len() {
        return false;
    }
    let mut i = 0;
    while i < names.len() {
        let Some(id) = actor_id(&app.actors, &family.slots[i]) else { return false };
        if !template(app, entry, input, id, &names[i]) {
            return false;
        }
        i += 1;
    }
    true
}

fn actor_id(actors: &[Actor], name: &[u8]) -> Option<usize> {
    let mut i = 0;
    while i < actors.len() {
        if same(&actors[i].name, name) {
            return Some(i);
        }
        i += 1;
    }
    None
}
