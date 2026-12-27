//! Entry-local witness semantics and their binding to artifact recipes.

use alloc::vec::Vec;

#[derive(Clone, Copy)]
pub enum Component {
    Prefix,
    Suffix,
    Hash,
}

pub enum Side {
    Input,
    Output,
}

pub enum Subject {
    Actor(Vec<u8>),
    Selector(Vec<u8>),
    Observed { observe: Vec<u8>, side: Side, handle: Vec<u8>, actor: Vec<u8> },
    Spawn { spawn: Vec<u8>, handle: Vec<u8>, actor: Vec<u8> },
    Family(Vec<u8>),
    Expansion { state: Vec<u8>, field: Vec<u8>, memory: Vec<u8> },
    OutputField { observe: Vec<u8>, handle: Vec<u8>, state: Vec<u8>, field: Vec<u8> },
}

#[derive(Clone, Copy)]
pub enum Purpose {
    PrefixBytes,
    SuffixBytes,
    PrefixLength,
    SuffixLength,
    TemplateHash,
    SpawnIndex,
    SpawnIndices,
    FamilyTable,
    ExpansionPreimage,
    OutputFieldValue,
    TemplateLeaf,
    TemplateProof,
    FamilyProof,
}

pub enum Role {
    StaticTemplate {
        component: Component,
        /// A guaranteed template-authenticated input can supply output bytes.
        authenticated_input: bool,
        /// Selected-app static actors have local template receipts.
        template_receipt: Option<Vec<u8>>,
    },
    Template {
        component: Component,
        dynamic_binding: bool,
    },
    SpawnIndex {
        ranged: bool,
    },
    FamilyTable,
    ExpansionPreimage,
    OutputField,
}

/// A hidden slot already associated with a resolved subject and a Sil name.
pub struct Slot {
    pub name: Vec<u8>,
    pub subject: Subject,
    pub role: Role,
}

pub enum Site {
    Input { current: bool, fixed: bool, minimum: Option<i64> },
    Route { current: bool, fixed: bool },
    DeclaredOutput { current: bool },
}

pub struct ActorSite {
    pub actor: Vec<u8>,
    pub site: Site,
}

pub struct Metadata {
    pub name: Vec<u8>,
    pub subject: Subject,
    pub purpose: Purpose,
    pub route_proof: Option<Vec<u8>>,
}

pub struct Hidden {
    pub metadata: Metadata,
    pub current_outputs_only: bool,
    /// Index of the recipe looked up by the artifact's recipe ID.
    pub recipe: Option<usize>,
}

pub struct Recipe {
    pub metadata: Metadata,
    pub template_receipt: Option<Vec<u8>>,
}

pub struct Entry {
    pub owner: Vec<u8>,
    pub sites: Vec<ActorSite>,
    pub slots: Vec<Slot>,
    pub hidden: Vec<Hidden>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Entry(usize),
    UnusedRecipe(usize),
}

fn same_bytes(left: &[u8], right: &[u8]) -> bool {
    left == right
}

fn same_option(left: &Option<Vec<u8>>, right: &Option<Vec<u8>>) -> bool {
    match (left, right) {
        (Some(left), Some(right)) => same_bytes(left, right),
        (None, None) => true,
        _ => false,
    }
}

fn same_subject(left: &Subject, right: &Subject) -> bool {
    match (left, right) {
        (Subject::Actor(a), Subject::Actor(b))
        | (Subject::Selector(a), Subject::Selector(b))
        | (Subject::Family(a), Subject::Family(b)) => same_bytes(a, b),
        (
            Subject::Observed { observe, side, handle, actor },
            Subject::Observed { observe: other_observe, side: other_side, handle: other_handle, actor: other_actor },
        ) => {
            matches!((side, other_side), (Side::Input, Side::Input) | (Side::Output, Side::Output))
                && same_bytes(observe, other_observe)
                && same_bytes(handle, other_handle)
                && same_bytes(actor, other_actor)
        }
        (Subject::Spawn { spawn, handle, actor }, Subject::Spawn { spawn: other, handle: other_handle, actor: other_actor }) => {
            same_bytes(spawn, other) && same_bytes(handle, other_handle) && same_bytes(actor, other_actor)
        }
        (
            Subject::Expansion { state, field, memory },
            Subject::Expansion { state: other, field: other_field, memory: other_memory },
        ) => same_bytes(state, other) && same_bytes(field, other_field) && same_bytes(memory, other_memory),
        (
            Subject::OutputField { observe, handle, state, field },
            Subject::OutputField { observe: other, handle: other_handle, state: other_state, field: other_field },
        ) => {
            same_bytes(observe, other)
                && same_bytes(handle, other_handle)
                && same_bytes(state, other_state)
                && same_bytes(field, other_field)
        }
        _ => false,
    }
}

fn same_purpose(left: Purpose, right: Purpose) -> bool {
    left as u8 == right as u8
}

fn template_part(part: Component, bytes: bool) -> Option<Purpose> {
    match (part, bytes) {
        (Component::Prefix, true) => Some(Purpose::PrefixBytes),
        (Component::Suffix, true) => Some(Purpose::SuffixBytes),
        (Component::Prefix, false) => Some(Purpose::PrefixLength),
        (Component::Suffix, false) => Some(Purpose::SuffixLength),
        (Component::Hash, _) => None,
    }
}

fn site_flags(site: &Site) -> (bool, bool, bool, bool) {
    match site {
        Site::Input { current, fixed, minimum } => (!(*current && *fixed), matches!(minimum, Some(0)), false, false),
        Site::Route { current, fixed } => (false, false, *current && !*fixed, !*current),
        Site::DeclaredOutput { current } => (false, false, false, !*current),
    }
}

fn actor_site_flags(actor: &[u8], site: &ActorSite) -> (bool, bool, bool, bool) {
    if same_bytes(&site.actor, actor) { site_flags(&site.site) } else { (false, false, false, false) }
}

fn static_template(entry: &Entry, actor: &[u8], component: Component, authenticated: bool, local: bool) -> Option<(Purpose, bool)> {
    if same_bytes(&entry.owner, actor) {
        return None;
    }
    let mut reads = false;
    let mut optional_read = false;
    let mut current_writes = false;
    let mut foreign_writes = false;
    let mut i = 0;
    while i < entry.sites.len() {
        let (read, optional, current, foreign) = actor_site_flags(actor, &entry.sites[i]);
        reads |= read;
        optional_read |= optional;
        current_writes |= current;
        foreign_writes |= foreign;
        i += 1;
    }
    let writes = current_writes || foreign_writes;
    if !reads && !writes {
        return None;
    }
    // An optional input cannot supply the full output template on its own.
    let bytes = writes && (!reads || (optional_read && !authenticated));
    let Some(purpose) = template_part(component, bytes) else { return None };
    Some((purpose, local && current_writes && !reads && !foreign_writes))
}

fn purpose(entry: &Entry, slot: &Slot) -> Option<(Purpose, bool)> {
    let expected = match (&slot.role, &slot.subject) {
        (Role::StaticTemplate { component, authenticated_input, template_receipt }, Subject::Actor(actor)) => {
            return static_template(entry, actor, *component, *authenticated_input, template_receipt.is_some());
        }
        (Role::Template { component, .. }, Subject::Selector(_) | Subject::Spawn { .. }) => template_part(*component, true),
        (Role::Template { component, dynamic_binding }, Subject::Observed { side, .. }) => match (component, side) {
            (Component::Hash, Side::Input) if *dynamic_binding => Some(Purpose::TemplateHash),
            _ => template_part(*component, matches!(side, Side::Output)),
        },
        (Role::SpawnIndex { ranged }, Subject::Spawn { .. }) => {
            Some(if *ranged { Purpose::SpawnIndices } else { Purpose::SpawnIndex })
        }
        (Role::FamilyTable, Subject::Family(_)) => Some(Purpose::FamilyTable),
        (Role::ExpansionPreimage, Subject::Expansion { .. }) => Some(Purpose::ExpansionPreimage),
        (Role::OutputField, Subject::OutputField { .. }) => Some(Purpose::OutputFieldValue),
        _ => None,
    };
    let Some(expected) = expected else { return None };
    Some((expected, false))
}

fn metadata_matches(slot: &Slot, purpose: Purpose, actual: &Metadata) -> bool {
    same_bytes(&slot.name, &actual.name)
        && same_subject(&slot.subject, &actual.subject)
        && same_purpose(purpose, actual.purpose)
        // The retained Sil witness roles use template bytes, hashes, lengths
        // and family tables. None takes a route proof receipt as an argument.
        && actual.route_proof.is_none()
}

fn receipt_matches(role: &Role, recipe: &Recipe) -> bool {
    match role {
        Role::StaticTemplate { template_receipt, .. } => same_option(template_receipt, &recipe.template_receipt),
        _ => recipe.template_receipt.is_none(),
    }
}

fn static_components(slot: &Slot, target: &[u8]) -> (bool, bool) {
    let (Role::StaticTemplate { component, .. }, Subject::Actor(actor)) = (&slot.role, &slot.subject) else {
        return (false, false);
    };
    if !same_bytes(actor, target) {
        return (false, false);
    }
    match component {
        Component::Prefix => (true, false),
        Component::Suffix => (false, true),
        Component::Hash => (false, false),
    }
}

fn covered_site(entry: &Entry, site: &ActorSite) -> bool {
    let (read, _, current, foreign) = site_flags(&site.site);
    if same_bytes(&entry.owner, &site.actor) || !(read || current || foreign) {
        return true;
    }
    let mut prefix = false;
    let mut suffix = false;
    let mut i = 0;
    while i < entry.slots.len() && !(prefix && suffix) {
        let (has_prefix, has_suffix) = static_components(&entry.slots[i], &site.actor);
        prefix |= has_prefix;
        suffix |= has_suffix;
        i += 1;
    }
    prefix && suffix
}

fn covered_sites(entry: &Entry) -> bool {
    let mut i = 0;
    while i < entry.sites.len() {
        if !covered_site(entry, &entry.sites[i]) {
            return false;
        }
        i += 1;
    }
    true
}

fn check_entry(entry: &Entry, recipes: &[Recipe], seen: &mut [bool]) -> bool {
    if entry.slots.len() != entry.hidden.len() || !covered_sites(entry) {
        return false;
    }
    let mut i = 0;
    while i < entry.slots.len() {
        let slot = &entry.slots[i];
        let hidden = &entry.hidden[i];
        let Some((expected, current_only)) = purpose(entry, slot) else { return false };
        let Some(recipe) = hidden.recipe else { return false };
        if recipe >= recipes.len() || recipe >= seen.len() {
            return false;
        }
        if hidden.current_outputs_only != current_only
            || !metadata_matches(slot, expected, &hidden.metadata)
            || !metadata_matches(slot, expected, &recipes[recipe].metadata)
            || !receipt_matches(&slot.role, &recipes[recipe])
        {
            return false;
        }
        seen[recipe] = true;
        i += 1;
    }
    true
}

fn empty_marks(count: usize) -> Vec<bool> {
    let mut marks = Vec::new();
    let mut i = 0;
    while i < count {
        marks.push(false);
        i += 1;
    }
    marks
}

fn check_entries(entries: &[Entry], recipes: &[Recipe], seen: &mut [bool]) -> Result<(), Error> {
    let mut i = 0;
    while i < entries.len() {
        if !check_entry(&entries[i], recipes, seen) {
            return Err(Error::Entry(i));
        }
        i += 1;
    }
    Ok(())
}

/// Check every ordered witness and require each artifact recipe to serve a slot.
pub fn check(entries: &[Entry], recipes: &[Recipe]) -> Result<(), Error> {
    let mut seen = empty_marks(recipes.len());
    if let Err(error) = check_entries(entries, recipes, &mut seen) {
        return Err(error);
    }
    let mut i = 0;
    while i < seen.len() {
        if !seen[i] {
            return Err(Error::UnusedRecipe(i));
        }
        i += 1;
    }
    Ok(())
}
