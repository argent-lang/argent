//! Validate the generated entry prologue from the first Sil statement.

use crate::ast::Bounds;

use super::{Error, bus, current, leader, observe, prelude, spawn};

/// Resolved declarations, layouts and witness claims for a single entry.
pub struct Plan<'a> {
    pub families: &'a [prelude::Family],
    pub templates: &'a prelude::TemplatePlan,
    pub current: &'a current::Current,
    pub observations: &'a [observe::Group],
    pub expansions: &'a [prelude::Expansion],
    pub witnesses: &'a [prelude::ExpansionWitness],
}

/// Return the first position available for lowering authored statements.
/// The caller must match the source entry to the retained function.
#[allow(clippy::too_many_arguments, reason = "Keep each syntax reader separate for extraction")]
pub fn check<A, C, O, S, M>(
    a: &A,
    c: &C,
    o: &O,
    s: &S,
    model: &M,
    entry: &M::EntryModel,
    target: &A::Func,
    contract: &A::Contract,
    plan: &Plan<'_>,
) -> Result<usize, Error<M::Id, M::Error>>
where
    A: prelude::Syntax + leader::ForeignOutputs<A::Entry>,
    C: current::Syntax<S = A::S, E = A::E>,
    O: observe::Syntax<S = A::S, E = A::E>,
    S: spawn::Syntax<S = A::S, E = A::E, Entry = A::Entry>,
    M: bus::Dispatch<Entry = A::Entry, Auth = A::Auth>,
    M::EntryModel: Bounds + spawn::Bounds,
{
    let (owner, index) = model.entry_id(entry);
    let entries = match model.entries(owner) {
        Ok(entries) => entries,
        Err(error) => return Err(Error::Lookup(error)),
    };
    let Some(source) = entries.get(index) else { return Err(Error::Entry(owner, index, "missing source entry")) };
    let Some(authored) = model.authored(entry) else { return Err(Error::Entry(owner, index, "missing authored body")) };
    let physical_fields = match model.physical_fields(owner) {
        Ok(fields) => fields,
        Err(error) => return Err(Error::Lookup(error)),
    };
    let layout = leader::Layout { leads_delegate: model.delegate(owner, 0).is_some(), physical_fields };
    let Some(policy) = leader::policy(a, source, entry, entries, layout, authored) else {
        return Err(Error::Entry(owner, index, "invalid dispatch leader guard"));
    };
    let Some(at) = bus::prefix(a, model, entry, authored, target, policy) else {
        return Err(Error::Entry(owner, index, "could not establish dispatch frame, leader guard or selector"));
    };
    let Some(at) = prelude::template_bindings(a, contract, target, at, plan.families, plan.templates) else {
        return Err(Error::Entry(owner, index, "entry template prelude"));
    };
    let body = a.body(target);
    let Some(locals_end) = current::check_locals(c, &plan.current.locals, body, at) else {
        return Err(Error::Entry(owner, index, "entry template prelude"));
    };
    // The same locals also need unique, correctly typed constant providers.
    let Some(aliases_end) = prelude::local_aliases(a, contract, target, at, plan.templates) else {
        return Err(Error::Entry(owner, index, "entry template prelude"));
    };
    if aliases_end != locals_end {
        return Err(Error::Entry(owner, index, "entry template prelude"));
    }
    let Some(at) = current::check_inputs(c, plan.current, body, locals_end) else {
        return Err(Error::Entry(owner, index, "current covenant input prelude differs from its declarations"));
    };
    let Some(at) = observations(o, plan.observations, body, at, model.app().actor_count == 1) else {
        return Err(Error::Entry(owner, index, "observed covenant prelude mismatch"));
    };
    let Some(at) = prelude::expansion(a, contract, target, at, plan.expansions, plan.witnesses) else {
        return Err(Error::Entry(owner, index, "authenticated state expansion prelude"));
    };
    let Some(at) = current::check_outputs(c, plan.current, body, at) else {
        return Err(Error::Entry(owner, index, "current covenant output prelude differs from its declarations"));
    };
    let Some(at) = spawn::match_at(s, source, entry, body, at) else {
        return Err(Error::Entry(owner, index, "mismatched spawn prelude"));
    };
    if !prelude::incoming(a, contract, target, body, at) {
        return Err(Error::Entry(owner, index, "entry prelude overwrites an incoming binding"));
    }
    Ok(at)
}

fn observations<A: observe::Syntax>(a: &A, groups: &[observe::Group], body: &[A::S], at: usize, singleton_app: bool) -> Option<usize> {
    if !groups.is_empty() && !observe::preserves_prefix(a, groups, body, at) {
        return None;
    }
    observe::check(a, groups, body, at, singleton_app)
}
