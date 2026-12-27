//! Validate the optional slot-zero guard in the dispatch prelude.

use crate::ast::{self, Authored, Bounds, Emits, Expr, Kind, Op, Program, Sil, Source, Stmt, Ty};
use crate::generated_names::DISPATCH_SERVER_ID;
use crate::groups::{Inputs, batchable};

use super::{Contracts, Error, bus::Dispatch, matching, outputs};

const SERVER: &[u8] = const { DISPATCH_SERVER_ID.as_bytes() };

/// Counts from the authored observes and spawns clauses.
pub trait ForeignOutputs<E> {
    fn observes(&self, entry: &E) -> usize;
    fn observed_outputs(&self, entry: &E, index: usize) -> usize;
    fn spawns(&self, entry: &E) -> usize;
    fn spawned_outputs(&self, entry: &E, index: usize) -> usize;
}

pub struct Layout {
    /// The incoming delegate role established by the program-wide role check.
    pub leads_delegate: bool,
    pub physical_fields: usize,
}

pub enum Prelude {
    NoSelector,
    Selector,
    GuardedSelector,
}

fn serves<A: Source>(a: &A, authored: &[A::Auth]) -> bool {
    let mut i = 0;
    while i < authored.len() {
        if let Authored::Serve = a.authored(&authored[i]) {
            return true;
        }
        i += 1;
    }
    false
}

fn has_delegate<A: Source>(a: &A, entries: &[A::Entry]) -> bool {
    let mut i = 0;
    while i < entries.len() {
        if a.kind(&entries[i]) == Kind::Delegate {
            return true;
        }
        i += 1;
    }
    false
}

fn has_observed_outputs<E>(a: &impl ForeignOutputs<E>, entry: &E) -> bool {
    let count = a.observes(entry);
    let mut i = 0;
    while i < count {
        if a.observed_outputs(entry, i) != 0 {
            return true;
        }
        i += 1;
    }
    false
}

fn has_spawned_outputs<E>(a: &impl ForeignOutputs<E>, entry: &E) -> bool {
    let count = a.spawns(entry);
    let mut i = 0;
    while i < count {
        if a.spawned_outputs(entry, i) != 0 {
            return true;
        }
        i += 1;
    }
    false
}

fn has_outputs<A: Source + ForeignOutputs<A::Entry>>(a: &A, entry: &A::Entry) -> bool {
    match a.emits(entry) {
        Emits::Dynamic(_) => true,
        Emits::Outputs(handles) if !handles.is_empty() => true,
        _ => has_observed_outputs(a, entry) || has_spawned_outputs(a, entry),
    }
}

/// Classify the source independently of the dispatch and input guard plans.
pub fn policy<A: Source + ForeignOutputs<A::Entry>, B: Bounds>(
    a: &A,
    entry: &A::Entry,
    bounds: &B,
    actor_entries: &[A::Entry],
    layout: Layout,
    authored: &[A::Auth],
) -> Option<Prelude> {
    if !serves(a, authored) {
        return Some(Prelude::NoSelector);
    }
    if a.kind(entry) != Kind::Leader {
        return None;
    }
    // These entries already establish their position through the regular group prelude.
    if !a.inputs(entry).is_empty() || layout.leads_delegate {
        return Some(Prelude::Selector);
    }
    // A zero-output entry on a delegate actor already checks slot zero.
    if has_delegate(a, actor_entries) {
        let Some(emits) = outputs::declared(a, entry, bounds) else { return None };
        if let Inputs::Batchable { permits_zero: true, .. } = batchable(true, &emits) {
            return Some(Prelude::Selector);
        }
    }
    Some(if layout.physical_fields != 0 || has_outputs(a, entry) { Prelude::GuardedSelector } else { Prelude::Selector })
}

fn binds_active_covenant<A: Sil>(a: &A, statement: &A::S, server: &[u8]) -> bool {
    let Stmt::Let(name, Ty::FixedBytes(size), Some(value)) = a.stmt(statement) else { return false };
    if size != 32 || name != server {
        return false;
    }
    let Some(input) = ast::unary(a, value, b"OpInputCovenantId") else { return false };
    ast::active(a, input)
}

fn requires_slot_zero<A: Sil>(a: &A, statement: &A::S, server: &[u8]) -> bool {
    let Stmt::Require(value) = a.stmt(statement) else { return false };
    let Expr::Binary(Op::Eq, left, right) = a.expr(value) else { return false };
    let Expr::Call(name, args) = a.expr(left) else { return false };
    if name != (b"OpCovInputIdx" as &[u8]) || args.len() != 2 {
        return false;
    }
    let Expr::Int(slot) = a.expr(&args[1]) else { return false };
    slot == 0 && ast::named(a, &args[0], server) && ast::active(a, right)
}

fn other_binding<A: Sil>(a: &A, statement: &A::S, allowed: bool) -> bool {
    match a.stmt(statement) {
        Stmt::Let(name, _, _) => !allowed && name == SERVER,
        Stmt::For { body, .. } | Stmt::Block(body) => !no_server_binding(a, body, None),
        Stmt::If(yes, no) => {
            !no_server_binding(a, yes, None)
                || match no {
                    Some(no) => !no_server_binding(a, no, None),
                    None => false,
                }
        }
        _ => false,
    }
}

fn no_server_binding<A: Sil>(a: &A, body: &[A::S], allowed: Option<usize>) -> bool {
    let mut i = 0;
    while i < body.len() {
        let here = match allowed {
            Some(position) => position == i,
            None => false,
        };
        if other_binding(a, &body[i], here) {
            return false;
        }
        i += 1;
    }
    true
}

/// Consume the optional leader guard starting at `position`. The caller
/// validates the preceding frame and the selector at the returned position.
/// For an entry without serve the returned position starts the regular prelude.
pub fn check<A: Sil>(a: &A, body: &[A::S], position: usize, prelude: Prelude) -> Option<usize> {
    match prelude {
        Prelude::NoSelector => {
            if position <= body.len() && no_server_binding(a, body, None) {
                Some(position)
            } else {
                None
            }
        }
        Prelude::Selector => {
            if selector_at(a, body, position) && no_server_binding(a, body, None) {
                Some(position)
            } else {
                None
            }
        }
        Prelude::GuardedSelector => {
            if position >= body.len() || body.len() - position < 3 {
                return None;
            }
            if !binds_active_covenant(a, &body[position], SERVER) || !requires_slot_zero(a, &body[position + 1], SERVER) {
                return None;
            }
            let next = position + 2;
            if selector_at(a, body, next) && no_server_binding(a, body, Some(position)) { Some(next) } else { None }
        }
    }
}

fn selector_at<A: Sil>(a: &A, body: &[A::S], next: usize) -> bool {
    next < body.len() && matches!(a.stmt(&body[next]), Stmt::Require(_))
}

/// Check the retained entries after `check::program` has established the
/// roles, the entry matching, and the dispatch frames and selectors.
pub fn program<A, M>(a: &A, model: &M, compiled: &impl Contracts<A::Contract, M::Id, M::Error>) -> Result<(), Error<M::Id, M::Error>>
where
    A: Program + ForeignOutputs<A::Entry>,
    M: Dispatch<Entry = A::Entry, Auth = A::Auth>,
    M::EntryModel: Bounds,
{
    let after_frame = if model.has_bus() { 1 } else { 0 };
    let mut actor = 0;
    while actor < model.app().actor_count {
        let Some((id, _)) = model.actor(actor) else { return Err(Error::App("missing selected actor")) };
        let contract = match compiled.contract(id) {
            Ok(contract) => contract,
            Err(error) => return Err(Error::Lookup(error)),
        };
        match check_actor(a, model, id, contract, after_frame) {
            Ok(()) => actor += 1,
            Err(error) => return Err(error),
        }
    }
    Ok(())
}

fn check_actor<A, M>(a: &A, model: &M, id: M::Id, contract: &A::Contract, after_frame: usize) -> Result<(), Error<M::Id, M::Error>>
where
    A: Program + ForeignOutputs<A::Entry>,
    M: Dispatch<Entry = A::Entry, Auth = A::Auth>,
    M::EntryModel: Bounds,
{
    let entries = match model.entries(id) {
        Ok(entries) => entries,
        Err(error) => return Err(Error::Lookup(error)),
    };
    let mut index = 0;
    while index < entries.len() {
        match check_model_entry(a, model, id, contract, entries, index, after_frame) {
            Ok(()) => index += 1,
            Err(error) => return Err(error),
        }
    }
    Ok(())
}

fn check_model_entry<A, M>(
    a: &A,
    model: &M,
    id: M::Id,
    contract: &A::Contract,
    entries: &[A::Entry],
    index: usize,
    after_frame: usize,
) -> Result<(), Error<M::Id, M::Error>>
where
    A: Program + ForeignOutputs<A::Entry>,
    M: Dispatch<Entry = A::Entry, Auth = A::Auth>,
    M::EntryModel: Bounds,
{
    let source = &entries[index];
    let Some(position) = matching::unique(a, contract, a.entry_name(source)) else {
        return Err(Error::Entry(id, index, "expected exactly one matching Sil entry"));
    };
    let bounds = match model.resolved(id, index) {
        Ok(bounds) => bounds,
        Err(error) => return Err(Error::Lookup(error)),
    };
    let Some(authored) = model.authored(bounds) else {
        return Err(Error::Entry(id, index, "missing authored body"));
    };
    let physical_fields = match model.physical_fields(id) {
        Ok(fields) => fields,
        Err(error) => return Err(Error::Lookup(error)),
    };
    let leads_delegate = model.delegate(id, 0).is_some();
    let invalid = Error::Entry(id, index, "invalid dispatch leader guard");
    let Some(prelude) = policy(a, source, bounds, entries, Layout { leads_delegate, physical_fields }, authored) else {
        return Err(invalid);
    };
    match check(a, a.body(&a.funcs(contract)[position]), after_frame, prelude) {
        Some(_) => Ok(()),
        None => Err(invalid),
    }
}
