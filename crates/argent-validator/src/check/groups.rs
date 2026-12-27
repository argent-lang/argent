//! Current-covenant input position and fixed group size for ordinary entries.

use crate::ast::{Bounds, COV, Cardinality, Expr, Kind, Op, Program, Sil, Source, Stmt, Ty, active, named, preserves, unary};
use crate::groups::{Guards, Inputs, batchable, enforces};

use super::outputs;

enum Observation {
    Bind(bool),
    Count(i64),
    Slot(i64),
    Unrelated,
    Stop,
}

fn project<A: Sil>(a: &A, s: &A::S, bound: bool) -> Observation {
    match a.stmt(s) {
        Stmt::Let(name, ty, expr) if name == COV => {
            // Only guards after a covenant ID read from the active input
            // establish facts about its group.
            if let (Ty::FixedBytes(32), Some(value)) = (ty, expr)
                && let Some(input) = unary(a, value, b"OpInputCovenantId")
            {
                return Observation::Bind(active(a, input));
            }
            Observation::Bind(false)
        }
        Stmt::Require(e) => {
            if bound && let Expr::Binary(Op::Eq, left, right) = a.expr(e) {
                match a.expr(right) {
                    Expr::Int(n) => {
                        if let Some(id) = unary(a, left, b"OpCovInputCount")
                            && named(a, id, COV)
                        {
                            return Observation::Count(n);
                        }
                    }
                    Expr::ActiveInputIndex => {
                        let opcode: &[u8] = b"OpCovInputIdx";
                        if let Expr::Call(name, args) = a.expr(left)
                            && name == opcode
                            && args.len() == 2
                            && named(a, &args[0], COV)
                            && let Expr::Int(slot) = a.expr(&args[1])
                        {
                            return Observation::Slot(slot);
                        }
                    }
                    _ => {}
                }
            }
            Observation::Unrelated
        }
        // A write may change the covenant and an exit may bypass later guards.
        _ if preserves(a, s, COV) => Observation::Unrelated,
        _ => Observation::Stop,
    }
}

fn observe<A: Sil>(a: &A, body: &[A::S]) -> Guards {
    let mut guards = Guards { slot: None, count: None };
    let mut bound = false;
    let mut i = 0;
    while i < body.len() {
        match project(a, &body[i], bound) {
            Observation::Bind(active) => bound = active,
            Observation::Count(n) => guards.count = Some(n),
            Observation::Slot(slot) => guards.slot = Some(slot),
            Observation::Unrelated => {}
            Observation::Stop => break,
        }
        i += 1;
    }
    guards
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

fn has_range<A: Source>(a: &A, consumes: &[A::Input]) -> bool {
    let mut i = 0;
    while i < consumes.len() {
        if a.input(&consumes[i]).1 == Cardinality::Range {
            return true;
        }
        i += 1;
    }
    false
}

fn required<A: Source, B: Bounds>(a: &A, entry: &A::Entry, bounds: &B, actor_entries: &[A::Entry], is_leader: bool) -> Option<Inputs> {
    let consumes = a.inputs(entry);
    if !consumes.is_empty() {
        let size = if has_range(a, consumes) {
            None
        } else {
            let size = consumes.len() + 1;
            if size > i64::MAX as usize {
                return None;
            }
            Some(size as i64)
        };
        Some(Inputs::Coordinated { size })
    } else if is_leader {
        Some(Inputs::Alone)
    } else {
        let Some(outputs) = outputs::declared(a, entry, bounds) else {
            return None;
        };
        Some(batchable(has_delegate(a, actor_entries), &outputs))
    }
}

pub fn check_body<A: Source, B: Bounds>(
    a: &A,
    entry: &A::Entry,
    bounds: &B,
    actor_entries: &[A::Entry],
    is_leader: bool,
    body: &[A::S],
) -> bool {
    if a.kind(entry) == Kind::Delegate {
        return true;
    }
    let Some(inputs) = required(a, entry, bounds, actor_entries, is_leader) else {
        return false;
    };
    enforces(&inputs, &observe(a, body))
}

pub fn check<A: Program, B: Bounds>(
    a: &A,
    entry: &A::Entry,
    bounds: &B,
    actor_entries: &[A::Entry],
    is_leader: bool,
    target: &A::Func,
) -> bool {
    check_body(a, entry, bounds, actor_entries, is_leader, a.body(target))
}
