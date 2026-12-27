//! Current-covenant input position and fixed group size for ordinary entries.

use crate::ast::{Bounds, COV, Cardinality, Expr, Kind, Op, Program, Sil, Source, Stmt, Ty, active, named, preserves, unary};
use crate::groups::{Guards, Inputs, batchable, enforces};

use super::outputs;

fn observe<A: Sil>(a: &A, body: &[A::S]) -> Guards {
    let mut guards = Guards::default();
    let mut bound = false;
    for s in body {
        let stmt = a.stmt(s);
        if let Stmt::Let(name, ty, expr) = stmt
            && name == COV
        {
            // Only guards after a covenant ID read from the active input
            // establish facts about its group.
            bound = ty == Ty::FixedBytes(32) && expr.and_then(|e| unary(a, e, b"OpInputCovenantId")).is_some_and(|e| active(a, e));
            continue;
        }
        // A write may change the covenant and an exit may bypass later guards.
        if !preserves(a, s, COV) {
            break;
        }
        let Stmt::Require(e) = stmt else {
            continue;
        };
        if !bound {
            continue;
        }
        let Expr::Binary(Op::Eq, left, right) = a.expr(e) else {
            continue;
        };
        if let Expr::Int(n) = a.expr(right)
            && unary(a, left, b"OpCovInputCount").is_some_and(|id| named(a, id, COV))
        {
            guards.count = Some(n);
        }
        if active(a, right)
            && let Expr::Call(name, args) = a.expr(left)
            && name == b"OpCovInputIdx"
            && args.len() == 2
            && named(a, &args[0], COV)
            && let Expr::Int(i) = a.expr(&args[1])
        {
            guards.slot = Some(i);
        }
    }
    guards
}

fn has_delegate<A: Source>(a: &A, entries: &[A::Entry]) -> bool {
    entries.iter().any(|entry| a.kind(entry) == Kind::Delegate)
}

pub fn check<A: Source + Program, B: Bounds>(
    a: &A,
    entry: &A::Entry,
    bounds: &B,
    actor_entries: &[A::Entry],
    is_leader: bool,
    target: &A::Func,
) -> bool {
    if a.kind(entry) == Kind::Delegate {
        return true;
    }
    let consumes = a.inputs(entry);
    let inputs = if !consumes.is_empty() {
        let size = if consumes.iter().any(|i| a.input(i).1 == Cardinality::Range) {
            None
        } else {
            let Ok(n) = i64::try_from(consumes.len() + 1) else {
                return false;
            };
            Some(n)
        };
        Inputs::Coordinated { size }
    } else if is_leader {
        Inputs::Alone
    } else {
        let Some(outputs) = outputs::declared(a, entry, bounds) else {
            return false;
        };
        batchable(has_delegate(a, actor_entries), &outputs)
    };
    enforces(&inputs, &observe(a, a.body(target)))
}
