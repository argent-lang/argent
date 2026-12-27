//! Check the script or template obligation of a top-level, single-output become.
//! State values, template provenance and input proof contents are separate
//! obligations. Selector routes are checked against the table later.

use alloc::vec::Vec;

use crate::ast::{Authored, Expr, Op, Program, Read, Sil, Source, Stmt, Ty, active, binding, generated, named, preserves, unary};

/// Authored route syntax. The output path is kept as segments so the check can
/// distinguish a local output name from a qualified path.
pub enum Successor {
    SelfRef,
    Constructed { many: bool },
}

/// Resolved identities come from source binding. The caller decides which
/// targets imply a direct check and which use another route mechanism.
pub enum Target<Actor, Binding> {
    Fixed(Actor),
    Local(Binding),
    Other,
}

pub struct ResolvedRoute<'a, Actor, Binding> {
    pub output: &'a [u8],
    /// Absent for an exact-self or unbound constructed successor.
    pub target: Option<Target<Actor, Binding>>,
}

pub trait ResolvedRoutes<R> {
    type Actor: Copy + Eq;
    type Binding: Copy + Eq;
    fn owner(&self) -> Self::Actor;
    fn resolved(&self, route: &R) -> Option<ResolvedRoute<'_, Self::Actor, Self::Binding>>;
}

use super::{Model, fixed_stem};

pub trait Syntax: Source + Program {
    type Segment: AsRef<[u8]>;
    fn output_path<'a>(&self, route: &'a Self::Route) -> &'a [Self::Segment];
    fn successor(&self, route: &Self::Route) -> Successor;

    // A fixed-script local must have the exact declared constant type. The
    // common type tags group unrecognized types, so read the full spelling here.
    fn constant_type(&self, sil: &Self::Contract, index: usize) -> Option<Vec<u8>>;
    fn local_type(&self, stmt: &Self::S) -> Option<Vec<u8>>;
}

enum Proof {
    SameScript,
    Fixed(Vec<u8>),
    CurrentState,
    Template(Vec<u8>),
}

impl Proof {
    fn matches<A: Sil>(&self, a: &A, stmt: &A::S, index: &[u8]) -> bool {
        match a.stmt(stmt) {
            Stmt::Require(expr) => {
                let Expr::Binary(Op::Eq, left, right) = a.expr(expr) else { return false };
                let Expr::Indexed(Read::OutputScriptPubKey, out) = a.expr(left) else { return false };
                named(a, out, index)
                    && match self {
                        Self::SameScript => {
                            matches!(a.expr(right), Expr::Indexed(Read::InputScriptPubKey, input) if active(a, input))
                        }
                        Self::Fixed(stem) => unary(a, right, b"byte[]").is_some_and(|e| named(a, e, &generated(stem, b"_fixed_spk"))),
                        _ => false,
                    }
            }
            Stmt::Call(name, args) => match (self, name, args) {
                (Self::CurrentState, b"validateOutputState", [out, _]) => named(a, out, index),
                (Self::Template(stem), b"validateOutputStateWithTemplate", [out, _, prefix, suffix, template]) => {
                    named(a, out, index)
                        && named(a, prefix, &generated(stem, b"_prefix"))
                        && named(a, suffix, &generated(stem, b"_suffix"))
                        && named(a, template, &generated(stem, b"_template"))
                }
                (Self::Template(stem), b"validateOutputStateWithInputTemplate", [out, _, _, prefix, suffix, template]) => {
                    named(a, out, index)
                        && named(a, prefix, &generated(stem, b"_prefix_len"))
                        && named(a, suffix, &generated(stem, b"_suffix_len"))
                        && named(a, template, &generated(stem, b"_template"))
                }
                _ => false,
            },
            _ => false,
        }
    }
}

fn fixed_script_binding<A: Syntax>(a: &A, sil: &A::Contract, body: &[A::S], stem: &[u8], before: usize) -> Option<()> {
    // The completed artifact check compares the constant bytes to the target
    // bytecode. Here we check that the entry uses that constant.
    let key = generated(stem, b"_fixed_spk_const");
    let constant = (0..a.constants_len(sil)).find(|&i| a.constant(sil, i).is_some_and(|(name, _, _)| name == key))?;
    let local = generated(stem, b"_fixed_spk");
    let mut writes = body.iter().enumerate().filter(|(_, stmt)| !preserves(a, stmt, &local));
    let (at, stmt) = writes.next()?;
    let Stmt::Let(name, _, Some(value)) = a.stmt(stmt) else { return None };
    (name == local
        && a.local_type(stmt)? == a.constant_type(sil, constant)?
        && writes.next().is_none()
        && at < before
        && named(a, value, &key)
        && body.iter().all(|s| preserves(a, s, &key)))
    .then_some(())
}

pub fn check<A: Syntax, R: ResolvedRoutes<A::Route>>(
    a: &A,
    actors: &impl Model<Id = R::Actor>,
    entry: &R,
    authored: &[A::Auth],
    sil: &A::Contract,
    target: &A::Func,
) -> Option<()> {
    let body = a.body(target);
    for stmt in authored {
        let Authored::Become(routes) = a.authored(stmt) else { continue };
        for route in routes {
            let [output] = a.output_path(route) else { return None };
            let proof = match a.successor(route) {
                Successor::SelfRef => Proof::SameScript,
                Successor::Constructed { many: true } => continue,
                Successor::Constructed { many: false } => {
                    let Target::Fixed(id) = entry.resolved(route)?.target? else { continue };
                    let actor = actors.actor_name(id)?;
                    match (id == entry.owner(), actors.physical_fields(id).ok()? == 0) {
                        (true, true) => Proof::SameScript,
                        (true, false) => Proof::CurrentState,
                        (false, true) => Proof::Fixed(fixed_stem(actors, actor)),
                        (false, false) => Proof::Template(actors.actor_suffix(actor)),
                    }
                }
            };
            let index = generated(output.as_ref(), b"_output_idx");
            let (bound, _) = binding(a, body, &index, Ty::Int)?;
            if let Proof::Fixed(stem) = &proof {
                fixed_script_binding(a, sil, body, stem, bound)?;
            }
            if !body[bound + 1..].iter().any(|s| proof.matches(a, s, &index)) {
                return None;
            }
        }
    }
    Some(())
}
