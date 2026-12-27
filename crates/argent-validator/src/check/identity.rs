//! Establish the actor identity used to authenticate a consumed input.

use alloc::vec::Vec;

use crate::ast::{Expr, Op, Read, Sil, Stmt, active, generated, named, unary};

use super::{Model, fixed_stem};

pub(super) enum Identity {
    FixedSelf,
    Fixed(Vec<u8>),
    Singleton,
    Template(Vec<u8>),
}

fn length_of<A: Sil>(a: &A, expr: &A::E, name: &[u8]) -> bool {
    matches!(a.expr(expr), Expr::Length(source) if named(a, source, name))
}

fn spk<'a, A: Sil>(a: &A, expr: &'a A::E) -> Option<&'a A::E> {
    let Expr::Indexed(Read::InputScriptPubKey, index) = a.expr(expr) else { return None };
    Some(index)
}

impl Identity {
    pub(super) fn expected<M: Model>(model: &M, entry: &M::EntryModel, ordinal: usize) -> Option<Self> {
        let (owner, index) = model.entry_id(entry);
        let Some(target) = model.consume_target(owner, index, ordinal) else { return None };
        let Some(name) = model.actor_name(target) else { return None };
        let Ok(fields) = model.physical_fields(target) else { return None };
        Some(if fields == 0 {
            if target == owner { Self::FixedSelf } else { Self::Fixed(generated(&fixed_stem(model, name), b"_fixed_spk")) }
        } else if target == owner && model.app().actor_count == 1 {
            Self::Singleton
        } else {
            Self::Template(model.actor_suffix(name))
        })
    }

    // Optional ranges can carry template bytes even when there is no first
    // consumed input from which to recover them. In that case the read takes
    // both witness lengths directly. A singleton still needs the named lengths.
    // The named template or fixed script's value is checked separately.
    pub(super) fn matches<A: Sil>(&self, a: &A, stmt: &A::S, index: &[u8], state: &[u8], optional: bool) -> bool {
        match a.stmt(stmt) {
            Stmt::Let(name, _, Some(expr)) if name == state => {
                let Expr::Call(name, args) = a.expr(expr) else { return false };
                match self {
                    Self::Singleton if name == (b"readInputState" as &[u8]) && args.len() == 1 => named(a, &args[0], index),
                    Self::Template(stem) if name == (b"readInputStateWithTemplate" as &[u8]) && args.len() == 4 => {
                        let prefix = &args[1];
                        let suffix = &args[2];
                        let named_lengths =
                            named(a, prefix, &generated(stem, b"_prefix_len")) && named(a, suffix, &generated(stem, b"_suffix_len"));
                        let direct_lengths = optional
                            && length_of(a, prefix, &generated(stem, b"_prefix"))
                            && length_of(a, suffix, &generated(stem, b"_suffix"));
                        named(a, &args[0], index)
                            && named(a, &args[3], &generated(stem, b"_template"))
                            && (named_lengths || direct_lengths)
                    }
                    _ => false,
                }
            }
            Stmt::Require(expr) => {
                let Expr::Binary(Op::Eq, left, right) = a.expr(expr) else { return false };
                let Some(input) = spk(a, left) else { return false };
                named(a, input, index)
                    && match self {
                        Self::FixedSelf => match spk(a, right) {
                            Some(i) => active(a, i),
                            None => false,
                        },
                        Self::Fixed(name) => match unary(a, right, b"byte[]") {
                            Some(e) => named(a, e, name),
                            None => false,
                        },
                        _ => false,
                    }
            }
            _ => false,
        }
    }
}
