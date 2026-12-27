//! Account for every retained Sil function. The function, codec, and helper
//! checks validate the declarations and the entry checks validate their uses.

use alloc::vec::Vec;

use crate::ast::Stmt;

use super::{helpers, terms};

pub trait Syntax: helpers::RangeSource + terms::Tree {
    // Expose these roots directly through the same reader as the tree. The
    // extractor cannot unify the inherited Program and Tree projections here.
    fn statements<'a>(&self, f: &'a Self::Func) -> &'a [Self::S];
    fn constant_initializer<'a>(&self, c: &'a Self::Contract, i: usize) -> Option<&'a Self::E>;
    fn statement_call<'a>(&self, s: &'a Self::S) -> Option<(&'a [u8], usize)>;
    fn field_initializer<'a>(&self, c: &'a Self::Contract, i: usize) -> Option<&'a Self::E>;
    fn attribute_argument<'a>(&self, f: &'a Self::Func, attribute: usize, i: usize) -> Option<&'a Self::E>;
}

/// The authored helper prefix and the resolved entry, dispatch, and range
/// declarations each occupy their own slots. The remaining slots must be
/// distinct digest helpers with at least one entry-body reference each.
pub fn check<A: Syntax>(a: &A, contract: &A::Contract, entries: &[A::Entry], authored: &[Vec<u8>], dispatch: &[Vec<u8>]) -> bool {
    let funcs = a.funcs(contract);
    if funcs.len() < authored.len() {
        return false;
    }
    let mut claimed = unclaimed(funcs.len());
    if !claim_authored(a, funcs, &mut claimed, authored)
        || !claim_entries(a, funcs, &mut claimed, entries)
        || !claim_dispatch(a, funcs, &mut claimed, dispatch)
        || (helpers::needs_range(a, entries) && !claim(a, funcs, &mut claimed, helpers::RANGE_INDEX, false))
    {
        return false;
    }
    references(a, contract, &mut claimed) && all_claimed(&claimed)
}

fn unclaimed(count: usize) -> Vec<bool> {
    let mut claimed = Vec::with_capacity(count);
    while claimed.len() < count {
        claimed.push(false);
    }
    claimed
}

fn all_claimed(claimed: &[bool]) -> bool {
    let mut i = 0;
    while i < claimed.len() {
        if !claimed[i] {
            return false;
        }
        i += 1;
    }
    true
}

fn claim_authored<A: Syntax>(a: &A, funcs: &[A::Func], claimed: &mut [bool], authored: &[Vec<u8>]) -> bool {
    let mut i = 0;
    while i < authored.len() {
        if a.func_name(&funcs[i]) != &authored[i][..] || !claim(a, funcs, claimed, &authored[i], false) {
            return false;
        }
        i += 1;
    }
    true
}

fn claim_entries<A: Syntax>(a: &A, funcs: &[A::Func], claimed: &mut [bool], entries: &[A::Entry]) -> bool {
    let mut i = 0;
    while i < entries.len() {
        if !claim(a, funcs, claimed, a.entry_name(&entries[i]), true) {
            return false;
        }
        i += 1;
    }
    true
}

fn claim_dispatch<A: Syntax>(a: &A, funcs: &[A::Func], claimed: &mut [bool], dispatch: &[Vec<u8>]) -> bool {
    let mut i = 0;
    while i < dispatch.len() {
        if !claim(a, funcs, claimed, &dispatch[i], false) {
            return false;
        }
        i += 1;
    }
    true
}

fn claim<A: Syntax>(a: &A, funcs: &[A::Func], claimed: &mut [bool], name: &[u8], entrypoint: bool) -> bool {
    let Some(i) = unique(a, funcs, name, entrypoint) else { return false };
    if claimed[i] {
        return false;
    }
    claimed[i] = true;
    true
}

fn unique<A: Syntax>(a: &A, funcs: &[A::Func], name: &[u8], entrypoint: bool) -> Option<usize> {
    let mut found = None;
    let mut i = 0;
    while i < funcs.len() {
        let f = &funcs[i];
        if a.func_name(f) == name {
            if found.is_some() || a.entrypoint(f) != entrypoint {
                return None;
            }
            found = Some(i);
        }
        i += 1;
    }
    found
}

fn reference<A: Syntax>(a: &A, funcs: Option<&[A::Func]>, claimed: &mut [bool], name: &[u8], arity: usize) -> bool {
    if !helpers::digest_name(name) {
        return true;
    }
    if arity != 1 {
        return false;
    }
    let Some(funcs) = funcs else { return false };
    let Some(i) = unique(a, funcs, name, false) else { return false };
    claimed[i] = true;
    true
}

fn references<A: Syntax>(a: &A, contract: &A::Contract, claimed: &mut [bool]) -> bool {
    constants(a, contract, claimed) && fields(a, contract, claimed) && function_bodies(a, a.funcs(contract), claimed)
}

fn constants<A: Syntax>(a: &A, contract: &A::Contract, claimed: &mut [bool]) -> bool {
    let mut i = 0;
    while i < a.constants_len(contract) {
        if !constant_at(a, contract, i, claimed) {
            return false;
        }
        i += 1;
    }
    true
}

fn constant_at<A: Syntax>(a: &A, contract: &A::Contract, i: usize, claimed: &mut [bool]) -> bool {
    let Some(e) = a.constant_initializer(contract, i) else { return false };
    expression(a, e, None, claimed)
}

fn fields<A: Syntax>(a: &A, contract: &A::Contract, claimed: &mut [bool]) -> bool {
    let mut i = 0;
    while i < a.fields_len(contract) {
        let Some(e) = a.field_initializer(contract, i) else { return false };
        if !expression(a, e, None, claimed) {
            return false;
        }
        i += 1;
    }
    true
}

fn function_bodies<A: Syntax>(a: &A, funcs: &[A::Func], claimed: &mut [bool]) -> bool {
    let mut i = 0;
    while i < funcs.len() {
        if !function_at(a, &funcs[i], funcs, claimed) {
            return false;
        }
        i += 1;
    }
    true
}

fn function_at<A: Syntax>(a: &A, f: &A::Func, funcs: &[A::Func], claimed: &mut [bool]) -> bool {
    if !attributes(a, f, claimed) {
        return false;
    }
    if a.entrypoint(f) { block(a, a.statements(f), Some(funcs), claimed) } else { block(a, a.statements(f), None, claimed) }
}

fn attributes<A: Syntax>(a: &A, f: &A::Func, claimed: &mut [bool]) -> bool {
    let mut i = 0;
    while i < a.attributes_len(f) {
        if !attribute_arguments(a, f, i, claimed) {
            return false;
        }
        i += 1;
    }
    true
}

fn attribute_arguments<A: Syntax>(a: &A, f: &A::Func, attribute: usize, claimed: &mut [bool]) -> bool {
    let mut i = 0;
    while let Some(e) = a.attribute_argument(f, attribute, i) {
        if !expression(a, e, None, claimed) {
            return false;
        }
        i += 1;
    }
    true
}

fn expression<A: Syntax>(a: &A, e: &A::E, funcs: Option<&[A::Func]>, claimed: &mut [bool]) -> bool {
    let head = a.head(e);
    if matches!(head.kind, terms::Kind::Call) && !reference(a, funcs, claimed, head.name, head.arity) {
        return false;
    }
    let mut i = 0;
    while i < head.arity {
        let Some((_, child)) = a.child(e, i) else { return false };
        if !expression(a, child, funcs, claimed) {
            return false;
        }
        i += 1;
    }
    true
}

fn block<A: Syntax>(a: &A, statements: &[A::S], funcs: Option<&[A::Func]>, claimed: &mut [bool]) -> bool {
    let mut i = 0;
    while i < statements.len() {
        if !statement(a, &statements[i], funcs, claimed) {
            return false;
        }
        i += 1;
    }
    true
}

fn statement<A: Syntax>(a: &A, s: &A::S, funcs: Option<&[A::Func]>, claimed: &mut [bool]) -> bool {
    if let Some((name, arity)) = a.statement_call(s)
        && !reference(a, funcs, claimed, name, arity)
    {
        return false;
    }
    let mut i = 0;
    while let Some(e) = a.operand(s, i) {
        if !expression(a, e, funcs, claimed) {
            return false;
        }
        i += 1;
    }
    match a.stmt(s) {
        Stmt::Block(body) | Stmt::For { body, .. } => block(a, body, funcs, claimed),
        Stmt::If(yes, no) => {
            block(a, yes, funcs, claimed)
                && match no {
                    Some(body) => block(a, body, funcs, claimed),
                    None => true,
                }
        }
        _ => true,
    }
}
