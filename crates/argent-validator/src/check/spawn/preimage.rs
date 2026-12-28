//! Check the byte serialization of the active outpoint and genesis outputs.

use crate::ast::{self, Expr, Op, Read, Sil};

use super::{Syntax, equal, int, output_index};

const SPK_VERSION_LEN: i64 = 2;
const P2SH_SCRIPT_LEN: i64 = 35;

fn concat<'a, A: Sil>(a: &A, expr: &'a A::E) -> Option<(&'a A::E, &'a A::E)> {
    let Expr::Binary(Op::Add, left, right) = a.expr(expr) else { return None };
    Some((left, right))
}

fn int_bytes<'a, A: Sil>(a: &A, expr: &'a A::E) -> Option<&'a A::E> {
    ast::unary(a, expr, b"__as_cast_byte[8]")
}

fn index_bytes<'a, A: Sil>(a: &A, expr: &'a A::E) -> Option<&'a A::E> {
    let Expr::Slice(bytes, start, end) = a.expr(expr) else { return None };
    if !int(a, start, 0) || !int(a, end, 4) {
        return None;
    }
    int_bytes(a, bytes)
}

fn output_script<A: Sil>(a: &A, expr: &A::E, output: &[u8]) -> bool {
    let Expr::Call(name, args) = a.expr(expr) else { return false };
    equal(name, b"OpTxOutputSpkSubstr")
        && args.len() == 3
        && ast::named(a, &args[0], output)
        && int(a, &args[1], SPK_VERSION_LEN)
        && int(a, &args[2], SPK_VERSION_LEN + P2SH_SCRIPT_LEN)
}

/// Peel the five fields of one record off the left-associated concatenation.
pub(super) fn record<'a, A: Sil>(a: &A, value: &'a A::E, output: &[u8]) -> Option<&'a A::E> {
    let Some((rest, script)) = concat(a, value) else { return None };
    if !output_script(a, script, output) {
        return None;
    }
    let Some((rest, size)) = concat(a, rest) else { return None };
    let Some(size) = int_bytes(a, size) else { return None };
    if !int(a, size, P2SH_SCRIPT_LEN) {
        return None;
    }
    let Some((rest, version)) = concat(a, rest) else { return None };
    let Some(version) = ast::bytes(a, version) else { return None };
    if !equal(&version, &[0, 0]) {
        return None;
    }
    let Some((rest, amount)) = concat(a, rest) else { return None };
    let Some(amount) = int_bytes(a, amount) else { return None };
    let Expr::Indexed(Read::OutputValue, index) = a.expr(amount) else { return None };
    if !ast::named(a, index, output) {
        return None;
    }
    let Some((prefix, index)) = concat(a, rest) else { return None };
    let Some(index) = index_bytes(a, index) else { return None };
    if ast::named(a, index, output) { Some(prefix) } else { None }
}

fn count<A: Sil>(a: &A, value: &A::E, singletons: i64, ranged: Option<&[u8]>) -> bool {
    let Some(value) = int_bytes(a, value) else { return false };
    let Some(name) = ranged else { return int(a, value, singletons) };
    if singletons == 0 {
        return ast::named(a, value, name);
    }
    let Some((fixed, variable)) = concat(a, value) else { return false };
    int(a, fixed, singletons) && ast::named(a, variable, name)
}

pub(super) fn header<A: Sil>(a: &A, value: &A::E, singletons: i64, ranged: Option<&[u8]>) -> bool {
    let Some((outpoint, total)) = concat(a, value) else { return false };
    let Some((tx_id, index)) = concat(a, outpoint) else { return false };
    let Some(index) = index_bytes(a, index) else { return false };
    let Some(index_input) = ast::unary(a, index, b"OpOutpointIndex") else { return false };
    let Some(tx_id_input) = ast::unary(a, tx_id, b"OpOutpointTxId") else { return false };
    ast::active(a, index_input) && ast::active(a, tx_id_input) && count(a, total, singletons, ranged)
}

pub(super) fn singleton_group<A: Syntax>(a: &A, value: &A::E, spawn: &[u8], outputs: &[A::SpawnOutput]) -> bool {
    let mut output = outputs.len();
    let mut prefix = value;
    while output > 0 {
        output -= 1;
        let (handle, _) = a.spawn_output(&outputs[output]);
        let Some(rest) = record(a, prefix, &output_index(spawn, handle)) else { return false };
        prefix = rest;
    }
    header(a, prefix, outputs.len() as i64, None)
}
