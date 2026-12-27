//! Ordered correspondence between authored functions and retained Sil.
//! A helper can contain arbitrary control flow. Matching just its name or
//! searching for a guard somewhere inside the body does not preserve that flow.

use super::{Contracts, Error, Model};
use crate::ast::Program;

pub struct Declaration<'a, S> {
    pub name: &'a [u8],
    pub params: usize,
    pub returns: usize,
    pub body: &'a [S],
}

pub trait Functions<S>: Model {
    fn count(&self, actor: Self::Id) -> Result<usize, Self::Error>;
    fn function(&self, actor: Self::Id, index: usize) -> Result<Declaration<'_, S>, Self::Error>;
}

/// One statement in the common source and target syntax. In particular a
/// missing else branch is distinct from an explicitly empty one.
pub enum Command<'a, S> {
    Let(bool),
    Pair,
    Call(&'a [u8], usize),
    Bind(&'a [u8], usize, usize),
    StateCall(usize, usize),
    Destructure(usize),
    Assign,
    Require,
    Age,
    Daa,
    Time,
    Block(&'a [S]),
    If(&'a [S], Option<&'a [S]>),
    For(&'a [S]),
    Return(usize),
    Console(usize),
}

pub trait Syntax: Program {
    /// Attribute count, tuple return flag, and return arity.
    fn signature(&self, f: &Self::Func) -> (usize, bool, usize);
    fn command<'a>(&self, s: &'a Self::S) -> Command<'a, Self::S>;
}

pub fn check<A, M>(a: &A, model: &M, contracts: &impl Contracts<A::Contract, M::Id, M::Error>) -> Result<(), Error<M::Id, M::Error>>
where
    A: Syntax,
    M: Functions<A::S>,
{
    let mut i = 0;
    while i < model.app().actor_count {
        let Some((id, _)) = model.actor(i) else { return Err(Error::App("missing actor for function validation")) };
        let target = match contracts.contract(id) {
            Ok(sil) => sil,
            Err(e) => return Err(Error::Lookup(e)),
        };
        match actor(a, model, id, target) {
            Ok(()) => i += 1,
            Err(e) => return Err(e),
        }
    }
    Ok(())
}

/// Source helpers precede generated helpers and entrypoints. No other
/// function may shadow a source helper, including one emitted later.
pub fn actor<A: Syntax, M: Functions<A::S>>(
    a: &A,
    model: &M,
    id: M::Id,
    contract: &A::Contract,
) -> Result<(), Error<M::Id, M::Error>> {
    let count = match model.count(id) {
        Ok(n) => n,
        Err(e) => return Err(Error::Lookup(e)),
    };
    let functions = a.funcs(contract);
    if functions.len() < count {
        return Err(Error::Actor(id, "missing source function"));
    }
    let mut i = 0;
    while i < count {
        match check_at(a, model, id, functions, i) {
            Ok(()) => i += 1,
            Err(e) => return Err(e),
        }
    }
    Ok(())
}

fn check_at<A: Syntax, M: Functions<A::S>>(
    a: &A,
    model: &M,
    id: M::Id,
    functions: &[A::Func],
    i: usize,
) -> Result<(), Error<M::Id, M::Error>> {
    let source = match model.function(id, i) {
        Ok(f) => f,
        Err(e) => return Err(Error::Lookup(e)),
    };
    if !matches_function(a, &source, functions, i) {
        return Err(Error::Actor(id, "authored function does not match its Sil definition"));
    }
    Ok(())
}

fn matches_function<A: Syntax>(a: &A, source: &Declaration<'_, A::S>, functions: &[A::Func], index: usize) -> bool {
    let target = &functions[index];
    let (attributes, tuple, arity) = a.signature(target);
    if a.entrypoint(target)
        || source.name != a.func_name(target)
        || tuple
        || attributes != 0
        || source.params != a.params_len(target)
        || arity != source.returns
    {
        return false;
    }
    unique(a, functions, index, source.name) && block(a, source.body, a.body(target))
}

fn unique<A: Syntax>(a: &A, functions: &[A::Func], index: usize, name: &[u8]) -> bool {
    let mut j = 0;
    while j < functions.len() {
        if j != index && name == a.func_name(&functions[j]) {
            return false;
        }
        j += 1;
    }
    true
}

pub fn block<A: Syntax>(a: &A, source: &[A::S], target: &[A::S]) -> bool {
    if source.len() != target.len() {
        return false;
    }
    let mut i = 0;
    while i < source.len() {
        if !statement(a, &source[i], &target[i]) {
            return false;
        }
        i += 1;
    }
    true
}

fn statement<A: Syntax>(a: &A, source: &A::S, target: &A::S) -> bool {
    use Command::*;
    const COV_ID: &[u8] = b"cov_id";
    const P2SH: &[u8] = b"p2sh";
    match (a.command(source), a.command(target)) {
        (Let(l), Let(r)) => l == r,
        (Pair, Pair) | (Assign, Assign) | (Require, Require) | (Age, Age) | (Daa, Daa) | (Time, Time) => true,
        (Call(_, l), Call(_, r)) | (Return(l), Return(r)) | (Console(l), Console(r)) | (Destructure(l), Destructure(r)) => l == r,
        (Bind(_, l, x), Bind(_, r, y)) | (StateCall(l, x), StateCall(r, y)) => l == r && x == y,
        // A nominal one-argument cast parsed as a call binding is a let in Sil.
        (Bind(name, 1, 1), Let(true)) => name == COV_ID || name == P2SH,
        (Block(l), Block(r)) | (For(l), For(r)) => block(a, l, r),
        (If(l, le), If(r, re)) => {
            block(a, l, r)
                && match (le, re) {
                    (None, None) => true,
                    (Some(ll), Some(rr)) => block(a, ll, rr),
                    _ => false,
                }
        }
        _ => false,
    }
}
