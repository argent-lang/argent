//! Check the script or template obligation of a top-level, single-output become.
//! State values, template provenance and input proof contents are separate
//! obligations. Selector routes are checked against the table later.

use alloc::vec::Vec;

use crate::ast::{Authored, Expr, Op, Program, Read, Sil, Stmt, Ty, active, binding, generated, named, preserves, unary};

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
    type Actor;
    type Binding: Copy + Eq;
    fn owner(&self) -> Self::Actor;
    fn resolved(&self, route: &R) -> Option<ResolvedRoute<'_, Self::Actor, Self::Binding>>;
}

enum DirectTarget<Actor> {
    SelfRef,
    Fixed(Actor),
    Indirect,
}

fn direct_target<A: Syntax, R: ResolvedRoutes<A::Route>>(a: &A, entry: &R, route: &A::Route) -> Option<DirectTarget<R::Actor>> {
    match a.successor(route) {
        Successor::SelfRef => Some(DirectTarget::SelfRef),
        Successor::Constructed { many: true } => Some(DirectTarget::Indirect),
        Successor::Constructed { many: false } => {
            let Some(resolved) = entry.resolved(route) else { return None };
            match resolved.target {
                Some(Target::Fixed(id)) => Some(DirectTarget::Fixed(id)),
                Some(Target::Local(_) | Target::Other) => Some(DirectTarget::Indirect),
                None => None,
            }
        }
    }
}

use super::{Model, fixed_stem};

pub trait Syntax: Program {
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

fn output_script_rhs<'a, A: Sil>(a: &A, stmt: &'a A::S, index: &[u8]) -> Option<&'a A::E> {
    let Stmt::Require(expr) = a.stmt(stmt) else { return None };
    let Expr::Binary(Op::Eq, left, right) = a.expr(expr) else { return None };
    let Expr::Indexed(Read::OutputScriptPubKey, out) = a.expr(left) else { return None };
    if named(a, out, index) { Some(right) } else { None }
}

fn template_call<A: Sil>(a: &A, name: &[u8], args: &[A::E], index: &[u8], stem: &[u8]) -> bool {
    let witness: &[u8] = b"validateOutputStateWithTemplate";
    let from_input: &[u8] = b"validateOutputStateWithInputTemplate";
    let (prefix, prefix_suffix, suffix_suffix): (usize, &[u8], &[u8]) = if name == witness && args.len() == 5 {
        (2, b"_prefix", b"_suffix")
    } else if name == from_input && args.len() == 6 {
        (3, b"_prefix_len", b"_suffix_len")
    } else {
        return false;
    };
    named(a, &args[0], index)
        && named(a, &args[prefix], &generated(stem, prefix_suffix))
        && named(a, &args[prefix + 1], &generated(stem, suffix_suffix))
        && named(a, &args[prefix + 2], &generated(stem, b"_template"))
}

fn matches_proof<A: Sil>(a: &A, stmt: &A::S, index: &[u8], proof: &Proof) -> bool {
    match proof {
        Proof::SameScript => {
            let Some(right) = output_script_rhs(a, stmt, index) else { return false };
            matches!(a.expr(right), Expr::Indexed(Read::InputScriptPubKey, input) if active(a, input))
        }
        Proof::Fixed(stem) => {
            let Some(right) = output_script_rhs(a, stmt, index) else { return false };
            let Some(value) = unary(a, right, b"byte[]") else { return false };
            named(a, value, &generated(stem, b"_fixed_spk"))
        }
        Proof::CurrentState => {
            let Stmt::Call(name, args) = a.stmt(stmt) else { return false };
            let expected: &[u8] = b"validateOutputState";
            name == expected && args.len() == 2 && named(a, &args[0], index)
        }
        Proof::Template(stem) => {
            let Stmt::Call(name, args) = a.stmt(stmt) else { return false };
            template_call(a, name, args, index, stem)
        }
    }
}

fn fixed_script_binding<A: Syntax>(a: &A, sil: &A::Contract, body: &[A::S], stem: &[u8], before: usize) -> Option<()> {
    // The completed artifact check compares the constant bytes to the target
    // bytecode. Here we check that the entry uses that constant.
    let key = generated(stem, b"_fixed_spk_const");
    let Some(constant) = fixed_script_constant(a, sil, &key) else { return None };
    let local = generated(stem, b"_fixed_spk");
    let mut found = false;
    let mut i = 0;
    while i < body.len() {
        let stmt = &body[i];
        if !preserves(a, stmt, &key) {
            break;
        }
        if !preserves(a, stmt, &local) {
            if found || i >= before || !fixed_script_local(a, sil, stmt, constant, &local, &key) {
                break;
            }
            found = true;
        }
        i += 1;
    }
    if i == body.len() && found { Some(()) } else { None }
}

fn fixed_script_local<A: Syntax>(a: &A, sil: &A::Contract, stmt: &A::S, constant: usize, local: &[u8], key: &[u8]) -> bool {
    let Stmt::Let(name, _, Some(value)) = a.stmt(stmt) else { return false };
    if name != local {
        return false;
    }
    let Some(local_type) = a.local_type(stmt) else { return false };
    let Some(constant_type) = a.constant_type(sil, constant) else { return false };
    let local_type: &[u8] = &local_type;
    let constant_type: &[u8] = &constant_type;
    local_type == constant_type && named(a, value, key)
}

fn fixed_script_constant<A: Program>(a: &A, sil: &A::Contract, key: &[u8]) -> Option<usize> {
    let mut i = 0;
    while i < a.constants_len(sil) {
        if let Some((name, _, _)) = a.constant(sil, i)
            && name == key
        {
            return Some(i);
        }
        i += 1;
    }
    None
}

pub fn check<A: Syntax, M: Model, R: ResolvedRoutes<A::Route, Actor = M::Id>>(
    a: &A,
    actors: &M,
    entry: &R,
    authored: &[A::Auth],
    sil: &A::Contract,
    target: &A::Func,
) -> Option<()> {
    check_body(a, actors, entry, authored, sil, a.body(target))
}

fn check_body<A: Syntax, R: ResolvedRoutes<A::Route, Actor: Copy + Ord>>(
    a: &A,
    actors: &impl Model<Id = R::Actor>,
    entry: &R,
    authored: &[A::Auth],
    sil: &A::Contract,
    body: &[A::S],
) -> Option<()> {
    let mut i = 0;
    while i < authored.len() {
        if let Authored::Become(routes) = a.authored(&authored[i])
            && check_routes(a, actors, entry, routes, sil, body).is_none()
        {
            break;
        }
        i += 1;
    }
    if i == authored.len() { Some(()) } else { None }
}

fn check_routes<A: Syntax, R: ResolvedRoutes<A::Route, Actor: Copy + Ord>>(
    a: &A,
    actors: &impl Model<Id = R::Actor>,
    entry: &R,
    routes: &[A::Route],
    sil: &A::Contract,
    body: &[A::S],
) -> Option<()> {
    let mut i = 0;
    while i < routes.len() {
        if check_route(a, actors, entry, &routes[i], sil, body).is_none() {
            break;
        }
        i += 1;
    }
    if i == routes.len() { Some(()) } else { None }
}

fn check_route<A: Syntax, R: ResolvedRoutes<A::Route, Actor: Copy + Ord>>(
    a: &A,
    actors: &impl Model<Id = R::Actor>,
    entry: &R,
    route: &A::Route,
    sil: &A::Contract,
    body: &[A::S],
) -> Option<()> {
    let outputs = a.output_path(route);
    if outputs.len() != 1 {
        return None;
    }
    let Some(target) = direct_target(a, entry, route) else { return None };
    let proof = match target {
        DirectTarget::SelfRef => Proof::SameScript,
        DirectTarget::Indirect => return Some(()),
        DirectTarget::Fixed(id) => {
            let Some(actor) = actors.actor_name(id) else { return None };
            let Ok(fields) = actors.physical_fields(id) else { return None };
            let is_owner = id == entry.owner();
            let stateless = fields == 0;
            match (is_owner, stateless) {
                (true, true) => Proof::SameScript,
                (true, false) => Proof::CurrentState,
                (false, true) => Proof::Fixed(fixed_stem(actors, actor)),
                (false, false) => Proof::Template(actors.actor_suffix(actor)),
            }
        }
    };
    check_proof(a, sil, body, outputs[0].as_ref(), &proof)
}

fn check_proof<A: Syntax>(a: &A, sil: &A::Contract, body: &[A::S], output: &[u8], proof: &Proof) -> Option<()> {
    let index = generated(output, b"_output_idx");
    let Some((bound, _)) = binding(a, body, &index, Ty::Int) else { return None };
    check_bound_proof(a, sil, body, &index, bound, proof)
}

fn check_bound_proof<A: Syntax>(a: &A, sil: &A::Contract, body: &[A::S], index: &[u8], bound: usize, proof: &Proof) -> Option<()> {
    if let Proof::Fixed(stem) = proof
        && fixed_script_binding(a, sil, body, stem, bound).is_none()
    {
        return None;
    }
    if proof_after(a, body, index, bound, proof) { Some(()) } else { None }
}

fn proof_after<A: Sil>(a: &A, body: &[A::S], index: &[u8], after: usize, proof: &Proof) -> bool {
    let mut i = after + 1;
    while i < body.len() && !matches_proof(a, &body[i], index, proof) {
        i += 1;
    }
    i < body.len()
}
