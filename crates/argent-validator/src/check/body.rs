//! Match the authored entry against the exact Sil suffix left by its prelude.

use alloc::vec::Vec;

use crate::ast::Emits;

use super::{
    bind, codec,
    functions::{Command, Syntax},
    transition,
    values::{self, Names, Role, Scope, Values, term},
};

pub enum Authored<'a, S, E, A, R> {
    Sil(&'a S),
    Block(&'a [A]),
    If(&'a E, &'a A, Option<&'a A>),
    Become(&'a [R]),
    ForeignBecome(&'a [R]),
    Serve(&'a [S], &'a E),
    Unchecked(&'a [u8]),
}

pub struct Route<'a, E> {
    pub facts: transition::Route,
    pub selector: Option<usize>,
    pub state: Option<&'a E>,
}

pub trait Source<S, E> {
    type Authored;
    type Route;
    fn authored<'a>(&self, statement: &'a Self::Authored) -> Authored<'a, S, E, Self::Authored, Self::Route>;
    fn route<'a>(&self, route: &'a Self::Route) -> Option<Route<'a, E>>;
    fn current_output(&self, route: &Self::Route) -> Option<usize>;
    fn serve(&self, position: usize, statement: &Self::Authored) -> Option<codec::Serve>;
    fn unchecked(&self) -> Option<&[u8]>;
}

pub struct Readers<A, V, T, B, C, Q> {
    pub syntax: A,
    pub values: V,
    pub transitions: T,
    pub bindings: B,
    pub codec: C,
    pub source: Q,
}

struct Selectors {
    ids: Vec<usize>,
    used: usize,
}

impl Selectors {
    fn new() -> Self {
        Self { ids: Vec::new(), used: 0 }
    }

    fn contains(&self, id: usize) -> bool {
        let mut i = 0;
        while i < self.used && self.ids[i] != id {
            i += 1;
        }
        i < self.used
    }

    fn insert(&mut self, id: usize) {
        if self.used == self.ids.len() {
            self.ids.push(id);
        } else {
            self.ids[self.used] = id;
        }
        self.used += 1;
    }
}

/// Every terminal arm of a typed entry must route each declared current output.
pub fn terminal<S, E, Q: Source<S, E>, O>(reader: &Q, emits: Emits<'_, O>, count: usize, source: &[Q::Authored]) -> bool {
    match emits {
        Emits::Outputs(_) => named(reader, count, source),
        Emits::None | Emits::Dynamic(_) => true,
    }
}

fn named<S, E, Q: Source<S, E>>(reader: &Q, count: usize, source: &[Q::Authored]) -> bool {
    if count == 0 {
        return true;
    }
    if source.is_empty() {
        return false;
    }
    let last = &source[source.len() - 1];
    let mut output = 0;
    while output < count {
        if !ends(reader, output, last) {
            return false;
        }
        output += 1;
    }
    true
}

fn ends<S, E, Q: Source<S, E>>(reader: &Q, output: usize, statement: &Q::Authored) -> bool {
    match reader.authored(statement) {
        Authored::Become(routes) => has_route(reader, output, routes),
        Authored::Block(children) => !children.is_empty() && ends(reader, output, &children[children.len() - 1]),
        Authored::If(_, yes, Some(no)) => ends(reader, output, yes) && ends(reader, output, no),
        _ => false,
    }
}

fn has_route<S, E, Q: Source<S, E>>(reader: &Q, output: usize, routes: &[Q::Route]) -> bool {
    let mut i = 0;
    while i < routes.len() {
        if let Some(index) = reader.current_output(&routes[i])
            && index == output
        {
            return true;
        }
        i += 1;
    }
    false
}

/// Start precisely at the authenticated prelude boundary and require full
/// consumption, including every nested branch and loop body.
pub fn check<A, V, T, B, C, M, Q>(
    readers: &Readers<A, V, T, B, C, Q>,
    names: &M,
    key: M::Key,
    scope: &mut Scope,
    source: &[Q::Authored],
    target: &A::Func,
    start: usize,
) -> bool
where
    A: Syntax,
    V: Values<S = A::S, E = A::E>,
    T: transition::Syntax<S = A::S, E = A::E>,
    B: bind::Syntax<S = A::S, E = A::E>,
    C: codec::Syntax<S = A::S, E = A::E, Func = A::Func>,
    M: Names,
    Q: Source<A::S, A::E>,
{
    let target_body = readers.syntax.body(target);
    if start > target_body.len() {
        return false;
    }
    let saved = scope.used;
    let valid = readers.authored_block(names, key, scope, &mut Selectors::new(), source, &target_body[start..], Some(target));
    scope.used = saved;
    valid
}

#[expect(clippy::too_many_arguments, reason = "Aeneas needs independent borrows for readers, scopes and statement slices")]
impl<A, V, T, B, C, Q> Readers<A, V, T, B, C, Q>
where
    A: Syntax,
    V: Values<S = A::S, E = A::E>,
    T: transition::Syntax<S = A::S, E = A::E>,
    B: bind::Syntax<S = A::S, E = A::E>,
    C: codec::Syntax<S = A::S, E = A::E, Func = A::Func>,
    Q: Source<A::S, A::E>,
{
    fn term<M: Names>(&self, names: &M, key: M::Key, scope: &Scope, source: &A::E, target: &A::E) -> bool {
        term::equivalent(&self.values, names, key, scope, source, target)
    }

    fn authored_block<M: Names>(
        &self,
        names: &M,
        key: M::Key,
        scope: &mut Scope,
        selectors: &mut Selectors,
        source: &[Q::Authored],
        target: &[A::S],
        entrypoint: Option<&A::Func>,
    ) -> bool {
        let mut i = 0;
        let mut at = 0;
        while i < source.len() {
            let Some(next) = self.authored_at(names, key, scope, selectors, &source[i], i, target, at, entrypoint) else { break };
            at = next;
            i += 1;
        }
        i == source.len() && at == target.len()
    }

    fn scoped_block<M: Names>(
        &self,
        names: &M,
        key: M::Key,
        scope: &mut Scope,
        selectors: &mut Selectors,
        source: &[Q::Authored],
        target: &[A::S],
    ) -> bool {
        let saved = scope.used;
        let visible = selectors.used;
        let valid = self.authored_block(names, key, scope, selectors, source, target, None);
        scope.used = saved;
        selectors.used = visible;
        valid
    }

    fn else_branch<M: Names>(
        &self,
        names: &M,
        key: M::Key,
        scope: &mut Scope,
        selectors: &mut Selectors,
        source: &Q::Authored,
        target: &[A::S],
    ) -> bool {
        match self.source.authored(source) {
            Authored::Block(body) => self.scoped_block(names, key, scope, selectors, body, target),
            // Sil stores an else-if as the sole statement of its else arm.
            Authored::If(condition, yes, no) if target.len() == 1 => {
                self.authored_if(names, key, scope, selectors, condition, yes, no, &target[0])
            }
            _ => false,
        }
    }

    fn authored_at<M: Names>(
        &self,
        names: &M,
        key: M::Key,
        scope: &mut Scope,
        selectors: &mut Selectors,
        source: &Q::Authored,
        position: usize,
        target: &[A::S],
        at: usize,
        entrypoint: Option<&A::Func>,
    ) -> Option<usize> {
        match self.source.authored(source) {
            Authored::Sil(statement) => self.sil_at(names, key, scope, statement, target, at),
            Authored::Become(routes) | Authored::ForeignBecome(routes) => {
                self.routes(names, key, scope, selectors, routes, target, at)
            }
            // The prelude binds the dynamic output. The authored body
            // determines its script and the terminal marker emits no Sil.
            Authored::Unchecked(output) => match self.source.unchecked() {
                Some(handle) if output == handle => Some(at),
                _ => None,
            },
            Authored::Block(body) => {
                if at >= target.len() {
                    return None;
                }
                let Command::Block(actual) = self.syntax.command(&target[at]) else { return None };
                if self.scoped_block(names, key, scope, selectors, body, actual) { Some(at + 1) } else { None }
            }
            Authored::If(condition, yes, no) => {
                if at >= target.len() {
                    return None;
                }
                if self.authored_if(names, key, scope, selectors, condition, yes, no, &target[at]) { Some(at + 1) } else { None }
            }
            Authored::Serve(prefix, answer) => {
                if at >= target.len() {
                    return None;
                }
                let Some(entrypoint) = entrypoint else { return None };
                if self.serve(names, key, scope, source, position, prefix, answer, &target[at], entrypoint) {
                    Some(at + 1)
                } else {
                    None
                }
            }
        }
    }

    fn authored_if<M: Names>(
        &self,
        names: &M,
        key: M::Key,
        scope: &mut Scope,
        selectors: &mut Selectors,
        condition: &A::E,
        yes: &Q::Authored,
        no: Option<&Q::Authored>,
        target: &A::S,
    ) -> bool {
        let Command::If(retained_yes, retained_no) = self.syntax.command(target) else { return false };
        let Authored::Block(yes) = self.source.authored(yes) else { return false };
        let Some(test) = self.values.operand(target, 0) else { return false };
        if !self.term(names, key, scope, condition, test) || !self.scoped_block(names, key, scope, selectors, yes, retained_yes) {
            return false;
        }
        match (no, retained_no) {
            (None, None) => true,
            (Some(source), Some(target)) => self.else_branch(names, key, scope, selectors, source, target),
            _ => false,
        }
    }

    fn routes<M: Names>(
        &self,
        names: &M,
        key: M::Key,
        scope: &Scope,
        selectors: &mut Selectors,
        source: &[Q::Route],
        target: &[A::S],
        mut at: usize,
    ) -> Option<usize> {
        let mut i = 0;
        while i < source.len() {
            let Some(next) = self.route_at(names, key, scope, selectors, &source[i], target, at) else { return None };
            at = next;
            i += 1;
        }
        Some(at)
    }

    fn route_at<M: Names>(
        &self,
        names: &M,
        key: M::Key,
        scope: &Scope,
        selectors: &mut Selectors,
        source: &Q::Route,
        target: &[A::S],
        at: usize,
    ) -> Option<usize> {
        let Some(route) = self.source.route(source) else { return None };
        let visible = match route.selector {
            Some(id) => selectors.contains(id),
            None => false,
        };
        let Some(matched) = transition::check(&self.transitions, &route.facts, target, at, visible) else { return None };
        // Transition checks account for omitted operands, for example a
        // stateless route whose array literal contributes only its length.
        if let Some(actual) = matched.source {
            let Some(state) = route.state else { return None };
            if !self.term(names, key, scope, state, actual) {
                return None;
            }
        }
        if let Some(id) = route.selector
            && !visible
        {
            selectors.insert(id);
        }
        Some(matched.next)
    }

    fn sil_block<M: Names>(&self, names: &M, key: M::Key, scope: &mut Scope, source: &[A::S], target: &[A::S]) -> bool {
        let saved = scope.used;
        let valid = self.sil_sequence(names, key, scope, source, target);
        scope.used = saved;
        valid
    }

    fn sil_sequence<M: Names>(&self, names: &M, key: M::Key, scope: &mut Scope, source: &[A::S], target: &[A::S]) -> bool {
        let mut i = 0;
        let mut at = 0;
        while i < source.len() {
            let Some(next) = self.sil_at(names, key, scope, &source[i], target, at) else { break };
            at = next;
            i += 1;
        }
        i == source.len() && at == target.len()
    }

    fn sil_at<M: Names>(&self, names: &M, key: M::Key, scope: &mut Scope, source: &A::S, target: &[A::S], at: usize) -> Option<usize> {
        if self.unrestricted(source) {
            return Some(at);
        }
        if bind::is_binding(&self.bindings, source) {
            return self.binding_at(names, key, scope, source, target, at);
        }
        let Some(actual) = target.get(at) else { return None };
        let matched = if self.control(source) {
            self.sil_control(names, key, scope, source, actual)
        } else {
            values::statement(&self.syntax, &self.values, names, key, scope, source, actual)
        };
        if matched { Some(at + 1) } else { None }
    }

    fn control(&self, source: &A::S) -> bool {
        matches!(self.syntax.command(source), Command::For(_) | Command::Block(_) | Command::If(..))
    }

    fn unrestricted(&self, source: &A::S) -> bool {
        let Command::Call(name, _) = self.syntax.command(source) else { return false };
        let marker: &[u8] = b"unrestricted";
        name == marker
    }

    fn binding_at<M: Names>(
        &self,
        names: &M,
        key: M::Key,
        scope: &mut Scope,
        source: &A::S,
        target: &[A::S],
        at: usize,
    ) -> Option<usize> {
        let Some(checked) = bind::check(&self.bindings, source, target, at) else { return None };
        if self.values.modifier(source, 0).is_some()
            || self.values.modifier(&target[at], 0).is_some()
            || !self.term(names, key, scope, checked.index.0, checked.index.1)
        {
            return None;
        }
        if let Some((left, right)) = checked.hash
            && !self.term(names, key, scope, left, right)
        {
            return None;
        }
        let Some(left) = self.values.binder(source, 0) else { return None };
        let Some(right) = self.values.binder(&target[at], 0) else { return None };
        let binding = names.binding(key, left.site, Role::Binder);
        if values::binder_name(names, key, scope, binding, left.name, right.name) { Some(checked.next) } else { None }
    }

    fn sil_control<M: Names>(&self, names: &M, key: M::Key, scope: &mut Scope, source: &A::S, target: &A::S) -> bool {
        let saved = scope.used;
        let valid = values::statement_head(&self.syntax, &self.values, names, key, scope, source, target)
            && self.sil_children(names, key, scope, source, target);
        scope.used = saved;
        valid
    }

    fn sil_children<M: Names>(&self, names: &M, key: M::Key, scope: &mut Scope, source: &A::S, target: &A::S) -> bool {
        match (self.syntax.command(source), self.syntax.command(target)) {
            (Command::For(l), Command::For(r)) | (Command::Block(l), Command::Block(r)) => self.sil_block(names, key, scope, l, r),
            (Command::If(l, le), Command::If(r, re)) => {
                if !self.sil_block(names, key, scope, l, r) {
                    return false;
                }
                match (le, re) {
                    (None, None) => true,
                    (Some(left), Some(right)) => self.sil_block(names, key, scope, left, right),
                    _ => false,
                }
            }
            _ => false,
        }
    }

    fn serve<M: Names>(
        &self,
        names: &M,
        key: M::Key,
        scope: &mut Scope,
        source: &Q::Authored,
        position: usize,
        prefix: &[A::S],
        answer: &A::E,
        target: &A::S,
        entrypoint: &A::Func,
    ) -> bool {
        let Some(method) = self.source.serve(position, source) else { return false };
        let Some((bus, codec::Type::Bytes)) = self.codec.codec_param(entrypoint, 0) else { return false };
        if !matches!(self.codec.block_site(target), Some((start, end)) if start == method.site.0 && end == method.site.1) {
            return false;
        }
        let Some(retained) = codec::serve_block(&self.codec, target, &method, bus) else { return false };
        let width = match method.method.result {
            codec::Schema::FixedBytes(n) => Some(n),
            _ => None,
        };
        let saved = scope.used;
        let valid = self.sil_sequence(names, key, scope, prefix, retained.statements)
            && values::dispatch::argument(&self.values, names, key, scope, answer, retained.answer, width);
        scope.used = saved;
        valid
    }
}
