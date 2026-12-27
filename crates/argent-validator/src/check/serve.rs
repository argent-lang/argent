//! Validate what the server computes. The codec identifies and checks the
//! transport around this region, including the decoding and the result check.
//! Both checks read the same retained block and the same source declaration.

use super::{
    codec,
    functions::Syntax,
    values::{self, Names, Scope, Values},
};
use crate::ast;

pub struct Lambda<'a, S, E> {
    pub environment: super::access::Environment,
    pub method: &'a codec::Serve,
    pub prefix: &'a [S],
    pub answer: &'a E,
}

pub fn check<A: Syntax, V: Values<S = A::S, E = A::E>, C: codec::Syntax<S = A::S, E = A::E>, M: Names>(
    a: &A,
    v: &V,
    c: &C,
    model: &M,
    key: M::Key,
    source: Lambda<'_, A::S, A::E>,
    target: &C::Func,
) -> bool {
    let serve = source.method;
    let Some((bus, codec::Type::Bytes)) = c.codec_param(target, 0) else { return false };
    let body = c.body(target);
    let Some(i) = codec::serve_position(c, body, serve, bus) else { return false };
    let Some(retained) = codec::serve_block(c, &body[i], serve, bus) else { return false };
    let mut scope = Scope::entry(source.environment);
    if !values::block(a, v, model, key, &mut scope, source.prefix, retained.statements) {
        return false;
    }
    // A fixed-width string returned by a service is represented by literal
    // bytes on the wire. Text length here is its UTF-8 byte count.
    if let codec::Schema::FixedBytes(n) = serve.method.result {
        let head = v.head(source.answer);
        if matches!(head.kind, super::terms::Kind::String) {
            let Some(bytes) = ast::bytes(v, retained.answer) else { return false };
            return head.name.len() == n && head.name == &bytes[..];
        }
    }
    values::term::equivalent(v, model, key, &scope, source.answer, retained.answer)
}
