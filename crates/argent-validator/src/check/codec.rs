//! Validate the retained dispatch reader and the generated parts of a serve block.

use alloc::vec::Vec;

use crate::ast::{self, Authored, Expr, Op, Program, Sil, Source, Stmt};
use crate::generated_names;
use crate::generated_names::{DISPATCH_ARG_PREFIX, fixed_bytes};

use super::{Contracts, Error, bus, matching};

const READER_PREFIX: &[u8] = const { generated_names::DISPATCH_READER_PREFIX.as_bytes() };
const PEER: &[u8] = const { generated_names::DISPATCH_PEER.as_bytes() };
const INPUT: &[u8] = const { generated_names::DISPATCH_INPUT.as_bytes() };
const FRAME: &[u8] = const { generated_names::DISPATCH_FRAME.as_bytes() };
const ANSWER: &[u8] = const { generated_names::DISPATCH_ANSWER.as_bytes() };
const METHOD_ID_WIDTH: usize = 32;

pub enum Schema {
    Bool,
    Int,
    Byte,
    FixedBytes(usize),
    Struct { name: Vec<u8>, fields: Vec<Field> },
}

pub struct Field {
    pub name: Vec<u8>,
    pub schema: Schema,
}

pub struct Method {
    pub method_id: [u8; METHOD_ID_WIDTH],
    pub push_header: Vec<u8>,
    pub statement_len: usize,
    pub params: Vec<Schema>,
    pub result: Schema,
}

pub enum Target {
    Covenant,
    P2sh,
}

pub struct Helper {
    pub name: Vec<u8>,
    pub target: Target,
    pub method: Method,
}

pub enum Type<'a> {
    Bool,
    Int,
    Byte,
    Bytes,
    FixedBytes(usize),
    Struct(&'a [u8]),
    Other,
}

/// Additional borrowed, one-node Sil views used by the codec.
pub trait Syntax: Program {
    type Field;

    fn signature<'a>(&self, f: &'a Self::Func) -> (usize, bool, usize, Option<Type<'a>>);
    fn codec_param<'a>(&self, f: &'a Self::Func, index: usize) -> Option<(&'a [u8], Type<'a>)>;
    fn local<'a>(&self, stmt: &'a Self::S) -> Option<(&'a [u8], Type<'a>, usize, &'a Self::E)>;
    fn return_values<'a>(&self, stmt: &'a Self::S) -> Option<&'a [Self::E]>;
    fn index<'a>(&self, expr: &'a Self::E) -> Option<(&'a Self::E, &'a Self::E)>;
    fn structure<'a>(&self, expr: &'a Self::E) -> Option<(&'a [u8], &'a [Self::Field])>;
    fn field_value<'a>(&self, field: &'a Self::Field) -> (&'a [u8], &'a Self::E);
    fn block_site(&self, stmt: &Self::S) -> Option<(usize, usize)>;
}

fn matches_type(ty: Type<'_>, schema: &Schema) -> bool {
    match (ty, schema) {
        (Type::Int, Schema::Int) | (Type::Bool, Schema::Bool) | (Type::Byte, Schema::Byte) => true,
        (Type::FixedBytes(actual), Schema::FixedBytes(expected)) => actual == *expected,
        (Type::Struct(actual), Schema::Struct { name, .. }) => actual == &name[..],
        _ => false,
    }
}

fn int<A: Sil>(a: &A, expr: &A::E, expected: usize) -> bool {
    expected <= i64::MAX as usize && matches!(a.expr(expr), Expr::Int(actual) if actual == expected as i64)
}

fn slice<A: Sil>(a: &A, expr: &A::E, buffer: &[u8], from: usize, to: usize) -> bool {
    let Expr::Slice(source, start, end) = a.expr(expr) else { return false };
    ast::named(a, source, buffer) && int(a, start, from) && int(a, end, to)
}

fn frame_read<A: Sil>(a: &A, expr: &A::E, width: usize) -> bool {
    let Expr::Call(name, args) = a.expr(expr) else { return false };
    let op: &[u8] = b"OpTxInputScriptSigSubstr";
    name == op && args.len() == 3 && ast::named(a, &args[0], INPUT) && int(a, &args[1], 0) && int(a, &args[2], width)
}

fn covenant_input<A: Syntax>(a: &A, init: &A::S, guard: &A::S) -> bool {
    let Some((local, Type::Int, 0, value)) = a.local(init) else { return false };
    let Expr::Call(name, args) = a.expr(value) else { return false };
    let lookup: &[u8] = b"OpCovInputIdx";
    if local != INPUT || name != lookup || args.len() != 2 || !ast::named(a, &args[0], PEER) || !int(a, &args[1], 0) {
        return false;
    }
    let Stmt::Require(expr) = a.stmt(guard) else { return false };
    let Expr::Binary(Op::Ne, left, right) = a.expr(expr) else { return false };
    ast::named(a, left, INPUT) && ast::active(a, right)
}

fn bytes_equality<'a, A: Sil>(a: &A, stmt: &'a A::S) -> Option<(&'a A::E, &'a A::E)> {
    let Stmt::Require(expr) = a.stmt(stmt) else { return None };
    let Expr::Binary(Op::Eq, left, right) = a.expr(expr) else { return None };
    let Some(left) = ast::unary(a, left, b"byte[]") else { return None };
    let Some(right) = ast::unary(a, right, b"byte[]") else { return None };
    Some((left, right))
}

fn decimal_name(prefix: &[u8], n: usize, suffix: &[u8]) -> Vec<u8> {
    let mut name = prefix.to_vec();
    let mut place = 1;
    while n / place >= 10 {
        place *= 10;
    }
    while place > 0 {
        name.push(b'0' + ((n / place) % 10) as u8);
        place /= 10;
    }
    name.extend_from_slice(suffix);
    name
}

fn arg(index: usize) -> Vec<u8> {
    let prefix = fixed_bytes!(DISPATCH_ARG_PREFIX);
    decimal_name(prefix, index, b"")
}

fn fits(offset: usize, size: usize, limit: usize) -> bool {
    offset <= limit && size <= limit - offset
}

fn width(schema: &Schema, limit: usize) -> Option<usize> {
    let size = match schema {
        Schema::Int => 8,
        Schema::Bool | Schema::Byte => 1,
        Schema::FixedBytes(size) => *size,
        Schema::Struct { fields, .. } => {
            let mut offset = 0;
            let mut i = 0;
            while i < fields.len() {
                let Some(size) = width(&fields[i].schema, limit - offset) else { break };
                offset += size;
                i += 1;
            }
            if i != fields.len() {
                return None;
            }
            offset
        }
    };
    if size > 0 && size <= limit { Some(size) } else { None }
}

fn result_offset(method: &Method) -> Option<usize> {
    if method.statement_len < METHOD_ID_WIDTH
        || method.push_header.len() > 5
        || !fits(method.statement_len, method.push_header.len(), u32::MAX as usize)
    {
        return None;
    }
    let Some(offset) = argument_end(&method.params, method.statement_len) else { return None };
    let remaining = method.statement_len - offset;
    let Some(size) = width(&method.result, remaining) else { return None };
    if size == remaining { Some(offset) } else { None }
}

fn argument_end(params: &[Schema], limit: usize) -> Option<usize> {
    let mut index = 0;
    let mut offset = METHOD_ID_WIDTH;
    while index < params.len() {
        let Some(size) = width(&params[index], limit - offset) else { break };
        offset += size;
        index += 1;
    }
    if index == params.len() { Some(offset) } else { None }
}

// NUL separates field names, whose source spellings are identifiers.
fn field_path(path: &[u8], field: &[u8]) -> Vec<u8> {
    let mut child = path.to_vec();
    child.extend_from_slice(field);
    child.push(0);
    child
}

fn value<A: Sil>(a: &A, mut expr: &A::E, root: &[u8], path: &[u8]) -> bool {
    let mut end = path.len();
    while end > 0 {
        let Expr::Field(parent, name) = a.expr(expr) else { return false };
        let field_end = end - 1;
        let mut start = field_end;
        while start > 0 && path[start - 1] != 0 {
            start -= 1;
        }
        if name != &path[start..field_end] {
            return false;
        }
        expr = parent;
        end = start;
    }
    ast::named(a, expr, root)
}

fn width_guards<A: Sil>(a: &A, body: &[A::S], at: usize, schema: &Schema, root: &[u8], path: &[u8]) -> Option<usize> {
    let size = match schema {
        Schema::Int | Schema::Bool => return Some(at),
        Schema::Byte => 1,
        Schema::FixedBytes(size) => *size,
        Schema::Struct { fields, .. } => {
            let mut next = at;
            let mut i = 0;
            while i < fields.len() {
                let field = &fields[i];
                let path = field_path(path, &field.name);
                let Some(end) = width_guards(a, body, next, &field.schema, root, &path) else { return None };
                next = end;
                i += 1;
            }
            return Some(next);
        }
    };
    if at >= body.len() {
        return None;
    }
    let Stmt::Require(expr) = a.stmt(&body[at]) else { return None };
    let Expr::Binary(Op::Eq, len, expected) = a.expr(expr) else { return None };
    let Expr::Length(bytes) = a.expr(len) else { return None };
    let Some(operand) = ast::unary(a, bytes, b"byte[]") else { return None };
    if value(a, operand, root, path) && int(a, expected, size) { Some(at + 1) } else { None }
}

fn encode<A: Sil>(a: &A, expr: &A::E, schema: &Schema, root: &[u8], path: &[u8]) -> bool {
    match schema {
        Schema::Int => {
            let Some(operand) = ast::unary(a, expr, b"__as_cast_byte[8]") else { return false };
            value(a, operand, root, path)
        }
        Schema::Bool => {
            let Some(cast) = ast::unary(a, expr, b"__as_cast_byte[1]") else { return false };
            let Some(operand) = ast::unary(a, cast, b"__as_cast_int") else { return false };
            value(a, operand, root, path)
        }
        Schema::Byte | Schema::FixedBytes(_) => {
            let Some(operand) = ast::unary(a, expr, b"byte[]") else { return false };
            value(a, operand, root, path)
        }
        Schema::Struct { fields, .. } => encode_fields(a, expr, fields, root, path),
    }
}

// Walk the left-associated packing tree in reverse wire order.
fn encode_fields<A: Sil>(a: &A, mut expr: &A::E, fields: &[Field], root: &[u8], path: &[u8]) -> bool {
    let mut count = fields.len();
    while count > 1 {
        let Expr::Binary(Op::Add, left, right) = a.expr(expr) else { return false };
        count -= 1;
        let field = &fields[count];
        let path = field_path(path, &field.name);
        if !encode(a, right, &field.schema, root, &path) {
            return false;
        }
        expr = left;
    }
    if count != 1 {
        return false;
    }
    let field = &fields[0];
    let path = field_path(path, &field.name);
    encode(a, expr, &field.schema, root, &path)
}

fn pack<A: Sil>(a: &A, mut expr: &A::E, method: &Method) -> bool {
    let mut i = method.params.len();
    while i > 0 {
        let Expr::Binary(Op::Add, prefix, operand) = a.expr(expr) else { return false };
        i -= 1;
        if !encode(a, operand, &method.params[i], &arg(i), b"") {
            return false;
        }
        expr = prefix;
    }
    let Some(bytes) = ast::bytes(a, expr) else { return false };
    let mut prefix = method.push_header[..].to_vec();
    prefix.extend_from_slice(&method.method_id);
    prefix[..] == bytes[..]
}

fn decode<A: Syntax>(a: &A, expr: &A::E, schema: &Schema, buffer: &[u8], start: usize, limit: usize) -> Option<usize> {
    match schema {
        Schema::Byte | Schema::Bool => {
            if !fits(start, 1, limit) {
                return None;
            }
            let operand = if matches!(schema, Schema::Bool) {
                let Some(operand) = ast::unary(a, expr, b"bool") else { return None };
                operand
            } else {
                expr
            };
            let Some((source, index)) = a.index(operand) else { return None };
            if ast::named(a, source, buffer) && int(a, index, start) { Some(start + 1) } else { None }
        }
        Schema::Int => {
            let Some(operand) = ast::unary(a, expr, b"OpBin2Num") else { return None };
            if fits(start, 8, limit) && slice(a, operand, buffer, start, start + 8) { Some(start + 8) } else { None }
        }
        Schema::FixedBytes(size) => {
            let cast = decimal_name(b"byte[", *size, b"]");
            let Some(operand) = ast::unary(a, expr, &cast) else { return None };
            if fits(start, *size, limit) && slice(a, operand, buffer, start, start + *size) { Some(start + *size) } else { None }
        }
        Schema::Struct { name, fields } => {
            let Some((actual, values)) = a.structure(expr) else { return None };
            if actual != &name[..] || values.len() != fields.len() {
                return None;
            }
            let mut next = start;
            let mut i = 0;
            while i < fields.len() {
                let field = &fields[i];
                let (key, value) = a.field_value(&values[i]);
                if key != &field.name[..] {
                    break;
                }
                let Some(end) = decode(a, value, &field.schema, buffer, next, limit) else { break };
                next = end;
                i += 1;
            }
            if i == fields.len() { Some(next) } else { None }
        }
    }
}

fn signature<A: Syntax>(a: &A, function: &A::Func, helper: &Helper) -> bool {
    let (0, false, 1, Some(result)) = a.signature(function) else { return false };
    let params = &helper.method.params[..];
    if a.entrypoint(function) || !matches_type(result, &helper.method.result) || a.params_len(function) != params.len() + 1 {
        return false;
    }
    match (&helper.target, a.codec_param(function, 0)) {
        (Target::Covenant, Some((name, Type::FixedBytes(32)))) if name == PEER => {}
        (Target::P2sh, Some((name, Type::Int))) if name == INPUT => {}
        _ => return false,
    }
    parameters(a, function, params)
}

fn parameters<A: Syntax>(a: &A, function: &A::Func, params: &[Schema]) -> bool {
    let mut index = 0;
    while index < params.len() {
        if !parameter(a, function, &params[index], index) {
            break;
        }
        index += 1;
    }
    index == params.len()
}

fn parameter<A: Syntax>(a: &A, function: &A::Func, schema: &Schema, index: usize) -> bool {
    let Some((name, ty)) = a.codec_param(function, index + 1) else { return false };
    name == &arg(index)[..] && matches_type(ty, schema)
}

fn argument_guards<A: Sil>(a: &A, body: &[A::S], params: &[Schema], mut at: usize) -> Option<usize> {
    let mut index = 0;
    while index < params.len() {
        let name = arg(index);
        let Some(next) = width_guards(a, body, at, &params[index], &name, b"") else { break };
        at = next;
        index += 1;
    }
    if index == params.len() { Some(at) } else { None }
}

fn reader<A: Syntax>(a: &A, function: &A::Func, helper: &Helper) -> bool {
    if !signature(a, function, helper) {
        return false;
    }
    let method = &helper.method;
    let Some(offset) = result_offset(method) else { return false };
    let result_start = method.push_header.len() + offset;
    let end = method.push_header.len() + method.statement_len;
    let body = a.body(function);
    let start = match helper.target {
        Target::Covenant => {
            if body.len() < 2 || !covenant_input(a, &body[0], &body[1]) {
                return false;
            }
            2
        }
        Target::P2sh => 0,
    };
    if start >= body.len() {
        return false;
    }
    let Some((name, Type::Bytes, 0, read)) = a.local(&body[start]) else { return false };
    if name != FRAME || !frame_read(a, read, end) {
        return false;
    }
    let Some(position) = argument_guards(a, body, &method.params, start + 1) else { return false };
    if body.len() - position != 3 {
        return false;
    }
    let Some((prefix, packed)) = bytes_equality(a, &body[position]) else { return false };
    if !slice(a, prefix, FRAME, 0, result_start) || !pack(a, packed, method) {
        return false;
    }
    let Some((name, ty, 0, result)) = a.local(&body[position + 1]) else { return false };
    if name != ANSWER
        || !matches_type(ty, &method.result)
        || !matches!(decode(a, result, &method.result, FRAME, result_start, end), Some(next) if next == end)
    {
        return false;
    }
    let Some(values) = a.return_values(&body[position + 2]) else { return false };
    values.len() == 1 && ast::named(a, &values[0], ANSWER)
}

fn is_reader_name(name: &[u8]) -> bool {
    name.len() >= READER_PREFIX.len() && &name[..READER_PREFIX.len()] == READER_PREFIX
}

fn helper_index(name: &[u8], helpers: &[Helper]) -> Option<usize> {
    let mut i = 0;
    while i < helpers.len() && name != &helpers[i].name[..] {
        i += 1;
    }
    if i < helpers.len() { Some(i) } else { None }
}

/// Match the generated reader namespace bijectively to the resolved calls.
pub fn check<A: Syntax>(a: &A, contract: &A::Contract, helpers: &[Helper]) -> bool {
    let funcs = a.funcs(contract);
    let mut matched = Vec::with_capacity(helpers.len());
    while matched.len() < helpers.len() {
        matched.push(false);
    }
    let mut seen = 0;
    let mut i = 0;
    while i < funcs.len() {
        let function = &funcs[i];
        let name = a.func_name(function);
        if is_reader_name(name) {
            let Some(index) = helper_index(name, helpers) else { break };
            if matched[index] || !reader(a, function, &helpers[index]) {
                break;
            }
            matched[index] = true;
            seen += 1;
        }
        i += 1;
    }
    i == funcs.len() && seen == helpers.len()
}

/// Read the method schema and binder names at an authored serve node.
pub trait ServeSource<Auth, Resolved> {
    fn serve_at(&self, entry: &Resolved, position: usize, statement: &Auth) -> Option<Serve>;
}

pub struct Serve {
    /// Retained source location of the unconditional, authored serve.
    pub site: (usize, usize),
    pub binders: Vec<Vec<u8>>,
    pub method: Method,
}

/// The regions left to the authored-body checker after checking the codec.
pub struct ServeBody<'a, S, E> {
    pub statements: &'a [S],
    pub answer: &'a E,
}

fn decode_binder<A: Syntax>(
    a: &A,
    stmt: &A::S,
    binder: &[u8],
    schema: &Schema,
    bus: &[u8],
    offset: usize,
    end: usize,
) -> Option<usize> {
    let Some((name, kind, 0, expr)) = a.local(stmt) else { return None };
    if name != binder || name == bus || name == ANSWER || !matches_type(kind, schema) {
        return None;
    }
    decode(a, expr, schema, bus, offset, end)
}

fn decode_binders<A: Syntax>(a: &A, body: &[A::S], serve: &Serve, bus: &[u8], end: usize) -> bool {
    let mut i = 0;
    let mut offset = METHOD_ID_WIDTH;
    while i < serve.binders.len() {
        let Some(next) = decode_binder(a, &body[i], &serve.binders[i], &serve.method.params[i], bus, offset, end) else { break };
        offset = next;
        i += 1;
    }
    i == serve.binders.len() && offset == end
}

fn is_answer<A: Sil>(a: &A, statement: &A::S) -> bool {
    matches!(a.stmt(statement), Stmt::Let(name, _, _) if name == ANSWER)
}

fn preserves_bus_and_answer<A: Sil>(a: &A, statement: &A::S, bus: &[u8]) -> bool {
    ast::preserves(a, statement, bus) && ast::preserves(a, statement, ANSWER)
}

fn answer_position<A: Sil>(a: &A, body: &[A::S], mut at: usize, bus: &[u8]) -> Option<usize> {
    while at < body.len() {
        if !preserves_bus_and_answer(a, &body[at], bus) {
            break;
        }
        at += 1;
    }
    if at < body.len() && is_answer(a, &body[at]) { Some(at) } else { None }
}

/// Match one complete serve block at its established position in an entry.
/// The entry's bus prelude and the returned authored regions are separate obligations.
pub fn serve_block<'a, A: Syntax>(a: &A, block: &'a A::S, serve: &Serve, bus: &[u8]) -> Option<ServeBody<'a, A::S, A::E>> {
    let Stmt::Block(body) = a.stmt(block) else { return None };
    let method = &serve.method;
    let binders = serve.binders.len();
    if binders != method.params.len() || binders >= body.len() || bus == ANSWER {
        return None;
    }
    let Some(result_start) = result_offset(method) else { return None };
    if !decode_binders(a, body, serve, bus, result_start) {
        return None;
    }
    let Some(at) = answer_position(a, body, binders, bus) else { return None };
    let Some((_, kind, 0, answer)) = a.local(&body[at]) else { return None };
    if !matches_type(kind, &method.result) {
        return None;
    }
    let Some(next) = width_guards(a, body, at + 1, &method.result, ANSWER, b"") else { return None };
    if body.len() - next != 1 {
        return None;
    }
    let Some((packed, result)) = bytes_equality(a, &body[next]) else { return None };
    if !encode(a, packed, &method.result, ANSWER, b"") || !slice(a, result, bus, result_start, method.statement_len) {
        return None;
    }
    Some(ServeBody { statements: &body[binders..at], answer })
}

pub(super) fn serve_position<A: Syntax>(a: &A, body: &[A::S], serve: &Serve, bus: &[u8]) -> Option<usize> {
    let mut found = None;
    let mut i = 0;
    while i < body.len() {
        let statement = &body[i];
        if matches!(a.block_site(statement), Some((start, end)) if start == serve.site.0 && end == serve.site.1) {
            if found.is_some() {
                break;
            }
            found = Some(i);
        } else if !preserves_bus_and_answer(a, statement, bus) {
            break;
        }
        i += 1;
    }
    if i == body.len() { found } else { None }
}

fn retained_serve<A: Syntax>(a: &A, entry: &A::Func, serve: &Serve) -> bool {
    let Some((bus, Type::Bytes)) = a.codec_param(entry, 0) else { return false };
    let body = a.body(entry);
    let Some(i) = serve_position(a, body, serve, bus) else { return false };
    serve_block(a, &body[i], serve, bus).is_some()
}

fn is_serve<A: Source>(a: &A, statement: &A::Auth) -> bool {
    let Authored::Serve = a.authored(statement) else { return false };
    true
}

fn authored_serve<A: Source>(a: &A, body: &[A::Auth]) -> Option<Option<usize>> {
    let mut found = None;
    let mut i = 0;
    while i < body.len() {
        if is_serve(a, &body[i]) {
            if found.is_some() {
                return None;
            }
            found = Some(i);
        }
        i += 1;
    }
    Some(found)
}

/// Check the codec of the entry's unconditional source-linked serve.
pub fn check_serve<A: Syntax, Resolved, M: ServeSource<A::Auth, Resolved>>(
    a: &A,
    model: &M,
    source: &A::Entry,
    resolved: &Resolved,
    authored: &[A::Auth],
    contract: &A::Contract,
) -> bool {
    let Some(site) = authored_serve(a, authored) else { return false };
    let Some(position) = site else { return true };
    let Some(serve) = model.serve_at(resolved, position, &authored[position]) else { return false };
    let Some(entry) = matching::unique(a, contract, a.entry_name(source)) else { return false };
    retained_serve(a, &a.funcs(contract)[entry], &serve)
}

/// Read the resolved inventory, including the receiver mode of each method.
pub trait ReaderSchemas<Id> {
    fn reader_schemas(&self, id: Id) -> Option<Vec<Helper>>;
}

/// Check every selected contract. The caller supplies the same model and
/// contract table as the entry and body validators.
pub fn program<A, M>(a: &A, model: &M, compiled: &impl Contracts<A::Contract, M::Id, M::Error>) -> Result<(), Error<M::Id, M::Error>>
where
    A: Syntax,
    M: bus::Dispatch<Entry = A::Entry, Auth = A::Auth> + ServeSource<A::Auth, M::EntryModel> + ReaderSchemas<M::Id>,
{
    let count = model.app().actor_count;
    let mut index = 0;
    while index < count {
        let Some((id, _)) = model.actor(index) else { return Err(Error::App("missing selected actor")) };
        let contract = match compiled.contract(id) {
            Ok(contract) => contract,
            Err(error) => return Err(Error::Lookup(error)),
        };
        match actor(a, model, id, contract) {
            Ok(()) => index += 1,
            Err(error) => return Err(error),
        }
    }
    Ok(())
}

/// Match the complete reader inventory, then check each declared service
/// against its entry in this same retained contract.
pub fn actor<A, M>(a: &A, model: &M, id: M::Id, contract: &A::Contract) -> Result<(), Error<M::Id, M::Error>>
where
    A: Syntax,
    M: bus::Dispatch<Entry = A::Entry, Auth = A::Auth> + ServeSource<A::Auth, M::EntryModel> + ReaderSchemas<M::Id>,
{
    let Some(helpers) = model.reader_schemas(id) else {
        return Err(Error::Actor(id, "missing dispatch reader schema"));
    };
    if !check(a, contract, &helpers) {
        return Err(Error::Actor(id, "dispatch reader codec"));
    }
    let entries = match model.entries(id) {
        Ok(entries) => entries,
        Err(error) => return Err(Error::Lookup(error)),
    };
    let mut i = 0;
    while i < entries.len() {
        match entry(a, model, id, &entries[i], i, contract) {
            Ok(()) => i += 1,
            Err(error) => return Err(error),
        }
    }
    Ok(())
}

fn entry<A, M>(
    a: &A,
    model: &M,
    id: M::Id,
    declaration: &A::Entry,
    i: usize,
    contract: &A::Contract,
) -> Result<(), Error<M::Id, M::Error>>
where
    A: Syntax,
    M: bus::Dispatch<Entry = A::Entry, Auth = A::Auth> + ServeSource<A::Auth, M::EntryModel>,
{
    let resolved = match model.resolved(id, i) {
        Ok(entry) => entry,
        Err(error) => return Err(Error::Lookup(error)),
    };
    let Some(authored) = model.authored(resolved) else {
        return Err(Error::Entry(id, i, "missing dispatch entry body"));
    };
    if !check_serve(a, model, declaration, resolved, authored, contract) {
        return Err(Error::Entry(id, i, "dispatch serve codec"));
    }
    Ok(())
}
