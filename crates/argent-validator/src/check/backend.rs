//! Bind the published scripts to the trusted backend results of this build.

use alloc::vec::Vec;

use crate::ast::{Sil, bytes};

use super::frames::{CompiledFrame, checked_span_end};
use super::{Error, Model};

pub struct Counts {
    pub bases: usize,
    pub contexts: usize,
    pub requests: usize,
    pub actors: usize,
    pub contracts: usize,
    pub receipts: usize,
}

pub struct Compiled<'a> {
    pub name: &'a [u8],
    pub frame: CompiledFrame<'a>,
}

pub struct Embedded<'a> {
    pub source_path: &'a [u8],
    pub frame: CompiledFrame<'a>,
    pub template_hash: [u8; 32],
}

pub struct Receipt<'a> {
    pub actor: &'a [u8],
    pub contract: &'a [u8],
    pub sil_template_hash: [u8; 32],
    pub context_fields: usize,
    pub prefix: &'a [u8],
    pub suffix: &'a [u8],
    pub hash: [u8; 32],
}

pub trait Products<Id, E, Expr> {
    fn counts(&self) -> Counts;
    fn base(&self, id: Id) -> Option<Compiled<'_>>;
    fn context(&self, id: Id) -> Option<Compiled<'_>>;
    fn context_arg(&self, id: Id, index: usize) -> Option<&Expr>;
    fn physical_field_is_generated(&self, id: Id, index: usize) -> Result<Option<bool>, E>;
    fn actor_contract(&self, name: &str) -> Option<&[u8]>;
    fn contract(&self, name: &str) -> Option<Embedded<'_>>;
    fn receipt(&self, name: &str) -> Option<Receipt<'_>>;
    fn name_bytes<'a>(&self, name: &'a str) -> &'a [u8];
    /// Encode one byte leaf using the canonical state data-push encoding.
    fn data_push(&self, payload: &[u8]) -> Option<Vec<u8>>;
    fn template_hash(&self, prefix: &[u8], suffix: &[u8]) -> [u8; 32];
}

pub fn check<A: Sil, M: Model>(
    syntax: &A,
    model: &M,
    products: &impl Products<M::Id, M::Error, A::E>,
) -> Result<(), Error<M::Id, M::Error>> {
    let count = model.app().actor_count;
    let counts = products.counts();
    if counts.bases != count || counts.actors != count || counts.contracts != count || counts.receipts != count {
        return Err(Error::App("backend binding actor coverage mismatch"));
    }
    let contexts = check_actors(syntax, model, products, count)?;
    if counts.contexts != contexts || counts.requests != contexts {
        return Err(Error::App("backend binding context coverage mismatch"));
    }
    Ok(())
}

fn check_actors<A: Sil, M: Model>(
    syntax: &A,
    model: &M,
    products: &impl Products<M::Id, M::Error, A::E>,
    count: usize,
) -> Result<usize, Error<M::Id, M::Error>> {
    let mut contexts = 0;
    let mut index = 0;
    while index < count {
        match check_actor_at(syntax, model, products, index) {
            Ok(found) => contexts += found,
            Err(error) => return Err(error),
        }
        index += 1;
    }
    Ok(contexts)
}

fn check_actor_at<A: Sil, M: Model>(
    syntax: &A,
    model: &M,
    products: &impl Products<M::Id, M::Error, A::E>,
    index: usize,
) -> Result<usize, Error<M::Id, M::Error>> {
    let Some((id, name)) = model.actor(index) else { return Err(Error::App("missing backend binding actor")) };
    check_actor(syntax, products, id, name)
}

fn check_actor<A: Sil, Id: Copy, E>(
    syntax: &A,
    products: &impl Products<Id, E, A::E>,
    id: Id,
    name: &str,
) -> Result<usize, Error<Id, E>> {
    let base_error = Error::Actor(id, "artifact base script differs from the backend result");
    let Some(base) = products.base(id) else { return Err(base_error) };
    let Some(embedded) = products.contract(name) else { return Err(base_error) };
    let Some(actor_contract) = products.actor_contract(name) else { return Err(base_error) };
    let Some(receipt) = products.receipt(name) else { return Err(base_error) };
    let name = products.name_bytes(name);
    if base.name != name
        || actor_contract != name
        || receipt.actor != name
        || receipt.contract != name
        || !source_path(embedded.source_path, name)
    {
        return Err(Error::Actor(id, "backend binding actor identity mismatch"));
    }
    let base = base.frame;
    let Some(base_end) = checked_span_end(base.bytecode.len(), base.offset, base.len) else { return Err(base_error) };
    let base_prefix = &base.bytecode[..base.offset];
    let base_suffix = &base.bytecode[base_end..];
    let base_hash = products.template_hash(base_prefix, base_suffix);
    if embedded.frame.bytecode != base.bytecode
        || embedded.frame.offset != base.offset
        || embedded.frame.len != base.len
        || embedded.template_hash != base_hash
        || receipt.sil_template_hash != base_hash
    {
        return Err(base_error);
    }

    let fields = context_fields(products, id)?;
    let context_error = Error::Actor(id, "artifact context script differs from the backend result");
    if receipt.context_fields != fields {
        return Err(context_error);
    }
    let context = products.context(id);
    if fields == 0 {
        if context.is_some() || !matches_frame(receipt, base_prefix, base_suffix, &base_hash) {
            return Err(context_error);
        }
        return Ok(0);
    }

    let Some(context) = context else { return Err(context_error) };
    let frame = context.frame;
    let Some(state_end) = checked_span_end(frame.bytecode.len(), frame.offset, frame.len) else { return Err(context_error) };
    let suffix = &frame.bytecode[state_end..];
    if context.name != name || &frame.bytecode[..frame.offset] != base_prefix || suffix != base_suffix {
        return Err(context_error);
    }
    let Some(cut) = context_cut(syntax, products, id, &frame.bytecode[..state_end], frame.offset, fields) else {
        return Err(context_error);
    };
    let prefix = &frame.bytecode[..cut];
    if !matches_frame(receipt, prefix, suffix, &products.template_hash(prefix, suffix)) {
        return Err(context_error);
    }
    Ok(1)
}

fn source_path(path: &[u8], actor: &[u8]) -> bool {
    let directory: &[u8] = b"sil/";
    let extension: &[u8] = b".sil";
    if path.len() < directory.len() + extension.len() {
        return false;
    }
    let end = path.len() - extension.len();
    &path[..directory.len()] == directory && &path[directory.len()..end] == actor && &path[end..] == extension
}

fn context_fields<Id: Copy, E, Expr>(products: &impl Products<Id, E, Expr>, id: Id) -> Result<usize, Error<Id, E>> {
    let mut index = 0;
    let mut generated = 0;
    loop {
        match products.physical_field_is_generated(id, index) {
            Ok(Some(true)) if index == generated => generated += 1,
            Ok(Some(true)) => return Err(Error::Actor(id, "backend context must lead physical state")),
            Ok(Some(false)) => {}
            Ok(None) => return Ok(generated),
            Err(error) => return Err(Error::Lookup(error)),
        }
        index += 1;
    }
}

/// Consume precisely the backend's state pushes for the leading context
/// arguments used in the concrete compilation.
fn context_cut<A: Sil, Id: Copy, E>(
    syntax: &A,
    products: &impl Products<Id, E, A::E>,
    id: Id,
    script: &[u8],
    mut offset: usize,
    fields: usize,
) -> Option<usize> {
    let mut index = 0;
    while index < fields {
        let Some(next) = context_push_end(syntax, products, id, script, offset, index) else { return None };
        offset = next;
        index += 1;
    }
    Some(offset)
}

fn context_push_end<A: Sil, Id: Copy, E>(
    syntax: &A,
    products: &impl Products<Id, E, A::E>,
    id: Id,
    script: &[u8],
    offset: usize,
    index: usize,
) -> Option<usize> {
    let Some(arg) = products.context_arg(id, index) else { return None };
    let Some(payload) = bytes(syntax, arg) else { return None };
    let Some(push) = products.data_push(&payload) else { return None };
    let Some(next) = checked_span_end(script.len(), offset, push.len()) else { return None };
    if script[offset..next] == push[..] { Some(next) } else { None }
}

fn matches_frame(receipt: Receipt<'_>, prefix: &[u8], suffix: &[u8], hash: &[u8; 32]) -> bool {
    receipt.prefix == prefix && receipt.suffix == suffix && &receipt.hash == hash
}
