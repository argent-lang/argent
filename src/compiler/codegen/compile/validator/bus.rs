//! Read authored dispatch bindings and the artifact codec's method layout.

use argent_validator::check::bus::{Dispatch, Method};

use crate::compiler::model::AppCompilationContext;
use crate::compiler::resolve::Binding;
use crate::compiler::syntax::AuthoredEntryStatement;
use crate::compiler::syntax::node::{ChildEdge, RootSlot, SourceNodeCursor};

impl<'i> Dispatch for AppCompilationContext<'i> {
    type Auth = AuthoredEntryStatement<'i>;

    fn authored(&self, entry: &Self::EntryModel) -> Option<&[Self::Auth]> {
        self.resolution.entry_body(entry.id).ok()
    }

    fn method_at(&self, entry: &Self::EntryModel, position: usize) -> Option<Method> {
        let site = SourceNodeCursor::new(entry.id.actor, RootSlot::Entry(entry.id.index))
            .child(ChildEdge::Body)
            .child(ChildEdge::Statement(position))
            .child(ChildEdge::CallTarget);
        let resolution = self.resolution;
        let target = resolution.nodes().find(&site.address)?;
        let Binding::InterfaceMethod { interface, index } = resolution.bindings(entry.id.actor).sites.get(&target)? else {
            return None;
        };
        // Re-derive the frame and selector from the bound declaration's codec schema.
        let layout = self.types.dispatch_methods.get(&(*interface, *index))?.schema.layout().ok()?;
        Some(Method { method_id: layout.method_id, push_header: layout.push_header, statement_len: layout.statement_len })
    }

    fn method_ids(&self) -> Vec<Option<[u8; 32]>> {
        let mut ids: Vec<_> =
            self.types.dispatch_methods.values().map(|method| method.schema.layout().ok().map(|layout| layout.method_id)).collect();
        ids.sort_unstable();
        ids
    }
}
