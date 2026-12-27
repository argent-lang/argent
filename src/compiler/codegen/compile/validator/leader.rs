//! Read source output clauses for the dispatch leader rule.

use argent_validator::check::leader::ForeignOutputs;

use super::Reader;
use crate::compiler::syntax::EntryDecl;

impl ForeignOutputs<EntryDecl> for Reader<'_> {
    fn observes(&self, entry: &EntryDecl) -> usize {
        entry.observes.len()
    }

    fn observed_outputs(&self, entry: &EntryDecl, index: usize) -> usize {
        entry.observes[index].outputs.len()
    }

    fn spawns(&self, entry: &EntryDecl) -> usize {
        entry.spawns.len()
    }

    fn spawned_outputs(&self, entry: &EntryDecl, index: usize) -> usize {
        entry.spawns[index].outputs.len()
    }
}
