//! Read binding syntax and static actor resolution for the binding check.

use argent_validator::ast::{self, Sil};
use argent_validator::check::bind::{Identity, Syntax};
use silverscript_lang::ast::{Expr, ExprKind, Statement, TypeBase};

use super::reader::Reader;
use crate::compiler::codegen::sil::fixed_actor_spk_name;
use crate::compiler::model::{AppCompilationContext, StaticActorId, link::LinkedActorId};
use crate::compiler::resolve::{Binding, ResolvedName};
use crate::compiler::syntax::{
    node::{EntryId, RootSlot},
    source::Origin,
};

pub(super) struct BindingReader<'m, 'i> {
    reader: Reader<'i>,
    model: &'m AppCompilationContext<'i>,
    entry: EntryId,
}

impl<'m, 'i> BindingReader<'m, 'i> {
    pub(super) fn new(model: &'m AppCompilationContext<'i>, entry: EntryId) -> Self {
        Self { reader: Reader::default(), model, entry }
    }
}

impl<'i> Sil for BindingReader<'_, 'i> {
    type S = Statement<'i>;
    type E = Expr<'i>;

    fn stmt<'a>(&self, stmt: &'a Self::S) -> ast::Stmt<'a, Self::S, Self::E> {
        self.reader.stmt(stmt)
    }

    fn expr<'a>(&self, expr: &'a Self::E) -> ast::Expr<'a, Self::E> {
        self.reader.expr(expr)
    }

    fn write_name<'a>(&self, stmt: &'a Self::S, index: usize) -> Option<&'a [u8]> {
        self.reader.write_name(stmt, index)
    }
}

impl Syntax for BindingReader<'_, '_> {
    fn custom_type<'a>(&self, stmt: &'a Self::S) -> Option<&'a [u8]> {
        let Statement::VariableDefinition { type_ref, .. } = stmt else { return None };
        match (&type_ref.base, type_ref.array_dims.as_slice()) {
            (TypeBase::Custom(name), []) => Some(name.as_bytes()),
            _ => None,
        }
    }

    fn constructor<'a>(&self, expr: &'a Self::E) -> Option<(&'a [u8], &'a [Self::E])> {
        let ExprKind::New { name, args, .. } = &expr.kind else { return None };
        Some((name.as_bytes(), args))
    }

    fn identity(&self, expr: &Self::E) -> Option<Identity> {
        let resolution = self.model.resolution;
        let actor = resolution.bindings(self.entry.actor).sites.iter().find_map(|(id, binding)| {
            let Binding::StaticP2shActor(actor) = binding else { return None };
            let node = resolution.nodes().node(*id);
            let Origin::Authored { start, end, .. } = node.origin else { return None };
            (node.address.root == RootSlot::Entry(self.entry.index) && start == expr.span.start() && end == expr.span.end())
                .then_some(*actor)
        });
        let target = match actor {
            Some(ResolvedName::Declaration(id)) => StaticActorId::InApp(id),
            Some(ResolvedName::AppMember(member)) => StaticActorId::Linked(LinkedActorId::from_member(member, resolution)),
            Some(ResolvedName::Module(_)) => return None,
            None => return Some(Identity::Dynamic),
        };
        let reference = self.model.static_actor_reference(&target).ok()?;
        Some(Identity::Fixed(fixed_actor_spk_name(&reference).into_bytes()))
    }
}

#[cfg(test)]
pub(crate) fn check<'a, 'i>(
    model: &AppCompilationContext<'i>,
    entry: EntryId,
    source: &'a Statement<'i>,
    target: &'a [Statement<'i>],
    offset: usize,
) -> Option<argent_validator::check::bind::Checked<'a, Expr<'i>>> {
    argent_validator::check::bind::check(&BindingReader::new(model, entry), source, target, offset)
}
