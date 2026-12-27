//! Which actor must a consumed input prove? Resolve the actor from
//! the declaration, separately from the backend's input plan. This checks
//! operand provenance up to the named template or fixed script. The value
//! of that binding still needs a separate routing or constant proof.
use silverscript_lang::ast::{BinaryOp, Expr, ExprKind, IndexedIntrospectionKind, Statement, UnarySuffixKind};

use super::{active, unary_call};
use crate::compiler::codegen::sil::{
    fixed_actor_spk_name, hidden_template_name, hidden_witness_prefix_len_name, hidden_witness_prefix_name,
    hidden_witness_suffix_len_name, hidden_witness_suffix_name,
};
use crate::compiler::model::{AppCompilationContext, EntryModel};

pub(super) enum Identity<'a> {
    FixedSelf,
    Fixed(&'a str),
    Singleton,
    Template(&'a str),
}

fn local(expr: &Expr<'_>, name: &str) -> bool {
    matches!(&expr.kind, ExprKind::Identifier(id) if id == name)
}

fn length_of(expr: &Expr<'_>, name: &str) -> bool {
    matches!(&expr.kind, ExprKind::UnarySuffix { source, kind: UnarySuffixKind::Length, .. } if local(source, name))
}

fn spk<'a, 'i>(expr: &'a Expr<'i>) -> Option<&'a Expr<'i>> {
    let ExprKind::IndexedIntrospection { kind: IndexedIntrospectionKind::InputScriptPubKey, index, .. } = &expr.kind else {
        return None;
    };
    Some(index)
}

impl<'a> Identity<'a> {
    pub(super) fn expected(model: &'a AppCompilationContext<'_>, entry: &EntryModel<'_>, ordinal: usize) -> Option<Self> {
        let owner = entry.id.actor;
        let target = *model.resolution.bindings(owner).entry_consume_targets.get(&(entry.id.index, ordinal))?;
        let name = model.app_actors.name(target)?;
        Some(if model.has_empty_physical_layout(target).ok()? {
            if target == owner { Self::FixedSelf } else { Self::Fixed(name) }
        } else if model.app_actors.is_singleton_actor_self_target(owner, target) {
            Self::Singleton
        } else {
            Self::Template(name)
        })
    }

    pub(super) fn matches(&self, stmt: &Statement<'_>, index: &str, state: &str) -> bool {
        self.matches_read(stmt, index, state, false)
    }

    // Optional ranges can carry template bytes even when there is no first
    // consumed input from which to recover them. In that case the read takes
    // both witness lengths directly. A singleton still needs the named lengths.
    pub(super) fn matches_read(&self, stmt: &Statement<'_>, index: &str, state: &str, optional: bool) -> bool {
        match stmt {
            Statement::VariableDefinition { name, expr: Some(expr), .. } if name == state => {
                let ExprKind::Call { name, args, .. } = &expr.kind else { return false };
                match (self, name.as_str(), args.as_slice()) {
                    (Self::Singleton, "readInputState", [i]) => local(i, index),
                    (Self::Template(actor), "readInputStateWithTemplate", [i, prefix, suffix, template]) => {
                        let named = local(prefix, &hidden_witness_prefix_len_name(actor))
                            && local(suffix, &hidden_witness_suffix_len_name(actor));
                        let direct = optional
                            && length_of(prefix, &hidden_witness_prefix_name(actor))
                            && length_of(suffix, &hidden_witness_suffix_name(actor));
                        local(i, index) && local(template, &hidden_template_name(actor)) && (named || direct)
                    }
                    _ => false,
                }
            }
            Statement::Require { expr, .. } => {
                let ExprKind::Binary { op: BinaryOp::Eq, left, right } = &expr.kind else { return false };
                spk(left).is_some_and(|i| local(i, index))
                    && match self {
                        Self::FixedSelf => spk(right).is_some_and(active),
                        Self::Fixed(actor) => unary_call(right, "byte[]").is_some_and(|e| local(e, &fixed_actor_spk_name(actor))),
                        _ => false,
                    }
            }
            _ => false,
        }
    }
}
