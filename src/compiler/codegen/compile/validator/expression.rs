//! Preservation of leading, pure requirements on parameters and handle values.
//! Decide scope from the authored AST only. A missing or unrecognized target
//! can never remove a source obligation.
use argent_validator::expression::{Expr as Tree, Op, equivalent};
use silverscript_lang::ast::{FunctionAst, IndexedIntrospectionKind as Read, UnaryOp};

use super::{BinaryOp, Expr, ExprKind, Sil, active, preserves};
use crate::compiler::codegen::sil::{hidden_input_idx_name, hidden_output_idx_name};
use crate::compiler::syntax::{AuthoredEntryStatement, Cardinality, EmitSpec, EntryDecl, ParamDecl, word};

fn scalar(p: &ParamDecl) -> Option<&str> {
    if p.ty.array.is_some() {
        return None;
    }
    match p.ty.name.as_str() {
        "int" | "bool" => Some(&p.ty.name),
        "cov_id" | "p2sh" => Some("byte[32]"),
        _ => None,
    }
}

// Use declaration slots even after a range. The peers and outputs checks
// establish where these handles point, independently of the expression.
fn amount(entry: &EntryDecl, name: &str, read: Option<Read>) -> Option<Tree> {
    let matches = |handle: &str, kind: Read| match read {
        None => name == handle,
        Some(actual) if actual == kind => {
            if kind == Read::InputValue {
                name == hidden_input_idx_name(handle)
            } else {
                name == hidden_output_idx_name(handle)
            }
        }
        _ => false,
    };
    if read.is_none() && name == word::SELF {
        return Some(Tree::InputValue(0));
    }
    if let Some(i) = entry.consumes.iter().position(|h| h.cardinality == Cardinality::One && matches(&h.name, Read::InputValue)) {
        return Some(Tree::InputValue((i + 1).try_into().ok()?));
    }
    let i = match &entry.emits {
        EmitSpec::DynamicScript { name } if matches(name, Read::OutputValue) => 0,
        EmitSpec::Outputs(outputs) => {
            outputs.iter().position(|h| h.cardinality == Cardinality::One && matches(&h.name, Read::OutputValue))?
        }
        _ => return None,
    };
    Some(Tree::OutputValue(i.try_into().ok()?))
}

fn project(expr: &Expr<'_>, entry: &EntryDecl, source: bool) -> Option<Tree> {
    let params = &entry.params;
    let child = |e| project(e, entry, source).map(Box::new);
    Some(match &expr.kind {
        ExprKind::Identifier(name) => {
            Tree::Param(params.iter().position(|p| p.name == *name && scalar(p).is_some())?.try_into().ok()?)
        }
        ExprKind::FieldAccess { source: object, field, .. } if source && field == word::VALUE => {
            let ExprKind::Identifier(name) = &object.kind else { return None };
            amount(entry, name, None)?
        }
        ExprKind::IndexedIntrospection { kind, index, .. } if !source => {
            if *kind == Read::InputValue && active(index) {
                Tree::InputValue(0)
            } else {
                let ExprKind::Identifier(name) = &index.kind else { return None };
                amount(entry, name, Some(*kind))?
            }
        }
        ExprKind::Int(n) => Tree::Int(*n),
        ExprKind::Bool(b) => Tree::Bool(*b),
        ExprKind::Unary { op: UnaryOp::Not, expr } => Tree::Not(child(expr)?),
        ExprKind::Binary { op, left, right } => {
            let op = match op {
                BinaryOp::Or => Op::Or,
                BinaryOp::And => Op::And,
                BinaryOp::BitOr => Op::BitOr,
                BinaryOp::BitXor => Op::BitXor,
                BinaryOp::BitAnd => Op::BitAnd,
                BinaryOp::Eq => Op::Eq,
                BinaryOp::Ne => Op::Ne,
                BinaryOp::Lt => Op::Lt,
                BinaryOp::Le => Op::Le,
                BinaryOp::Gt => Op::Gt,
                BinaryOp::Ge => Op::Ge,
                BinaryOp::Add => Op::Add,
                BinaryOp::Sub => Op::Sub,
                BinaryOp::Mul => Op::Mul,
                BinaryOp::Div => Op::Div,
                BinaryOp::Mod => Op::Mod,
            };
            Tree::Binary(op, child(left)?, child(right)?)
        }
        ExprKind::Call { name, args, .. } => match (name.as_str(), args.as_slice()) {
            ("co_spent", [id]) if source => Tree::CoSpent(child(id)?),
            ("OpCovInputCount", [id]) if !source => Tree::CovInputCount(child(id)?),
            _ => return None,
        },
        _ => return None,
    })
}

// A run of source requirements becomes a subsequence of unconditional
// requirements. Additional guards may be generated ahead of them. A successful
// run must reach the matches with the original parameter values still intact.
pub(super) fn check(entry: &EntryDecl, authored: &[AuthoredEntryStatement<'_>], target: &FunctionAst<'_>, has_bus: bool) -> bool {
    let params = &entry.params;
    // Authored parameters follow the optional dispatch bus. Other witnesses
    // follow all authored slots. Complex types are outside this check.
    for (i, p) in params.iter().enumerate() {
        let Some(ty) = scalar(p) else { continue };
        let Some(q) = target.params.get(usize::from(has_bus) + i) else { return false };
        if p.name != q.name || q.type_ref.type_name() != ty {
            return false;
        }
    }

    let mut statements = target.body.iter();
    for source in authored {
        let AuthoredEntryStatement::Sil(stmt) = source else { break };
        let Sil::Require { expr, .. } = stmt.as_ref() else { break };
        let Some(lhs) = project(expr, entry, true) else { continue };
        loop {
            let Some(stmt) = statements.next() else { return false };
            if !preserves(stmt, "") || params.iter().any(|p| !preserves(stmt, &p.name)) {
                return false;
            }
            if let Sil::Require { expr, .. } = stmt
                && let Some(rhs) = project(expr, entry, false)
                && equivalent(&lhs, &rhs)
            {
                break;
            }
        }
    }
    true
}

#[test]
fn co_spent_translation() {
    let source = r#"
        actor Gate {
            entry check(int amount, bool flag, cov_id guard, cov_id other) emits none {
                require(amount > 10 && (flag || guard.co_spent()));
                require(amount - 3 <= 5 * (amount / 2));
                require(amount % 7 >= 0);
            }
        }
        app Test { actor Gate; }
    "#;
    verify(
        source,
        "check",
        &[
            ("&&", "||"),
            ("require(amount", "amount = 20; require(amount"),
            ("require(amount", "if (false) require(amount"),
            ("require(amount", "require(unknown(amount) && amount"),
            ("amount > 10", "amount > 11"),
            ("amount - 3", "amount + 3"),
            ("<= 5", "< 5"),
            ("amount / 2", "amount * 2"),
            ("amount % 7", "amount / 7"),
            ("amount > 10", "amount < 10"),
            ("flag ||", "!flag ||"),
            ("byte[32] guard, byte[32] other", "byte[32] other, byte[32] guard"),
            ("OpCovInputCount(guard)", "OpCovInputCount(other)"),
            ("OpCovInputCount(guard) > 0", "OpCovInputCount(guard) > 1"),
            ("OpCovInputCount(guard) > 0", "true"),
            ("OpCovInputCount(guard) > 0", "OpCovInputCount(guard) != 0"),
        ],
    );
}

#[test]
fn value_reads_use_the_same_handles() {
    let vault = include_str!("../../../../../examples/open_lineage/vault_v1.ag");
    for entry in ["rotate", "upgrade"] {
        verify(
            vault,
            entry,
            &[
                ("tx.inputs[this.activeInputIndex].value", "tx.inputs[0].value"),
                ("tx.outputs[gen__next_output_idx].value", "tx.inputs[gen__next_output_idx].value"),
                ("tx.outputs[gen__next_output_idx].value", "tx.outputs[0].value"),
            ],
        );
    }
    let counter = include_str!("../../../../../tests/fixtures/emit/single_actor_self_consume/app.ag")
        .replace("CounterState copied =", "require(next.value == self.value + other.value); CounterState copied =")
        .replace("unrestricted(next.value);", "");
    verify(
        &counter,
        "merge",
        &[
            ("tx.inputs[gen__other_input_idx].value", "tx.inputs[this.activeInputIndex].value"),
            ("tx.inputs[this.activeInputIndex].value", "tx.inputs[gen__other_input_idx].value"),
        ],
    );
}

#[cfg(test)]
fn verify(source: &str, name: &str, edits: &[(&str, &str)]) {
    use super::{AppCompilationContext, CompiledActors, ContractAst, PathBuf, SourceSet, default_route_planner, parse_contract_ast};
    let sources = SourceSet::discover_inline(PathBuf::from("gate.ag"), source.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let (_, entry) = model.entries_in_app_order().find(|(_, e)| e.source().name == name).unwrap();
            let authored = model.resolution.entry_body(entry.id)?;
            let accepts = |contract: &ContractAst<'_>| {
                let target = contract.functions.iter().find(|f| f.entrypoint && f.name == name).unwrap();
                check(entry.source(), authored, target, model.dispatch.has_bus)
            };
            let compiled = CompiledActors::from_model(&model)?;
            let original = compiled.format_actor(entry.id.actor)?;
            println!("{original}");
            assert!(accepts(compiled.contract(entry.id.actor)?));
            assert!(accepts(&parse_contract_ast(&original).unwrap()));
            let (head, body) = original.split_at(original.find(&format!("entry {name}(")).unwrap());
            for &(from, to) in edits {
                let changed = format!("{head}{}", body.replacen(from, to, 1));
                assert_ne!(original, changed);
                assert!(!accepts(&parse_contract_ast(&changed).unwrap()), "accepted {changed}");
                println!("rejected {from} -> {to}");
            }
            Ok(())
        })
        .unwrap();
}
