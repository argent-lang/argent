//! Preservation of leading, pure requirements on entry parameters.
//! Decide scope from the authored AST only. A missing or unrecognized target
//! can never remove a source obligation.
use argent_validator::expression::{Expr as Tree, Op, equivalent};
use silverscript_lang::ast::{FunctionAst, UnaryOp};

use super::{BinaryOp, Expr, ExprKind, Sil, preserves};
use crate::compiler::syntax::{AuthoredEntryStatement, EntryDecl, ParamDecl};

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

fn project(expr: &Expr<'_>, params: &[ParamDecl], source: bool) -> Option<Tree> {
    let child = |e| project(e, params, source).map(Box::new);
    Some(match &expr.kind {
        ExprKind::Identifier(name) => {
            Tree::Param(params.iter().position(|p| p.name == *name && scalar(p).is_some())?.try_into().ok()?)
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
        let Some(lhs) = project(expr, params, true) else { continue };
        loop {
            let Some(stmt) = statements.next() else { return false };
            if !preserves(stmt, "") || params.iter().any(|p| !preserves(stmt, &p.name)) {
                return false;
            }
            if let Sil::Require { expr, .. } = stmt
                && let Some(rhs) = project(expr, params, false)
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
    use super::{AppCompilationContext, CompiledActors, ContractAst, PathBuf, SourceSet, default_route_planner, parse_contract_ast};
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
    let sources = SourceSet::discover_inline(PathBuf::from("gate.ag"), source.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let (_, entry) = model.entries_in_app_order().next().unwrap();
            let authored = model.resolution.entry_body(entry.id)?;
            let accepts = |contract: &ContractAst<'_>| {
                let target = contract.functions.iter().find(|f| f.entrypoint).unwrap();
                check(entry.source(), authored, target, model.dispatch.has_bus)
            };
            let compiled = CompiledActors::from_model(&model)?;
            let original = compiled.format_actor(entry.id.actor)?;
            println!("{original}");
            assert!(accepts(compiled.contract(entry.id.actor)?));
            assert!(accepts(&parse_contract_ast(&original).unwrap()));
            for (from, to) in [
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
            ] {
                let changed = original.replacen(from, to, 1);
                assert_ne!(original, changed);
                assert!(!accepts(&parse_contract_ast(&changed).unwrap()), "accepted {changed}");
                println!("rejected {from} -> {to}");
            }
            Ok(())
        })
        .unwrap();
}
