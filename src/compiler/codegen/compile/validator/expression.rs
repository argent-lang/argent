//! Project an authored require and its lowered Sil counterpart to the same
//! expression vocabulary. This test case has only parameters, no local bindings.

use argent_validator::expression::{Expr as Tree, Op, equivalent};
use silverscript_lang::ast::UnaryOp;

use super::{
    AppCompilationContext, BinaryOp, CompiledActors, ContractAst, Expr, ExprKind, PathBuf, Sil, SourceSet, default_route_planner,
    parse_contract_ast,
};
use crate::compiler::syntax::{AuthoredEntryStatement, EntryDecl, ParamDecl};

fn project(expr: &Expr<'_>, params: &[ParamDecl]) -> Option<Tree> {
    let child = |e| project(e, params).map(Box::new);
    Some(match &expr.kind {
        ExprKind::Identifier(name) => Tree::Param(params.iter().position(|p| p.name == *name)?.try_into().ok()?),
        ExprKind::Int(n) => Tree::Int(*n),
        ExprKind::Bool(b) => Tree::Bool(*b),
        ExprKind::Unary { op: UnaryOp::Not, expr } => Tree::Not(child(expr)?),
        ExprKind::Binary { op, left, right } => {
            let op = match op {
                BinaryOp::And => Op::And,
                BinaryOp::Or => Op::Or,
                BinaryOp::Eq => Op::Eq,
                BinaryOp::Ne => Op::Ne,
                BinaryOp::Gt => Op::Gt,
                BinaryOp::Add => Op::Add,
                _ => return None,
            };
            Tree::Binary(op, child(left)?, child(right)?)
        }
        ExprKind::Call { name, args, .. } => match (name.as_str(), args.as_slice()) {
            ("co_spent", [id]) => Tree::CoSpent(child(id)?),
            ("OpCovInputCount", [id]) => Tree::CovInputCount(child(id)?),
            _ => return None,
        },
        _ => return None,
    })
}

fn check(entry: &EntryDecl, source: &Expr<'_>, sil: &ContractAst<'_>) -> bool {
    let [target] = sil.functions.as_slice() else { return false };
    if !target.entrypoint || entry.name != target.name || entry.params.len() != target.params.len() {
        return false;
    }
    // Bind by slot, rejecting changes to order, names or types.
    for (p, q) in entry.params.iter().zip(&target.params) {
        let ty = match p.ty.name.as_str() {
            "cov_id" => "byte[32]",
            "int" | "bool" => &p.ty.name,
            _ => return false,
        };
        if p.ty.array.is_some() || p.name != q.name || ty != q.type_ref.type_name() {
            return false;
        }
    }
    // This fixture emits none. Its generated output guard precedes the
    // authored requirement. Only the latter expression is under test.
    let [Sil::Require { .. }, Sil::Require { expr, .. }] = target.body.as_slice() else { return false };
    let (Some(lhs), Some(rhs)) = (project(source, &entry.params), project(expr, &entry.params)) else { return false };
    equivalent(&lhs, &rhs)
}

#[test]
fn co_spent_translation() {
    let source = r#"
        actor Gate {
            entry check(int amount, bool flag, cov_id guard, cov_id other) emits none {
                require(amount > 10 && (flag || guard.co_spent()));
            }
        }
        app Test { actor Gate; }
    "#;
    let sources = SourceSet::discover_inline(PathBuf::from("gate.ag"), source.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let (_, entry) = model.entries_in_app_order().next().unwrap();
            let [AuthoredEntryStatement::Sil(stmt)] = model.resolution.entry_body(entry.id)? else { panic!("expected one statement") };
            let Sil::Require { expr, .. } = stmt.as_ref() else { panic!("expected require") };
            let compiled = CompiledActors::from_model(&model)?;
            let original = compiled.format_actor(entry.id.actor)?;
            println!("{original}");
            assert!(check(entry.source(), expr, compiled.contract(entry.id.actor)?));
            assert!(check(entry.source(), expr, &parse_contract_ast(&original).unwrap()));
            for (from, to) in [
                ("&&", "||"),
                ("amount > 10", "amount > 11"),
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
                assert!(!check(entry.source(), expr, &parse_contract_ast(&changed).unwrap()), "accepted {changed}");
                println!("rejected {from} -> {to}");
            }
            Ok(())
        })
        .unwrap();
}
