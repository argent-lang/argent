//! Current-covenant input position and fixed size for ordinary entries.
//! Derive requirements from the source and resolved app, never the emission policy.
use argent_validator::groups::{Guards, Inputs, enforces};
use silverscript_lang::ast::{BinaryOp, ExprKind, FunctionAst, Statement as Sil};

use super::{COV, active, covenant, preserves, unary_call};
use crate::compiler::model::{AppCompilationContext, EntryModel};
use crate::compiler::syntax::{ActorDecl, Cardinality, EntryKind};

fn observe(target: &FunctionAst<'_>) -> Guards {
    let mut guards = Guards::default();
    let mut bound = false;
    for stmt in &target.body {
        if let Sil::VariableDefinition { name, type_ref, expr, .. } = stmt
            && name == COV
        {
            bound = type_ref.type_name() == "byte[32]"
                && expr.as_ref().and_then(|e| unary_call(e, "OpInputCovenantId")).is_some_and(active);
            continue;
        }
        if !preserves(stmt, COV) {
            break;
        }
        let Sil::Require { expr, .. } = stmt else { continue };
        if !bound {
            continue;
        }
        let ExprKind::Binary { op: BinaryOp::Eq, left, right } = &expr.kind else { continue };
        if let ExprKind::Int(n) = right.kind
            && unary_call(left, "OpCovInputCount").is_some_and(covenant)
        {
            guards.count = Some(n);
        }
        if active(right)
            && let ExprKind::Call { name, args, .. } = &left.kind
            && name == "OpCovInputIdx"
            && let [id, slot] = args.as_slice()
            && covenant(id)
            && let ExprKind::Int(i) = slot.kind
        {
            guards.slot = Some(i);
        }
    }
    guards
}

pub(super) fn check(model: &AppCompilationContext<'_>, actor: &ActorDecl, entry: &EntryModel<'_>, target: &FunctionAst<'_>) -> bool {
    let source = entry.source();
    if source.kind == EntryKind::Delegate {
        return true;
    }
    let inputs = if !source.consumes.is_empty() {
        let size = if source.consumes.iter().any(|i| matches!(i.cardinality, Cardinality::Range { .. })) {
            None
        } else {
            let Ok(n) = i64::try_from(source.consumes.len() + 1) else { return false };
            Some(n)
        };
        Inputs::Coordinated { size }
    } else if model.is_leader_actor(entry.id.actor) {
        Inputs::Alone
    } else {
        let has_delegate = actor.entries.iter().any(|other| other.kind == EntryKind::Delegate);
        let Some(outputs) = super::outputs::declared(entry) else { return false };
        argent_validator::groups::batchable(has_delegate, &outputs)
    };
    enforces(&inputs, &observe(target))
}

#[test]
fn leader_and_zero_output_positions() {
    use crate::compiler::{codegen::compile::CompiledActors, loader::SourceSet, model::default_route_planner};
    use silverscript_lang::ast::parse_contract_ast;
    use std::path::PathBuf;
    let source = include_str!("../../../../../tests/fixtures/runtime/context_static_actor_spawn/app.ag")
        .replace("entry launch(int amount)", "entry stop() emits none {} entry launch(int amount)");
    let sources = SourceSet::discover_inline(PathBuf::from("launcher.ag"), source).unwrap();
    sources
        .with_resolved(|program| {
            let mut model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let actors = CompiledActors::from_model(&model)?;
            let first = "require(OpCovInputIdx(gen__cov_id, 0) == this.activeInputIndex);";
            let count = "require(OpCovInputCount(gen__cov_id) == 2);";
            let alone = "require(OpCovInputCount(gen__cov_id) == 1);";
            for (name, from, to) in [
                ("launch", count, ""),
                ("launch", count, alone),
                ("launch", first, ""),
                ("launch", first, "require(OpCovInputIdx(gen__cov_id, 1) == this.activeInputIndex);"),
                ("launch", first, "if (false) { require(OpCovInputIdx(gen__cov_id, 0) == this.activeInputIndex); }"),
                ("stop", alone, ""),
                ("discard", first, ""),
                ("discard", "OpInputCovenantId(this.activeInputIndex)", "OpInputCovenantId(0)"),
            ] {
                let (actor, entry) = model.entries_in_app_order().find(|(_, e)| e.source().name == name).unwrap();
                let original = actors.format_actor(entry.id.actor)?;
                let (head, body) = original.split_at(original.find(&format!("entry {name}(")).unwrap());
                let changed = format!("{head}{}", body.replacen(from, to, 1));
                assert_ne!(original, changed);
                for (text, expected) in [(&original, true), (&changed, false)] {
                    let contract = parse_contract_ast(text).unwrap();
                    let function = contract.functions.iter().find(|f| f.name == name && f.entrypoint).unwrap();
                    assert_eq!(check(&model, actor, entry, function), expected, "{name}: {from} -> {to}");
                }
            }
            model.dispatch.has_bus = true;
            assert!(CompiledActors::from_model(&model).err().unwrap().to_string().contains("dispatch bus"));
            model.dispatch.has_bus = false;
            model.leader_for.clear();
            assert!(CompiledActors::from_model(&model).err().unwrap().to_string().contains("leader role"));
            Ok(())
        })
        .unwrap();
}
