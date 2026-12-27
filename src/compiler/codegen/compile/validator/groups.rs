//! Supply the resolved actor role and source entries for the covenant group check.

use silverscript_lang::ast::FunctionAst;

use super::reader::Reader;
use crate::compiler::model::{AppCompilationContext, EntryModel};
use crate::compiler::syntax::ActorDecl;

pub(super) fn check(model: &AppCompilationContext<'_>, actor: &ActorDecl, entry: &EntryModel<'_>, target: &FunctionAst<'_>) -> bool {
    argent_validator::check::groups::check(
        &Reader::default(),
        entry.source(),
        entry,
        &actor.entries,
        model.is_leader_actor(entry.id.actor),
        target,
    )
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
