//! Verify the delegate prelude against its declared leader.

use argent_validator::check::delegate;
use silverscript_lang::ast::FunctionAst;

use super::reader::Reader;
use crate::compiler::model::{AppCompilationContext, EntryModel};

#[cfg(test)]
use crate::compiler::syntax::EntryKind;

pub(super) fn check(model: &AppCompilationContext<'_>, entry: &EntryModel<'_>, target: &FunctionAst<'_>) -> bool {
    delegate::check(&Reader::default(), model, entry.source(), entry, target)
}

#[cfg(test)]
fn check_variants(source: &str, changes: &[(&str, &str)]) {
    use std::path::PathBuf;

    use super::super::CompiledActors;
    use crate::compiler::loader::SourceSet;
    use crate::compiler::model::{AppCompilationContext, default_route_planner};
    use silverscript_lang::ast::{ContractAst, parse_contract_ast};

    let sources = SourceSet::discover_inline(PathBuf::from("app.ag"), source.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let compiled = CompiledActors::from_model(&model)?;
            let (_, entry) = model.entries_in_app_order().find(|(_, e)| e.source().kind == EntryKind::Delegate).unwrap();
            let accepts = |contract: &ContractAst<'_>| {
                let target = contract.functions.iter().find(|f| f.name == entry.source().name).unwrap();
                check(&model, entry, target)
            };
            let original = compiled.format_actor(entry.id.actor)?;
            assert!(accepts(compiled.contract(entry.id.actor)?));
            assert!(accepts(&parse_contract_ast(&original).unwrap()));

            for &(from, to) in changes {
                let changed = original.replacen(from, to, 1);
                assert_ne!(changed, original);
                assert!(!accepts(&parse_contract_ast(&changed).unwrap()), "accepted replacement of {from} by {to}");
            }
            Ok(())
        })
        .unwrap();
}

#[test]
fn delegate_translation_read_shapes() {
    let same = r#"
        state Cell { int nonce; }
        actor Batch owns Cell {
            entry merge() consumes { item: Batch, } emits none {}
            delegate accept() consumes { lead: Batch, } {}
        }
        app Test { actor Batch; }
    "#;
    check_variants(same, &[("readInputState(gen__lead_input_idx)", "readInputState(this.activeInputIndex)")]);
    let fixed = r#"
        actor Master { entry burn() emits none {} }
        actor Worker { delegate assist() consumes { lead: Master, } {} }
        app Test { actor Master; actor Worker; }
    "#;
    check_variants(
        fixed,
        &[("gen__master_fixed_spk)", "gen__wrong_fixed_spk)"), ("tx.inputs[gen__lead_input_idx]", "tx.inputs[this.activeInputIndex]")],
    );
    let fixed_self = r#"
        actor Batch {
            entry merge() consumes { item: Batch, } emits none {}
            delegate accept() consumes { lead: Batch, } {}
        }
        app Test { actor Batch; }
    "#;
    check_variants(fixed_self, &[("tx.inputs[gen__lead_input_idx]", "tx.inputs[this.activeInputIndex]")]);
}

#[test]
fn delegate_translation() {
    let source = include_str!("../../../../../tests/fixtures/runtime/context_static_actor_spawn/app.ag");
    let count = "require(OpCovInputCount(gen__cov_id) >= 2);";
    let position = "require(OpCovInputIdx(gen__cov_id, 0) != this.activeInputIndex);";
    let binding = "gen__launcher_input_idx = OpCovInputIdx(gen__cov_id, 0)";
    let zero = "require(OpAuthOutputCount(this.activeInputIndex) == 0);";
    check_variants(
        source,
        &[
            ("OpInputCovenantId(this.activeInputIndex)", "OpInputCovenantId(0)"),
            (count, ""),
            (count, "require(OpCovInputCount(gen__cov_id) >= 1);"),
            (position, "require(OpCovInputIdx(gen__cov_id, 1) != this.activeInputIndex);"),
            (position, "require(OpCovInputIdx(gen__cov_id, 0) == this.activeInputIndex);"),
            (position, "require(this.activeInputIndex != 0);"),
            (position, "if (false) { require(OpCovInputIdx(gen__cov_id, 0) != this.activeInputIndex); }"),
            (position, "gen__cov_id = OpInputCovenantId(0); require(OpCovInputIdx(gen__cov_id, 0) != this.activeInputIndex);"),
            (binding, "gen__launcher_input_idx = OpCovInputIdx(gen__cov_id, 1)"),
            (binding, "gen__launcher_input_idx = this.activeInputIndex"),
            (binding, "gen__other_input_idx = OpCovInputIdx(gen__cov_id, 0)"),
            ("gen__launcher_input_idx,", "this.activeInputIndex,"),
            ("gen__launcher_state =", "gen__wrong_state ="),
            ("readInputStateWithTemplate(", "unknownRead("),
            ("gen__launcher_template\n", "gen__child_template\n"),
            ("gen__launcher_prefix_len,\n", "gen__wrong_prefix_len,\n"),
            ("Gen__LauncherState gen__launcher_state", "gen__launcher_input_idx = 0; Gen__LauncherState gen__launcher_state"),
            (zero, ""),
            (zero, "require(OpAuthOutputCount(this.activeInputIndex) == 0); gen__launcher_input_idx = 0;"),
            (zero, "require(OpAuthOutputCount(0) == 0);"),
            (zero, "require(OpAuthOutputCount(this.activeInputIndex) == 1);"),
            (zero, "if (false) { require(OpAuthOutputCount(this.activeInputIndex) == 0); }"),
        ],
    );
}
