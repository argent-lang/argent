//! Read the source and target expression nodes for the validator.

use argent_validator::check::expression;
use silverscript_lang::ast::FunctionAst;

use super::reader::Reader;
use crate::compiler::syntax::{AuthoredEntryStatement, EntryDecl};

pub(super) fn check(entry: &EntryDecl, authored: &[AuthoredEntryStatement<'_>], target: &FunctionAst<'_>, has_bus: bool) -> bool {
    expression::check(&Reader::default(), entry, authored, target, has_bus)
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
