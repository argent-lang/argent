//! Validate the first physical bus argument and the unconditional prefix
//! check. Only source resolution and the artifact codec supply expectations.

use argent_artifact::dispatch::{BUS_PARAMETER, DispatchLayout, bus_parameter_name};
use argent_validator::bus;
use silverscript_lang::ast::{ArrayDim, BinaryOp, Expr, ExprKind, FunctionAst, Statement as Sil, TypeBase};

use super::{active, unary_call};
use crate::compiler::model::{AppCompilationContext, EntryModel};
use crate::compiler::resolve::Binding;
use crate::compiler::syntax::AuthoredEntryStatement;
use crate::compiler::syntax::node::{ChildEdge, RootSlot, SourceNodeCursor};

struct Source {
    parameter: String,
    layout: Option<DispatchLayout>,
}

// Resolve the authored serve site directly. The ordinal only names the ABI
// parameter. The bytes and width come from the declaration's codec schema.
fn source(model: &AppCompilationContext<'_>, entry: &EntryModel<'_>) -> Option<Source> {
    let body = model.resolution.entry_body(entry.id).ok()?;
    let mut serves = body.iter().enumerate().filter(|(_, s)| matches!(s, AuthoredEntryStatement::Serve { .. }));
    let Some((pos, _)) = serves.next() else {
        return Some(Source { parameter: BUS_PARAMETER.to_owned(), layout: None });
    };
    if serves.next().is_some() {
        return None;
    }
    let site = SourceNodeCursor::new(entry.id.actor, RootSlot::Entry(entry.id.index))
        .child(ChildEdge::Body)
        .child(ChildEdge::Statement(pos))
        .child(ChildEdge::CallTarget);
    let target = model.resolution.nodes().find(&site.address)?;
    let Binding::InterfaceMethod { interface, index } = model.resolution.bindings(entry.id.actor).sites.get(&target)? else {
        return None;
    };
    let key = (*interface, *index);
    let layout = model.types.dispatch_methods.get(&key)?.schema.layout().ok()?;
    let parameter = bus_parameter_name(model.dispatch.method_ordinal(&model.types, key));
    Some(Source { parameter, layout: Some(layout) })
}

fn bytes(expr: &Expr<'_>) -> Option<Vec<u8>> {
    let ExprKind::Array { type_ref, values, .. } = &expr.kind else { return None };
    if type_ref.base != TypeBase::Byte || type_ref.array_dims.as_slice() != [ArrayDim::Fixed(values.len())] {
        return None;
    }
    values
        .iter()
        .map(|value| match value.kind {
            ExprKind::Byte(byte) => Some(byte),
            _ => None,
        })
        .collect()
}

fn equality<'a, 'i>(stmt: &'a Sil<'i>) -> Option<(&'a Expr<'i>, &'a Expr<'i>)> {
    let Sil::Require { expr, .. } = stmt else { return None };
    let ExprKind::Binary { op: BinaryOp::Eq, left, right } = &expr.kind else { return None };
    Some((unary_call(left, "byte[]")?, unary_call(right, "byte[]")?))
}

fn frame(source: &Source, target: &FunctionAst<'_>) -> Option<bool> {
    let (read, push) = equality(target.body.first()?)?;
    let ExprKind::Call { name, args, .. } = &read.kind else { return None };
    let [input, start, end] = args.as_slice() else { return None };
    let (ExprKind::Int(start), ExprKind::Int(end)) = (&start.kind, &end.kind) else { return None };
    let ExprKind::Binary { op: BinaryOp::Add, left, right } = &push.kind else { return None };
    let literal = bytes(left)?;
    let first = target.params.first()?;
    let bound = first.type_ref.type_name() == "byte[]"
        && first.name == source.parameter
        && target.params[1..].iter().all(|p| p.name != first.name)
        && matches!(&right.kind, ExprKind::Identifier(id) if id == &first.name);
    let (header, width) = match &source.layout {
        Some(layout) => (layout.push_header.as_slice(), layout.statement_len.try_into().ok()?),
        None => (&[0][..], 0),
    };
    Some(name == "OpTxInputScriptSigSubstr" && bus::frame(header, width, &literal, active(input), bound, *start, *end))
}

// The selector immediately follows the prefix check or the service's two
// leader-guard statements. Neither may write the bus before its slice is read.
fn selector(source: &Source, target: &FunctionAst<'_>) -> Option<bool> {
    let Some(layout) = &source.layout else { return Some(true) };
    let guard = match target.body.as_slice() {
        [_, stmt @ Sil::Require { .. }, ..] => stmt,
        [_, Sil::VariableDefinition { name, .. }, Sil::Require { .. }, stmt, ..] if name != &source.parameter => stmt,
        _ => return None,
    };
    let (slice, expected) = equality(guard)?;
    let ExprKind::Slice { source: bus, start, end, .. } = &slice.kind else { return None };
    let (ExprKind::Int(start), ExprKind::Int(end)) = (&start.kind, &end.kind) else { return None };
    let first = matches!(&bus.kind, ExprKind::Identifier(id) if id == &source.parameter);
    Some(bus::selector(&layout.method_id, &bytes(expected)?, first, *start, *end))
}

pub(super) fn check(model: &AppCompilationContext<'_>, entry: &EntryModel<'_>, target: &FunctionAst<'_>) -> bool {
    let disabled =
        model.app_actors.iter_with_ids().all(|(actor, _)| model.actor_by_decl(actor).is_ok_and(|a| a.implements.is_empty()));
    disabled || source(model, entry).is_some_and(|s| frame(&s, target) == Some(true) && selector(&s, target) == Some(true))
}

#[cfg(test)]
fn exercise(source: &str, edits: &[(&str, &str)]) {
    use super::super::CompiledActors;
    use crate::compiler::loader::SourceSet;
    use crate::compiler::model::default_route_planner;
    use silverscript_lang::ast::{ContractAst, parse_contract_ast};
    use std::path::PathBuf;

    let sources = SourceSet::discover_inline(PathBuf::from("app.ag"), source.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let compiled = CompiledActors::from_model(&model)?;
            let mut tested_service = false;
            for (id, _) in model.app_actors.iter_with_ids() {
                let accepts = |contract: &ContractAst<'_>| {
                    model.entries_in_app_order().filter(|(_, e)| e.id.actor == id).all(|(_, e)| {
                        let target = contract.functions.iter().find(|f| f.name == e.source().name).unwrap();
                        check(&model, e, target)
                    })
                };
                let sil = compiled.format_actor(id)?;
                assert!(accepts(compiled.contract(id)?), "retained {sil}");
                assert!(accepts(&parse_contract_ast(&sil).unwrap()), "reparsed {sil}");
                if compiled.contract(id)?.name == "Service" {
                    tested_service = true;
                    for &(from, to) in edits {
                        let changed = sil.replacen(from, to, 1);
                        assert_ne!(changed, sil, "missing {from}");
                        assert!(!accepts(&parse_contract_ast(&changed).unwrap()), "accepted {from} -> {to}");
                    }
                }
            }
            assert!(tested_service);
            Ok(())
        })
        .unwrap();
}

#[test]
fn bus_translation() {
    let source = r#"
        interface Fee { fn quote(int amount) -> int; }
        actor Service implements Fee {
            entry settle(int check) emits none {
                serve Fee::quote as |amount| => amount + check;
            }
            entry admin(int check) emits none { require(check == 1); }
        }
        actor Sibling { entry stop() emits none {} }
        app Test { actor Service; actor Sibling; }
    "#;
    exercise(
        source,
        &[
            ("byte[] gen__dispatch_bus_0, int check", "int check, byte[] gen__dispatch_bus_0"),
            ("byte[] gen__dispatch_bus_0", "byte[48] gen__dispatch_bus_0"),
            ("byte[] gen__dispatch_bus_0", "byte[] gen__dispatch_bus_0, byte[] gen__dispatch_bus_0"),
            ("this.activeInputIndex, 0, 49", "0, 0, 49"),
            ("this.activeInputIndex, 0, 49", "this.activeInputIndex, 1, 49"),
            ("this.activeInputIndex, 0, 49", "this.activeInputIndex, 0, 50"),
            ("OpTxInputScriptSigSubstr(", "otherReader("),
            ("byte[1](0x30)", "byte[2](0x4c30)"),
            ("+ gen__dispatch_bus_0)", "+ other)"),
            ("gen__dispatch_bus_0.slice(0, 32)", "other.slice(0, 32)"),
            ("gen__dispatch_bus_0.slice(0, 32)", "gen__dispatch_bus_0.slice(1, 32)"),
            ("gen__dispatch_bus_0.slice(0, 32)", "gen__dispatch_bus_0.slice(0, 31)"),
            ("gen__dispatch_bus_0.slice(0, 32)", "gen__dispatch_bus_0.slice(0, 33)"),
            // Flip the final bit of Fee::quote to catch a truncated ID check.
            ("c861a5bf)", "c861a5be)"),
            ("byte[1](0x00)", "byte[1](0x01)"),
            ("this.activeInputIndex, 0, 1", "this.activeInputIndex, 0, 0"),
            ("byte[] gen__dispatch_bus, int check", "int check, byte[] gen__dispatch_bus"),
        ],
    );
}

#[test]
fn bus_translation_push_header_boundaries() {
    for width in [75, 76, 255, 256, 65_535, 65_536] {
        let bytes = width - 33;
        let source = format!(
            r#"
            interface Probe {{ fn probe(byte[{bytes}] data) -> bool; }}
            state StateData {{ int nonce; }}
            actor Service owns StateData implements Probe {{
                entry call() emits none {{ serve Probe::probe as |data| => false; }}
            }}
            app Test {{ actor Service; }}
        "#
        );
        exercise(&source, &[]);
    }
}
