use std::collections::{BTreeMap, BTreeSet};

use argent_validator::check::transition::{Location, Matched, Output, Route, State, check, current_script};
use silverscript_lang::ast::{Expr, ExprKind, Statement};

use super::{AppCompilationContext, CompiledActors, EntryModel, PathBuf, Reader, SourceSet, default_route_planner};
use crate::compiler::codegen::compile::validator::transition::facts;
use crate::compiler::model::link::LinkedDependency;
use crate::compiler::resolve::LocalId;
use crate::compiler::syntax::{AuthoredEntryRoute, AuthoredEntryStatement as Authored, AuthoredSuccessor, word};
use crate::error::Result;

#[test]
fn transition_matches_retained_routes_and_rejects_changed_operands() {
    let fixtures = [
        include_str!("../../../../../../tests/fixtures/emit/single_actor_self_consume/app.ag"),
        include_str!("../../../../../../tests/fixtures/emit/input_template_route_reuse/app.ag"),
        include_str!("../../../../../../tests/fixtures/emit/in_app_observe_routes/app.ag"),
        include_str!("../../../../../../tests/fixtures/emit/entry_range_outputs/app.ag"),
        include_str!("../../../../../../tests/fixtures/emit/entry_range_inputs_outputs/app.ag"),
        include_str!("../../../../../../tests/fixtures/emit/observed_input_output_ranges/app.ag"),
        include_str!("../../../../../../tests/fixtures/emit/spawn_ranges/app.ag"),
        include_str!("../../../../../../tests/fixtures/emit/open_observed_state_handle/app.ag"),
        include_str!("../../../../../../tests/fixtures/emit/open_observed_actor_binding/app.ag"),
        include_str!("../../../../../../tests/fixtures/emit/observed_template_witnesses/app.ag"),
        include_str!("../../../../../../tests/fixtures/emit/capsule_route_context/app.ag"),
        include_str!("../../../../../../tests/fixtures/emit/state_expansion/app.ag"),
        include_str!("../../../../../../tests/fixtures/runtime/context_fixed_actor_scripts/app.ag"),
        include_str!("../../../../../../examples/route_state_bodies.ag"),
        include_str!("../../../../../../examples/route_state_body_choice.ag"),
        include_str!("../../../../../../examples/spawns.ag"),
        "actor Wallet { entry renew() emits next: Wallet { require(next.value == self.value); become next <- self; } } app Test { actor Wallet; }",
    ];
    for (fixture, source) in fixtures.into_iter().enumerate() {
        let sources = SourceSet::discover_inline(PathBuf::from("transition.ag"), source.to_owned()).unwrap();
        sources
            .with_resolved(|program| {
                let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
                check_routes(&model, &format!("fixture {fixture}"))
            })
            .unwrap();
    }
}

#[test]
fn transition_checks_spawn_with_linked_template() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/runtime/context_static_linked_spawn");
    let child_path = root.join("child.ag");
    let scratch = tempfile::tempdir().unwrap();
    let artifact = crate::build_file(&child_path, scratch.path()).unwrap();
    let origins = SourceSet::discover_file(&child_path)
        .unwrap()
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, Some("ChildApp"), &Default::default(), &default_route_planner)?;
            Ok(model.declaration_origins.clone())
        })
        .unwrap();
    let dependencies = BTreeMap::from([("ChildApp".to_owned(), LinkedDependency { artifact: &artifact, origins: &origins })]);
    SourceSet::discover_file(&root.join("launcher.ag"))
        .unwrap()
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, Some("LauncherApp"), &dependencies, &default_route_planner)?;
            check_routes(&model, "linked spawn")
        })
        .unwrap();
}

fn check_routes(model: &AppCompilationContext<'_>, label: &str) -> Result<()> {
    let compiled = CompiledActors::from_model(model)?;
    let mut controls = 0;
    for (_, entry) in model.entries_in_app_order() {
        let source = model.resolution.entry_body(entry.id)?;
        let contract = compiled.contract(entry.id.actor)?;
        let name = &entry.source().name;
        let target = &contract.functions.iter().find(|function| &function.name == name).unwrap().body;
        // Fixtures include a variable number of generated prelude statements.
        // After locating the authored suffix, the test checks all route positions exactly.
        let start = (0..=target.len())
            .find(|&start| walk(model, entry, source, &target[start..], BTreeSet::new(), &mut None) == Some(target.len() - start));
        let start = start.unwrap_or_else(|| panic!("route correspondence failed in {label}, {}::{name}", contract.name));
        let mut count = Some(0);
        assert_eq!(walk(model, entry, source, &target[start..], BTreeSet::new(), &mut count), Some(target.len() - start));
        controls += count.unwrap();
    }
    assert!(controls > 0);
    Ok(())
}

fn walk<'s>(
    model: &AppCompilationContext<'_>,
    entry: &EntryModel<'_>,
    authored: &[Authored<'_>],
    target: &[Statement<'s>],
    mut selectors: BTreeSet<LocalId>,
    controls: &mut Option<usize>,
) -> Option<usize> {
    let mut next = 0;
    for stmt in authored {
        match stmt {
            Authored::Become { routes, .. } | Authored::ForeignBecome { routes, .. } => {
                for route in routes {
                    let facts = facts(model, entry, route)?;
                    let in_scope = facts.selector.is_some_and(|id| !selectors.insert(id));
                    let matched = check(&Reader::default(), &facts.route, target, next, in_scope)?;
                    if let Some(count) = controls {
                        verify_source(route, &facts.route, &matched);
                        reject_corruptions(&facts.route, &target[next..matched.next], in_scope);
                        *count += 1;
                    }
                    next = matched.next;
                }
            }
            Authored::Block { statements, .. } => {
                let Statement::Block { body, .. } = target.get(next)? else { return None };
                if walk(model, entry, statements, body, selectors.clone(), controls)? != body.len() {
                    return None;
                }
                next += 1;
            }
            Authored::If { then_branch, else_branch, .. } => {
                let Statement::If { then_branch: then_body, else_branch: else_body, .. } = target.get(next)? else { return None };
                let Authored::Block { statements, .. } = then_branch.as_ref() else { return None };
                if walk(model, entry, statements, then_body, selectors.clone(), controls)? != then_body.len() {
                    return None;
                }
                match (else_branch.as_deref(), else_body) {
                    (None, None) => {}
                    (Some(branch), Some(body)) => {
                        let statements = match branch {
                            Authored::Block { statements, .. } => statements,
                            _ => std::slice::from_ref(branch),
                        };
                        if walk(model, entry, statements, body, selectors.clone(), controls)? != body.len() {
                            return None;
                        }
                    }
                    _ => return None,
                }
                next += 1;
            }
            Authored::Sil(stmt) => {
                if !matches!(stmt.as_ref(), Statement::FunctionCall { name, .. } if name == word::UNRESTRICTED) {
                    target.get(next)?;
                    next += 1;
                }
            }
            Authored::UnsafeBecome { .. } => {}
            Authored::Serve { .. } => return None,
        }
    }
    Some(next)
}

fn verify_source(route: &AuthoredEntryRoute<'_>, facts: &Route, matched: &Matched<'_, Expr<'_>>) {
    let mode = &facts.state;
    if let Output::Current(current) = &facts.output
        && !matches!(facts.location, Location::Range(_))
        && current_script(current.empty_self, false, !matches!(mode, State::Absent), current.fixed.is_some()).is_some()
    {
        assert!(matched.source.is_none());
        return;
    }
    let AuthoredSuccessor::Constructed { state: Some(source), .. } = &route.successor else {
        assert!(matched.source.is_none());
        return;
    };
    if matches!(mode, State::Inline | State::Array)
        && let ExprKind::Identifier(expected) = &source.kind
    {
        assert!(matches!(matched.source.map(|expr| &expr.kind), Some(ExprKind::Identifier(name)) if name == expected));
    }
    if matches!(mode, State::Scalar) {
        assert!(matched.source.is_some());
    }
}

fn reject_corruptions(route: &Route, retained: &[Statement<'_>], selector_in_scope: bool) {
    let reject = |changed: &[Statement<'_>]| {
        assert!(check(&Reader::default(), route, changed, 0, selector_in_scope).is_none());
    };
    if retained.len() > 1 {
        let mut changed = retained.to_vec();
        changed.rotate_right(1);
        reject(&changed);
    }
    let mut changed = retained.to_vec();
    if let Some(Statement::For { max_iterations, .. }) = changed.last_mut() {
        *max_iterations = Expr::int(-1);
        reject(&changed);
    }
    let count = validation_arity(retained);
    for i in 0..count {
        let mut changed = retained.to_vec();
        corrupt_validation(&mut changed, i);
        reject(&changed);
    }
    for (index, stmt) in retained.iter().enumerate() {
        let Statement::VariableDefinition { name, expr: Some(expr), .. } = stmt else { continue };
        if name.contains("_route_physical_") && matches!(&expr.kind, ExprKind::StructLiteral { fields, .. } if fields.len() > 1) {
            let mut changed = retained.to_vec();
            let Statement::VariableDefinition { expr: Some(expr), .. } = &mut changed[index] else { unreachable!() };
            let ExprKind::StructLiteral { fields, .. } = &mut expr.kind else { unreachable!() };
            fields.swap(0, 1);
            reject(&changed);
        }
        if name.ends_with("_selector") {
            let mut changed = retained.to_vec();
            let Statement::Require { expr, .. } = &mut changed[index + 1] else { unreachable!() };
            let ExprKind::Binary { right, .. } = &mut expr.kind else { unreachable!() };
            **right = Expr::int(-1);
            reject(&changed);
        }
    }
}

fn validation_arity(stmts: &[Statement<'_>]) -> usize {
    match stmts.last().unwrap() {
        Statement::For { body, .. } => validation_arity(body),
        Statement::FunctionCall { args, .. } => args.len(),
        Statement::Require { .. } => 2,
        _ => panic!("expected an output validation"),
    }
}

fn corrupt_validation(stmts: &mut [Statement<'_>], i: usize) {
    match stmts.last_mut().unwrap() {
        Statement::For { body, .. } => corrupt_validation(body, i),
        Statement::FunctionCall { args, .. } => args[i] = Expr::int(-1),
        Statement::Require { expr, .. } => {
            let ExprKind::Binary { left, right, .. } = &mut expr.kind else { unreachable!() };
            if i == 0 {
                let ExprKind::IndexedIntrospection { index, .. } = &mut left.kind else { unreachable!() };
                **index = Expr::int(-1);
            } else {
                **right = Expr::int(-1);
            }
        }
        _ => unreachable!(),
    }
}
