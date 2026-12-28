use super::super::prefix;
use argent_validator::{ast::Source as _, check::body::terminal};
use silverscript_lang::ast::{Expr, ExprKind, Statement};

use super::{AppCompilationContext, CompiledActors, EntryModel, FunctionAst, Reader, SourceSet, default_route_planner};
use crate::compiler::{codegen::compile::validator::body, syntax::AuthoredEntryStatement};

#[test]
fn typed_terminal_outputs_require_each_ordinal_in_each_nested_arm() {
    let source = r#"
        actor Router {
            entry split(bool branch) emits { left: Router, right: Router } {
                unrestricted(left.value);
                unrestricted(right.value);
                {
                    if (branch) {
                        become { left <- self, right <- self };
                    } else {
                        become { left <- self, right <- self };
                    }
                }
            }
        }
        app Test { actor Router; }
    "#;
    let sources = SourceSet::discover_inline("terminal.ag".into(), source.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            CompiledActors::from_model(&model)?;
            let (_, entry) = model.entries_in_app_order().next().unwrap();
            let facts = body::facts(&model, entry)?;
            let prelude = prefix::AppFacts::new(&model)?.entry(&model, entry)?;
            let covers = |authored: &[AuthoredEntryStatement<'_>]| {
                let emits = Reader::default().emits(entry.source());
                terminal(&facts.readers.source, emits, prelude.current.outputs.len(), authored)
            };

            // Change only the validator's view of the body, after model validation.
            let mut parsed = sources.parse_modules()?;
            let authored = parsed.modules[0].entry_bodies.values_mut().next().unwrap();
            assert!(covers(authored));
            let AuthoredEntryStatement::Block { statements, .. } = authored.last_mut().unwrap() else { panic!("outer block") };
            let AuthoredEntryStatement::If { else_branch: Some(branch), .. } = statements.last_mut().unwrap() else {
                panic!("terminal if");
            };
            let AuthoredEntryStatement::Block { statements, .. } = branch.as_mut() else { panic!("else block") };
            let AuthoredEntryStatement::Become { routes, .. } = statements.last_mut().unwrap() else { panic!("else routes") };
            let [left, right] = routes.as_mut_slice() else { panic!("two output routes") };
            right.id = left.id;
            assert!(!covers(authored), "the second route resolved to the first output");
            Ok(())
        })
        .unwrap();
}

#[test]
fn retained_entry_rejects_a_return_inside_a_conditional_block() {
    let source = r#"
        actor Router {
            entry advance(bool skip) emits none {
                if (skip) {
                    { require(true); }
                }
            }
        }
        app Test { actor Router; }
    "#;
    let validate = |source: String| {
        SourceSet::discover_inline("return.ag".into(), source)?.with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            CompiledActors::from_model(&model).map(|_| ())
        })
    };

    validate(source.to_owned()).unwrap();
    // With no output bindings, the earlier checks allow this matching pair of bodies.
    let error = validate(source.replacen("require(true);", "return;", 1)).unwrap_err().to_string();
    assert!(error.contains("`Router::advance`: retained Sil entry body contains a return"), "{error}");
}

const MIXED: &str = r#"
    state Cell { int tally; }
    actor Store owns Cell {
        entry update(p2sh expected, int i, bool reset) emits next: Store {
            require(i >= 0);
            { int j = i + 1; require(j > 0); }
            p2sh_input peer = bind_input(expected, i + 2);
            for (pos, 0, 2, 3) {
                if (pos > 0) {
                    p2sh_input inner = bind_input(expected, i + pos);
                    require(pos < 3);
                } else {
                    require(pos == 0);
                    unrestricted(next.value);
                }
            }
            if (reset) {
                become next <- Store(Cell { tally: i + 10 });
            } else if (i > 1) {
                become next <- self;
            } else {
                become next <- Store(Cell { tally: i + 20 });
            }
        }
    }
    app Test { actor Store; }
"#;

fn with_entry(source: &str, name: &str, test: impl FnOnce(&AppCompilationContext<'_>, &EntryModel<'_>, &FunctionAst<'_>, usize)) {
    SourceSet::discover_inline("body.ag".into(), source.to_owned())
        .unwrap()
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let (_, entry) = model.entries_in_app_order().find(|(_, e)| e.source().name == name).unwrap();
            let retained = CompiledActors::from_model(&model)?;
            let contract = retained.contract(entry.id.actor)?;
            let target = contract.functions.iter().find(|f| f.entrypoint && f.name == name).unwrap();
            let app = prefix::AppFacts::new(&model)?;
            let facts = app.actor(&model, entry.id.actor, contract)?;
            let at = prefix::entry_end(&model, entry, target, contract, &facts)?;
            test(&model, entry, target, at);
            Ok(())
        })
        .unwrap();
}

fn edited<'i>(
    model: &AppCompilationContext<'i>,
    entry: &EntryModel<'i>,
    target: &FunctionAst<'i>,
    at: usize,
    label: &str,
    edit: impl FnOnce(&mut Vec<Statement<'i>>),
) {
    let mut changed = target.clone();
    edit(&mut changed.body);
    assert!(!body::entry_at(model, entry, &changed, at).unwrap(), "accepted {label}");
}

// These are the reader facts used by CounterTerm.Shape, Bump.FromEntry and InlineState.Shape.
// Keep the source identical to the builder's displaced-output VM regression.
#[test]
fn counter_update_checks_the_current_frame_and_exact_state_operand() {
    use argent_validator::check::{
        access::{Packing, Slot, Syntax as _},
        terms::{Kind, Tree as _},
        transition::{FieldValue, Location, Output, Proof, State},
        values::{Binding, Names as _, Role, Terms as _},
    };

    let source = include_str!("../../../../../../tests/fixtures/runtime/displaced_counter/app.ag");
    with_entry(source, "bump", |model, entry, target, at| {
        let authored = model.resolution.entry_body(entry.id).unwrap();
        let [AuthoredEntryStatement::Sil(_), AuthoredEntryStatement::Sil(declaration), AuthoredEntryStatement::Become { routes, .. }] =
            authored
        else {
            panic!("expected a marker, declaration and become")
        };
        let body_facts = body::facts(model, entry).unwrap();
        let reader = &body_facts.readers.values;
        let initializer = reader.operand(declaration, 0).expect("counter initializer");
        let head = reader.head(initializer);
        assert!(matches!(head.kind, Kind::Struct));
        assert_eq!(head.arity, 1);
        let (field, sum) = reader.child(initializer, 0).expect("counter field");
        assert_eq!(field, b"count");

        let head = reader.head(sum);
        assert!(matches!(head.kind, Kind::Add));
        assert_eq!(head.arity, 2);
        let (left_label, left) = reader.child(sum, 0).expect("active count operand");
        let (right_label, right) = reader.child(sum, 1).expect("increment operand");
        assert!(left_label.is_empty() && right_label.is_empty());
        for (expr, name) in [(left, field), (right, b"amount".as_slice())] {
            let head = reader.head(expr);
            assert!(matches!(head.kind, Kind::Ident));
            assert_eq!((head.arity, head.name), (0, name));
        }

        let env = &body_facts.environment;
        let active = env.active_fields.iter().find(|(site, _)| *site == reader.site(left)).expect("resolved active field");
        assert_eq!(active.1, field);
        assert!(
            matches!(model.binding(body_facts.key, reader.term_site(right), Role::Value), Binding::Entry(name) if name == b"amount")
        );

        let type_site = reader.type_site(initializer).expect("counter type site");
        let &(_, state) = env.type_sites.iter().find(|(site, _)| *site == type_site).expect("resolved counter type");
        let state = &env.states[state];
        let [component] = state.fields.as_slice() else { panic!("one counter field") };
        assert_eq!(component.name, field);
        assert!(matches!(component.slot, Slot::Direct) && matches!(component.packing, Packing::Int));

        let [route] = routes.as_slice() else { panic!("single counter successor") };
        let recipe = super::super::transition::facts(model, entry, route).unwrap().route;
        assert!(matches!(recipe.location, Location::Single(_)));
        assert!(matches!(recipe.state, State::Inline));
        let Output::Current(actor) = recipe.output else { panic!("current actor") };
        assert!(!actor.empty_self && actor.fixed.is_none());
        let facts = actor.materialized.unwrap();
        assert!(matches!(facts.proof, Proof::Current) && facts.selector.is_none());
        assert!(facts.layout.source_storage_identity && facts.layout.storage_physical_identity);
        assert_eq!(facts.layout.ty, facts.source_type);
        assert_eq!(facts.source_type, state.sil_name);
        assert_eq!(facts.layout.fields.len(), 1);
        assert!(matches!(&facts.layout.fields[0].value, FieldValue::Copy(key) if key == b"count"));

        assert!(body::entry_at(model, entry, target, at).unwrap());
        edited(model, entry, target, at, "wrong counter increment", |body| {
            let Statement::VariableDefinition { expr: Some(expr), .. } = &mut body[at] else { panic!("state declaration") };
            let ExprKind::StructLiteral { fields, .. } = &mut expr.kind else { panic!("counter state") };
            fields[0].expr = Expr::int(8);
        });
        edited(model, entry, target, at, "different validation operand", |body| {
            let Statement::FunctionCall { args, .. } = &mut body[at + 1] else { panic!("validation") };
            args[1] = Expr::identifier("other_state");
        });
    });
}

#[test]
fn ordered_mixed_entry_body_checks_each_operand_and_nested_range() {
    with_entry(MIXED, "update", |model, entry, target, at| {
        let accepts = |start| body::entry_at(model, entry, target, start).unwrap();
        assert!(accepts(at));
        assert!(!accepts(at + 1));
        assert!(!accepts(usize::MAX));

        edited(model, entry, target, at, "extra prefix", |body| body.insert(at, body[at].clone()));
        edited(model, entry, target, at, "extra suffix", |body| body.push(body[at].clone()));
        edited(model, entry, target, at, "missing authored statement", |body| {
            body.remove(at);
        });
        edited(model, entry, target, at, "ordinary block with extra tail", |body| {
            let Statement::Block { body, .. } = &mut body[at + 1] else { panic!("authored block") };
            body.push(body.last().unwrap().clone());
        });
        edited(model, entry, target, at, "wrong binding index", |body| {
            let Statement::VariableDefinition { expr, .. } = &mut body[at + 2] else { panic!("binding declaration") };
            *expr = Some(Expr::int(0));
        });
        edited(model, entry, target, at, "wrong binding hash", |body| {
            let Statement::Require { expr, .. } = &mut body[at + 5] else { panic!("binding guard") };
            let ExprKind::Binary { right, .. } = &mut expr.kind else { panic!("binding equality") };
            let ExprKind::Call { args, .. } = &mut right.kind else { panic!("script cast") };
            let ExprKind::New { args, .. } = &mut args[0].kind else { panic!("script constructor") };
            args[0] = Expr::int(0);
        });
        edited(model, entry, target, at, "missing bind guard in a loop branch", |body| {
            let Statement::For { body, .. } = &mut body[at + 6] else { panic!("authored loop") };
            let Statement::If { then_branch, .. } = &mut body[0] else { panic!("loop branch") };
            then_branch.remove(1);
        });
        edited(model, entry, target, at, "changed loop bound", |body| {
            let Statement::For { max_iterations, .. } = &mut body[at + 6] else { panic!("authored loop") };
            *max_iterations = Expr::int(4);
        });
        edited(model, entry, target, at, "unrestricted marker retained in loop", |body| {
            let Statement::For { body, .. } = &mut body[at + 6] else { panic!("authored loop") };
            let Statement::If { else_branch: Some(branch), .. } = &mut body[0] else { panic!("loop branch") };
            branch.push(Statement::FunctionCall {
                name: "unrestricted".into(),
                args: vec![Expr::int(0)],
                span: Default::default(),
                name_span: Default::default(),
            });
        });
        edited(model, entry, target, at, "wrong mixed condition", |body| {
            let Statement::If { condition, .. } = &mut body[at + 7] else { panic!("authored if") };
            *condition = Expr::bool(true);
        });
        edited(model, entry, target, at, "extra statement beside else-if", |body| {
            let Statement::If { else_branch: Some(branch), .. } = &mut body[at + 7] else { panic!("authored if") };
            branch.push(branch[0].clone());
        });
        edited(model, entry, target, at, "wrong state expression in else-if tail", |body| {
            let Statement::If { else_branch: Some(branch), .. } = &mut body[at + 7] else { panic!("authored if") };
            let Statement::If { else_branch: Some(branch), .. } = &mut branch[0] else { panic!("else-if") };
            let Statement::VariableDefinition { expr: Some(expr), .. } = &mut branch[0] else { panic!("route source") };
            let ExprKind::StructLiteral { fields, .. } = &mut expr.kind else { panic!("route state") };
            fields[0].expr = Expr::int(21);
        });
    });
}

#[test]
fn ordered_entry_anchors_the_serve_at_its_authored_position() {
    let source = r#"
        interface Wire { fn status(int value) -> int; }
        actor Service implements Wire {
            entry status(int floor) emits none {
                require(floor >= 0);
                serve Wire::status as |value| => {
                    require(value >= floor);
                    return value + floor;
                };
                require(floor <= 10);
            }
        }
        app Test { actor Service; }
    "#;
    with_entry(source, "status", |model, entry, target, at| {
        assert!(body::entry_at(model, entry, target, at).unwrap());
        edited(model, entry, target, at, "moved serve", |body| body.swap(at, at + 1));
        edited(model, entry, target, at, "serve's source span replaced", |body| {
            let Statement::Block { span, .. } = &mut body[at + 1] else { panic!("serve block") };
            *span = Default::default();
        });
        edited(model, entry, target, at, "serve lambda condition replaced", |body| {
            let Statement::Block { body, .. } = &mut body[at + 1] else { panic!("serve block") };
            let Statement::Require { expr, .. } = &mut body[1] else { panic!("serve lambda require") };
            *expr = Expr::bool(true);
        });
    });
}

#[test]
fn ordered_serve_lambda_checks_expanded_binding_guards() {
    let source = r#"
        interface Wire { fn status(int value) -> int; }
        actor Service implements Wire {
            entry status(p2sh expected) emits none {
                serve Wire::status as |value| => {
                    p2sh_input peer = bind_input(expected, value);
                    return value + 1;
                };
            }
        }
        app Test { actor Service; }
    "#;
    with_entry(source, "status", |model, entry, target, at| {
        edited(model, entry, target, at, "serve binding with missing guard", |body| {
            let Statement::Block { body, .. } = &mut body[at] else { panic!("serve block") };
            body.remove(2);
        });
    });
}

#[test]
fn ordered_entry_accounts_for_the_unchecked_marker_in_each_arm() {
    let source = r#"
        actor Gate {
            entry handoff(bool flag) emits next: dyn script {
                unrestricted(next.value);
                if (flag) { require(true); unsafe become next; }
                else unsafe become next;
            }
        }
        #[open_lineage]
        app Test { actor Gate; }
    "#;
    with_entry(source, "handoff", |model, entry, target, at| {
        assert!(body::entry_at(model, entry, target, at).unwrap());
        edited(model, entry, target, at, "Sil emitted for unchecked marker", |body| {
            let Statement::If { then_branch, else_branch: Some(else_branch), .. } = &mut body[at] else { panic!("handoff") };
            assert!(else_branch.is_empty());
            else_branch.push(then_branch[0].clone());
        });
        edited(model, entry, target, at, "unchecked branch elided", |body| {
            let Statement::If { else_branch, .. } = &mut body[at] else { panic!("handoff") };
            *else_branch = None;
        });
    });
}

#[test]
fn ordered_routes_materialize_each_selector_once_per_dominating_branch() {
    let source = r#"
        state Cell { int tally; }
        actor enum Choice { Alpha; Beta; }
        actor Router owns Cell {
            entry route(Choice target, bool branch, int value) emits { left: Choice, right: Choice } {
                unrestricted(left.value);
                unrestricted(right.value);
                if (branch) {
                    become { left <- target(Cell { tally: value }), right <- target(Cell { tally: value + 1 }) };
                } else {
                    become { left <- target(Cell { tally: value + 2 }), right <- target(Cell { tally: value + 3 }) };
                }
            }
        }
        actor Alpha owns Cell { entry hold() emits none { require(tally >= 0); } }
        actor Beta owns Cell { entry hold() emits none { require(tally >= 1); } }
        app Test { actor Router; actor Alpha; actor Beta; }
    "#;
    with_entry(source, "route", |model, entry, target, at| {
        assert!(body::entry_at(model, entry, target, at).unwrap());
        let route_selector =
            |s: &Statement<'_>| matches!(s, Statement::VariableDefinition { name, .. } if name == "gen__target_selector");
        let Statement::If { then_branch, else_branch: Some(else_branch), .. } = &target.body[at] else { panic!("route branch") };
        assert_eq!(then_branch.iter().filter(|s| route_selector(s)).count(), 1);
        assert_eq!(else_branch.iter().filter(|s| route_selector(s)).count(), 1);
        let materialization = else_branch.iter().position(route_selector).unwrap();
        edited(model, entry, target, at, "selector borrowed from sibling", |body| {
            let Statement::If { else_branch: Some(branch), .. } = &mut body[at] else { panic!("route branch") };
            branch.drain(materialization..materialization + 4);
        });
    });
}

#[test]
fn ordered_foreign_group_routes_preserve_authored_group_order() {
    let source = r#"
        state ItemState { int amount; }
        actor Launcher {
            entry launch(ItemState[] initial_items, int tag)
            spawns batch by batch_id {
                outputs { items: Item[1..=3], marker: Item }
            }
            emits none {
                unrestricted(batch.outputs.items[0].value);
                unrestricted(batch.outputs.marker.value);
                require batch.outputs become {
                    items <- Item[](initial_items),
                    marker <- Item(ItemState { amount: tag })
                };
                require(tag >= 0);
            }
        }
        actor Item owns ItemState { entry inspect() emits none { require(amount >= 0); } }
        app Test { actor Launcher; actor Item; }
    "#;
    with_entry(source, "launch", |model, entry, target, at| {
        assert!(body::entry_at(model, entry, target, at).unwrap());
        edited(model, entry, target, at, "ranged route preceded by next route", |body| body.swap(at, at + 2));
        edited(model, entry, target, at, "extra ranged traversal statement", |body| {
            let Statement::For { body, .. } = &mut body[at + 1] else { panic!("ranged route") };
            body.push(body.last().unwrap().clone());
        });
        edited(model, entry, target, at, "ranged source changed", |body| {
            let Statement::Require { expr, .. } = &mut body[at] else { panic!("ranged length check") };
            let ExprKind::Binary { left, .. } = &mut expr.kind else { panic!("ranged equality") };
            let ExprKind::UnarySuffix { source, .. } = &mut left.kind else { panic!("source length") };
            **source = Expr::identifier("different_items");
        });
    });
}

#[test]
fn ordered_foreign_observed_route_checks_state_at_its_branch_cursor() {
    let source = r#"
        state ItemState { int amount; }
        actor Observer {
            entry relay(cov_id observed, int tag, bool enabled)
            observes peer by observed {
                inputs { before: Item }
                outputs { after: Item }
            }
            emits none {
                if (enabled) {
                    require peer.outputs become { after <- Item(ItemState { amount: tag }) };
                } else {
                    require peer.outputs become { after <- Item(ItemState { amount: tag + 1 }) };
                }
            }
        }
        actor Item owns ItemState { entry inspect() emits none { require(amount >= 0); } }
        app Test { actor Observer; actor Item; }
    "#;
    with_entry(source, "relay", |model, entry, target, at| {
        assert!(body::entry_at(model, entry, target, at).unwrap());
        edited(model, entry, target, at, "routes swapped across the condition", |body| {
            let Statement::If { then_branch, else_branch: Some(else_branch), .. } = &mut body[at] else { panic!("route branch") };
            std::mem::swap(then_branch, else_branch);
        });
    });
}

#[test]
fn ordered_fixed_binding_uses_its_planned_script() {
    let source = r#"
        actor Remote { entry close() emits none { require(true); } }
        actor Caller {
            entry read(int idx) emits none {
                p2sh_input remote = bind_input(Remote, idx);
                require(idx > 0);
            }
        }
        app Test { actor Caller; actor Remote; }
    "#;
    with_entry(source, "read", |model, entry, target, at| {
        assert!(body::entry_at(model, entry, target, at).unwrap());
        edited(model, entry, target, at, "wrong fixed identity", |body| {
            let Statement::Require { expr, .. } = &mut body[at + 3] else { panic!("binding script guard") };
            let ExprKind::Binary { right, .. } = &mut expr.kind else { panic!("binding script equality") };
            let ExprKind::Call { args, .. } = &mut right.kind else { panic!("script cast") };
            args[0] = Expr::identifier("gen__different_fixed_spk");
        });
    });
}

#[test]
fn ordered_dispatch_uses_the_resolved_receiver_and_preserves_conditional_evaluation() {
    let source = r#"
        interface Wire { fn ready(int n) -> bool; }
        actor Client {
            entry call(bool enabled, cov_id service, p2sh expected, int i) emits none {
                p2sh_input peer = bind_input(expected, i);
                require(enabled && Wire::ready(service, i + 1));
                require(Wire::ready(peer, i));
            }
        }
        app Test { actor Client; }
    "#;
    with_entry(source, "call", |model, entry, target, at| {
        let lazy = at + 4;
        edited(model, entry, target, at, "changed short circuit result", |body| {
            let Statement::Require { expr, .. } = &mut body[lazy] else { panic!() };
            let ExprKind::Ternary { else_expr, .. } = &mut expr.kind else { panic!() };
            **else_expr = Expr::bool(true);
        });
        edited(model, entry, target, at, "omitted argument computation", |body| {
            let Statement::Require { expr, .. } = &mut body[lazy] else { panic!() };
            let ExprKind::Ternary { then_expr, .. } = &mut expr.kind else { panic!() };
            let ExprKind::Call { args, .. } = &mut then_expr.kind else { panic!() };
            args[1] = Expr::identifier("i");
        });
        edited(model, entry, target, at, "unrelated input", |body| {
            let Statement::Require { expr, .. } = &mut body[lazy + 1] else { panic!() };
            let ExprKind::Call { args, .. } = &mut expr.kind else { panic!() };
            args[0] = Expr::int(1);
        });
        edited(model, entry, target, at, "substituted covenant reader", |body| {
            let Statement::Require { expr, .. } = &mut body[lazy + 1] else { panic!() };
            let ExprKind::Call { name, .. } = &mut expr.kind else { panic!() };
            *name = name.strip_suffix("_p2sh").unwrap().to_owned();
        });
    });
}

#[test]
fn ordered_selector_retains_the_authored_ordinal() {
    let source = r#"
        state Cell { int n; }
        actor enum Choice { A; B; }
        actor A owns Cell { entry hold() emits none { require(n >= 0); } }
        actor B owns Cell { entry hold() emits none { require(n >= 1); } }
        actor Mux owns Cell {
            entry choose(int i) emits next: Choice {
                Choice target = Choice[i + 1];
                unrestricted(next.value);
                become next <- target(Cell { n: n });
            }
        }
        app Test { actor A; actor B; actor Mux; }
    "#;
    with_entry(source, "choose", |model, entry, target, at| {
        edited(model, entry, target, at, "replaced selector ordinal", |body| {
            let Statement::VariableDefinition { expr: Some(expr), .. } = &mut body[at] else { panic!() };
            *expr = Expr::identifier("i");
        });
    });
}
