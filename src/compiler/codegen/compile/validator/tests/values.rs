use super::{AppCompilationContext, CompiledActors, PathBuf, Reader, SourceSet, default_route_planner};
use argent_validator::check::{functions, values};
use silverscript_lang::ast::{BinaryOp, Expr, ExprKind, Statement, TypeBase};

#[test]
fn helper_values_preserve_scopes_calls_and_operands() {
    let source = r#"
        const int LIMIT = 5;
        const int OTHER = 6;
        fn combine(int x, int y) -> int { return x - y; }
        state CounterState { int count; }
        actor Counter owns CounterState {
            fn step(int n, int delta) -> int {
                int total = combine(n, delta);
                if (total > LIMIT) {
                    for (i, 0, 3, 3) { total = total + i; }
                } else {
                    total = self.count;
                }
                return total;
            }
            entry check(int n, int delta) emits none { require(step(n, delta) >= 0); }
        }
        app Test { actor Counter; }
    "#;
    let sources = SourceSet::discover_inline(PathBuf::from("helper-values.ag"), source.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let (id, _) = model.app_actors.iter_with_ids().next().unwrap();
            let compiled = CompiledActors::from_model(&model)?;
            let original = compiled.contract(id)?;
            let reader = Reader::default();
            let accepts = |contract| values::actor(&reader, &reader, &model, id, contract).is_ok();
            let shape_accepts = |contract| functions::actor(&reader, &model, id, contract).is_ok();
            assert!(accepts(original));

            let mut renamed = original.clone();
            let combine = &mut renamed.functions[0];
            combine.params[0].name = "renamed_param".into();
            let Statement::Return { exprs, .. } = &mut combine.body[0] else { panic!("return expected") };
            let ExprKind::Binary { left, .. } = &mut exprs[0].kind else { panic!("binary return expected") };
            left.kind = ExprKind::Identifier("renamed_param".into());
            let step = &mut renamed.functions[1];
            let Statement::If { then_branch, .. } = &mut step.body[1] else { panic!("if expected") };
            let Statement::For { ident, body, .. } = &mut then_branch[0] else { panic!("loop expected") };
            *ident = "renamed_index".into();
            let Statement::Assign { expr, .. } = &mut body[0] else { panic!("assignment expected") };
            let ExprKind::Binary { right, .. } = &mut expr.kind else { panic!("binary sum expected") };
            right.kind = ExprKind::Identifier("renamed_index".into());
            assert!(accepts(&renamed));

            let mut changed = original.clone();
            changed.functions[0].params.swap(0, 1);
            assert!(shape_accepts(&changed));
            assert!(!accepts(&changed), "accepted swapped parameter bindings");

            let mut changed = original.clone();
            changed.functions[0].params[0].type_ref.base = TypeBase::Bool;
            assert!(shape_accepts(&changed));
            assert!(!accepts(&changed), "accepted changed parameter type");

            let mut changed = original.clone();
            changed.functions[0].return_types[0].base = TypeBase::Bool;
            assert!(shape_accepts(&changed));
            assert!(!accepts(&changed), "accepted changed return type");

            let mut changed = original.clone();
            let Statement::VariableDefinition { expr: Some(expr), .. } = &mut changed.functions[1].body[0] else {
                panic!("initializer expected")
            };
            let ExprKind::Call { name, .. } = &mut expr.kind else { panic!("call expected") };
            *name = "step".into();
            assert!(shape_accepts(&changed));
            assert!(!accepts(&changed), "accepted substituted call target");

            let mut changed = original.clone();
            let Statement::If { condition, .. } = &mut changed.functions[1].body[1] else { panic!("if expected") };
            let ExprKind::Binary { right, .. } = &mut condition.kind else { panic!("binary condition expected") };
            right.kind = ExprKind::Identifier("OTHER".into());
            assert!(shape_accepts(&changed));
            assert!(!accepts(&changed), "accepted substituted constant");

            let mut changed = original.clone();
            let Statement::If { then_branch, .. } = &mut changed.functions[1].body[1] else { panic!("if expected") };
            let Statement::For { end, .. } = &mut then_branch[0] else { panic!("loop expected") };
            *end = Expr::int(2);
            assert!(shape_accepts(&changed));
            assert!(!accepts(&changed), "accepted changed loop bound");

            let mut changed = original.clone();
            let Statement::If { else_branch: Some(branch), .. } = &mut changed.functions[1].body[1] else { panic!("else expected") };
            let Statement::Assign { name, .. } = &mut branch[0] else { panic!("assignment expected") };
            *name = "n".into();
            assert!(shape_accepts(&changed));
            assert!(!accepts(&changed), "accepted changed assignment destination");

            let mut changed = original.clone();
            let step = &mut changed.functions[1];
            step.params[0].name = "count".into();
            let Statement::VariableDefinition { expr: Some(expr), .. } = &mut step.body[0] else { panic!("initializer expected") };
            let ExprKind::Call { args, .. } = &mut expr.kind else { panic!("call expected") };
            args[0].kind = ExprKind::Identifier("count".into());
            assert!(shape_accepts(&changed));
            assert!(!accepts(&changed), "accepted a parameter capturing self.count");

            let mut changed = original.clone();
            let Statement::If { else_branch: Some(branch), .. } = &mut changed.functions[1].body[1] else { panic!("else expected") };
            let Statement::Assign { expr, .. } = &mut branch[0] else { panic!("assignment expected") };
            expr.kind = ExprKind::Identifier("delta".into());
            assert!(shape_accepts(&changed));
            assert!(!accepts(&changed), "accepted substitution for self.count");
            Ok(())
        })
        .unwrap();
}

#[test]
fn helper_values_preserve_nominal_conversions_and_enum_values() {
    let source = r#"
        state S { cov_id guard; }
        actor enum Choice { Gate; Peer; }
        actor Gate owns S {
            fn checked(byte[32] raw) -> bool {
                (cov_id chosen) = cov_id(raw);
                Choice[2] choices = Choice[2]{Choice::Gate, Choice::Peer};
                require(choices[0] == Choice::Gate);
                return chosen.co_spent() && cov_id(raw).co_spent() && self.guard.co_spent();
            }
            entry check(byte[32] raw) emits none { require(checked(raw)); }
        }
        actor Peer owns S {
            entry check() emits none { require(true); }
        }
        app Test { actor Gate; actor Peer; }
    "#;
    let sources = SourceSet::discover_inline(PathBuf::from("nominal-helper-values.ag"), source.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let (id, _) = model.app_actors.iter_with_ids().next().unwrap();
            let compiled = CompiledActors::from_model(&model)?;
            let original = compiled.contract(id)?;
            let reader = Reader::default();
            let accepts = |contract| values::actor(&reader, &reader, &model, id, contract).is_ok();
            let shape_accepts = |contract| functions::actor(&reader, &model, id, contract).is_ok();
            assert!(accepts(original));

            let mut changed = original.clone();
            let Statement::VariableDefinition { expr: Some(expr), .. } = &mut changed.functions[0].body[0] else {
                panic!("nominal cast binding expected")
            };
            let ExprKind::Call { name, .. } = &mut expr.kind else { panic!("cast expected") };
            *name = "byte[31]".into();
            assert!(shape_accepts(&changed));
            assert!(!accepts(&changed), "accepted wrong nominal cast");

            let mut changed = original.clone();
            let Statement::VariableDefinition { expr: Some(expr), .. } = &mut changed.functions[0].body[1] else {
                panic!("array initializer expected")
            };
            let ExprKind::Array { values, .. } = &mut expr.kind else { panic!("array expected") };
            values.swap(0, 1);
            assert!(shape_accepts(&changed));
            assert!(!accepts(&changed), "accepted swapped enum ordinals");

            let mut changed = original.clone();
            let Statement::Return { exprs, .. } = &mut changed.functions[0].body[3] else { panic!("return expected") };
            let ExprKind::Binary { right, .. } = &mut exprs[0].kind else { panic!("conjunction expected") };
            let ExprKind::Binary { op, .. } = &mut right.kind else { panic!("co-spend comparison expected") };
            *op = BinaryOp::Ge;
            assert!(shape_accepts(&changed));
            assert!(!accepts(&changed), "accepted changed co-spend comparison");

            let mut changed = original.clone();
            let Statement::Return { exprs, .. } = &mut changed.functions[0].body[3] else { panic!("return expected") };
            let ExprKind::Binary { right, .. } = &mut exprs[0].kind else { panic!("conjunction expected") };
            let ExprKind::Binary { left, .. } = &mut right.kind else { panic!("co-spend comparison expected") };
            let ExprKind::Call { args, .. } = &mut left.kind else { panic!("input count expected") };
            args[0].kind = ExprKind::Identifier("raw".into());
            assert!(shape_accepts(&changed));
            assert!(!accepts(&changed), "accepted changed co-spend receiver");
            Ok(())
        })
        .unwrap();
}

#[test]
fn helper_values_preserve_struct_labels_and_call_bindings() {
    let source = r#"
        state PairState { int first; int second; }
        fn snapshot(int n) -> PairState {
            return PairState { first: n, second: n + 1 };
        }
        actor PairActor owns PairState {
            fn pick(int n) -> int {
                PairState { first: int picked, second: int other } = snapshot(n);
                PairState { first: int local, second: int sibling } = PairState { first: picked, second: other };
                return local + sibling;
            }
            entry check(int n) emits none { require(pick(n) >= 0); }
        }
        app Test { actor PairActor; }
    "#;
    let sources = SourceSet::discover_inline(PathBuf::from("helper-struct-values.ag"), source.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let (id, _) = model.app_actors.iter_with_ids().next().unwrap();
            let compiled = CompiledActors::from_model(&model)?;
            let original = compiled.contract(id)?;
            let reader = Reader::default();
            let accepts = |contract| values::actor(&reader, &reader, &model, id, contract).is_ok();
            let shape_accepts = |contract| functions::actor(&reader, &model, id, contract).is_ok();
            assert!(accepts(original));

            let mut changed = original.clone();
            let Statement::StateFunctionCallAssign { bindings, .. } = &mut changed.functions[1].body[0] else {
                panic!("state call binding expected")
            };
            bindings[0].field_name = "second".into();
            assert!(shape_accepts(&changed));
            assert!(!accepts(&changed), "accepted substituted call binding field");

            let mut changed = original.clone();
            let Statement::StructDestructure { expr, .. } = &mut changed.functions[1].body[1] else {
                panic!("struct destructure expected")
            };
            let ExprKind::StructLiteral { fields, .. } = &mut expr.kind else { panic!("struct literal expected") };
            fields[0].name = "second".into();
            assert!(shape_accepts(&changed));
            assert!(!accepts(&changed), "accepted substituted struct literal field");
            Ok(())
        })
        .unwrap();
}
