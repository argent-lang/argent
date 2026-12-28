use super::{AppCompilationContext, CompiledActors, PathBuf, Reader, SourceSet, default_route_planner};
use argent_validator::check::functions;
use silverscript_lang::ast::Statement;

#[test]
fn every_authored_helper_and_nested_branch_is_checked() {
    let source = r#"
        fn twice(int x) -> int { return x + x; }
        actor Counter {
            fn step(int n) -> int {
                int delta = 1;
                if (n > 0) { delta = twice(n); } else { delta = 3; }
                return delta;
            }
            entry use_step(int n) emits none { require(step(n) > 0); }
        }
        app Test { actor Counter; }
    "#;
    let sources = SourceSet::discover_inline(PathBuf::from("helpers.ag"), source.to_owned()).unwrap();
    sources
        .with_resolved(|program| {
            let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
            let (id, _) = model.app_actors.iter_with_ids().next().unwrap();
            let compiled = CompiledActors::from_model(&model)?;
            let original = compiled.contract(id)?;
            let accepts = |contract| functions::actor(&Reader::default(), &model, id, contract).is_ok();
            assert!(accepts(original));
            let mut changed = original.clone();
            changed.functions.remove(0);
            assert!(!accepts(&changed));
            let mut changed = original.clone();
            changed.functions.push(changed.functions[1].clone());
            assert!(!accepts(&changed));
            let mut changed = original.clone();
            changed.functions[0].body.clear();
            assert!(!accepts(&changed));
            let mut changed = original.clone();
            let Statement::If { else_branch: Some(body), .. } = &mut changed.functions[1].body[1] else { panic!("if expected") };
            body.clear();
            assert!(!accepts(&changed));
            Ok(())
        })
        .unwrap();
}
