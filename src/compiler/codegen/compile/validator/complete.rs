//! Supply the resolved facts for the extracted entry check.

use argent_validator::check::{
    Error, complete,
    prelude::{Expansion, Family},
};

use crate::compiler::{
    model::{AppCompilationContext, EntryModel},
    syntax::node::DeclId,
};
use crate::error::{ArgentError, Result};

use super::{CompiledActors, Reader, body, destinations, diagnostic, prefix::AppFacts, prelude::expansion};

struct Facts<'m, 'i> {
    model: &'m AppCompilationContext<'i>,
    app: &'m AppFacts,
}

impl<'m, 'i> complete::Facts<DeclId, EntryModel<'i>, ArgentError, body::EntryBody<'m, 'i>> for Facts<'m, 'i> {
    fn families(&self) -> &[Family] {
        &self.app.families
    }

    fn expansions(&self, id: DeclId) -> Result<Vec<Expansion>> {
        expansion::source(self.model, id)
    }

    fn prelude(&self, entry: &EntryModel<'i>) -> Result<complete::Prelude> {
        self.app.entry(self.model, entry)
    }

    fn body(&self, entry: &EntryModel<'i>) -> Result<body::EntryBody<'m, 'i>> {
        let resolved = self.model.entry_model_by_id(entry.id)?;
        body::facts(self.model, resolved)
    }
}

pub(super) fn check<'i>(model: &AppCompilationContext<'i>, actors: &CompiledActors<'i>) -> Result<()> {
    let app = AppFacts::new(model)?;
    for (id, _) in model.app_actors.iter_with_ids() {
        app.check_routes(model, id, actors.contract(id)?)?;
        check_destinations(model, id)?;
    }
    let facts = Facts { model, app: &app };
    complete::check(&readers(), model, actors, &facts).map_err(|error| diagnostic(model, error))
}

fn readers<'i>() -> complete::Readers<Reader<'i>, Reader<'i>, Reader<'i>, Reader<'i>> {
    let reader = Reader::default;
    complete::Readers { syntax: reader(), current: reader(), observe: reader(), spawn: reader() }
}

fn check_destinations(model: &AppCompilationContext<'_>, id: DeclId) -> Result<()> {
    for entry in model.actor_models[&id].entries() {
        if !destinations::entry(model, entry)? {
            return Err(diagnostic(
                model,
                Error::Entry(id, entry.id.index, "resolved successor destination differs from its declaration"),
            ));
        }
    }
    Ok(())
}

#[cfg(test)]
pub(super) mod tests {
    use silverscript_lang::ast::ContractAst;
    pub(in crate::compiler::codegen::compile::validator) fn check_actor<'i>(
        model: &AppCompilationContext<'i>,
        id: DeclId,
        contract: &ContractAst<'i>,
        app: &AppFacts,
    ) -> Result<()> {
        app.check_routes(model, id, contract)?;
        check_destinations(model, id)?;
        complete::actor(&readers(), model, id, contract, &Facts { model, app }).map_err(|error| diagnostic(model, error))
    }
    use super::*;
    use crate::compiler::{loader::SourceSet, model::default_route_planner};

    #[test]
    fn complete_gate_visits_all_entries_and_requires_the_entire_matched_function() {
        let source = r#"
            interface Wire { fn status(int value) -> bool; }
            actor Client {
                entry first(int n) emits none { require(n >= 0); }
                entry second(int n) emits none { require(n >= 1); }
            }
            actor Service implements Wire {
                entry poll(int n) emits none { require(n >= 2); }
                entry status(int n) emits none {
                    require(n >= 3);
                    serve Wire::status as |value| => value >= n;
                }
            }
            app Test { actor Client; actor Service; }
        "#;
        let sources = SourceSet::discover_inline("complete.ag".into(), source.to_owned()).unwrap();
        sources
            .with_resolved(|program| {
                let model = AppCompilationContext::from_resolved(&program, None, &Default::default(), &default_route_planner)?;
                let mut compiled = CompiledActors::from_model(&model)?;
                let app = AppFacts::new(&model)?;
                let facts = Facts { model: &model, app: &app };
                let validate = |actors: &CompiledActors<'_>| {
                    complete::check(&readers(), &model, actors, &facts).map_err(|error| diagnostic(&model, error))
                };
                validate(&compiled)?;

                for (id, name) in model.app_actors.iter_with_ids() {
                    for entry in model.actor_models[&id].entries() {
                        let entry_name = &entry.source().name;
                        let contract = compiled.contract(id)?;
                        let position = contract.functions.iter().position(|f| f.entrypoint && &f.name == entry_name).unwrap();
                        let target = &contract.functions[position];
                        let actor = app.actor(&model, id, contract)?;
                        let start = super::super::prefix::entry_end(&model, entry, target, contract, &actor)?;
                        assert!(start < target.body.len());
                        if entry_name == "status" {
                            assert!(start > 0);
                        }
                        let original = target.clone();
                        let target = &mut compiled.contracts.get_mut(&id).unwrap().contract.functions[position];
                        target.body.truncate(start);
                        let error = validate(&compiled).unwrap_err().to_string();
                        assert!(
                            error.contains(&format!("`{name}::{entry_name}`: authored entry body differs from retained Sil")),
                            "{error}"
                        );
                        compiled.contracts.get_mut(&id).unwrap().contract.functions[position] = original;
                    }
                }

                let id = model.types.names["Service"];
                let functions = &mut compiled.contracts.get_mut(&id).unwrap().contract.functions;
                let position = functions.iter().position(|f| f.entrypoint && f.name == "status").unwrap();
                functions.push(functions[position].clone());
                let error = validate(&compiled).unwrap_err().to_string();
                assert!(error.contains("`Service::status`: expected exactly one matching Sil entry"), "{error}");
                compiled.contracts.get_mut(&id).unwrap().contract.functions.pop();
                compiled.contracts.get_mut(&id).unwrap().contract.functions.remove(position);
                let error = validate(&compiled).unwrap_err().to_string();
                assert!(error.contains("`Service::status`: expected exactly one matching Sil entry"), "{error}");
                Ok(())
            })
            .unwrap();
    }
}
