//! Emits one selected Argent app as Sil, artifact, and manifest files.
//! The build path compiles retained contract ASTs and formats those same nodes.

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use serde_json::{Value, json};

use super::abi::sil_abi_artifact;
use super::compile::CompiledActors;
use super::manifest_path;
use crate::artifact::*;
use crate::compiler::loader::ResolvedModules;
use crate::compiler::model::{AppCompilationContext, InteractionLocation, InteractionSource, ResolvedSuccessor};
use crate::compiler::syntax::body::RouteArity;
use crate::compiler::syntax::word;
use crate::compiler::syntax::*;
use crate::error::{ArgentError, Result};

use super::sil::*;

use super::artifact;
#[cfg(test)]
mod leader_delegate_tests;
#[cfg(test)]
mod tests;

pub(crate) fn emit_build_model(
    program: &ResolvedModules,
    model: &AppCompilationContext<'_>,
    out_dir: impl AsRef<Path>,
) -> Result<Artifact> {
    let out_dir = out_dir.as_ref();
    let sil_dir = out_dir.join("sil");
    let compiled_actors = CompiledActors::from_model(model)?;
    let formatted_sil = model
        .app_actors
        .iter_with_ids()
        .map(|(id, actor)| Ok((actor, compiled_actors.format_actor(id)?)))
        .collect::<Result<BTreeMap<_, _>>>()?;
    let manifest = emit_manifest(program, model)?;
    let artifact = project_compiled_artifact(program, model, &compiled_actors)?;
    let mut artifact_json = silverscript_abi::to_pretty_json(&artifact).map_err(|err| ArgentError::new(err.to_string()))?;
    artifact_json.push('\n');

    if sil_dir.exists() {
        fs::remove_dir_all(&sil_dir).map_err(|err| ArgentError::at(&sil_dir, err.to_string()))?;
    }
    fs::create_dir_all(&sil_dir).map_err(|err| ArgentError::at(&sil_dir, err.to_string()))?;
    for (actor, sil) in &formatted_sil {
        let path = sil_dir.join(format!("{actor}.sil"));
        fs::write(&path, sil).map_err(|err| ArgentError::at(path, err.to_string()))?;
    }

    fs::write(out_dir.join("manifest.json"), manifest)
        .map_err(|err| ArgentError::at(out_dir.join("manifest.json"), err.to_string()))?;

    fs::write(out_dir.join("artifact.json"), artifact_json)
        .map_err(|err| ArgentError::at(out_dir.join("artifact.json"), err.to_string()))?;
    Ok(artifact)
}

fn emit_manifest(program: &ResolvedModules, model: &AppCompilationContext<'_>) -> Result<String> {
    let mut actors = Vec::new();
    for (actor_id, _) in model.app_actors.iter_with_ids() {
        let actor = model.actor_by_decl(actor_id)?;
        let mut entries = Vec::new();
        for (entry_idx, entry) in actor.entries.iter().enumerate() {
            let entry_model = model.entry_model_by_id(crate::compiler::syntax::node::EntryId { actor: actor_id, index: entry_idx })?;
            let emits = match &entry_model.source().emits {
                EmitSpec::None => json!({ "kind": "none" }),
                EmitSpec::DynamicScript { name } => json!({ "kind": "dynamic_script", "name": name }),
                EmitSpec::Outputs(_) => {
                    let outputs = entry_model
                        .current()
                        .outputs()
                        .iter()
                        .map(|interaction| {
                            let InteractionSource::CurrentOutput(output) = interaction.source() else {
                                unreachable!("current entry outputs are emits outputs");
                            };
                            let auth_index = match interaction.location() {
                                InteractionLocation::FromStart(index) => Some(index),
                                InteractionLocation::Range { .. } | InteractionLocation::FromEnd(_) => None,
                            };
                            let mut value = json!({
                                "name": &output.name,
                                "auth_index": auth_index,
                                "actors": &output.actors,
                            });
                            if let Some((minimum, maximum)) = interaction.cardinality().range_bounds() {
                                value["cardinality"] = json!({ "kind": "range", "minimum": minimum, "maximum": maximum });
                            }
                            value
                        })
                        .collect::<Vec<_>>();
                    json!({ "kind": "outputs", "outputs": outputs })
                }
            };
            let mut consumes = Vec::new();
            for interaction in entry_model.current().inputs() {
                let InteractionSource::Consume(consume) = interaction.source() else {
                    unreachable!("current entry inputs are consumes");
                };
                let mut value = json!({ "name": &consume.name, "actor": &consume.actor });
                if let Some((minimum, maximum)) = interaction.cardinality().range_bounds() {
                    value["cardinality"] = json!({ "kind": "range", "minimum": minimum, "maximum": maximum });
                }
                consumes.push(value);
            }
            let mut routes = Vec::new();
            for route in entry_model.routes() {
                let successor = match &route.successor {
                    ResolvedSuccessor::ExactSelf => json!({ "kind": "exact_self" }),
                    ResolvedSuccessor::Constructed { actor, arity, .. } => {
                        let (_, state) = model.resolution.route_texts(entry_model.id, route.id)?;
                        let mut value = json!({
                            "kind": "constructed",
                            "actor": actor.display(entry, entry_model.id, route.id, model)?,
                            "state": state.map(compact_expr),
                        });
                        if *arity == RouteArity::Many {
                            value["arity"] = json!("many");
                        }
                        value
                    }
                };
                routes.push(json!({ "output": &route.output, "successor": successor }));
            }
            entries.push(json!({
                "name": &entry.name,
                "kind": match entry.kind {
                    EntryKind::Leader => word::LEADER,
                    EntryKind::Delegate => word::DELEGATE,
                },
                "emits": emits,
                "consumes": consumes,
                "routes": routes,
            }));
        }
        actors.push(json!({
            "name": &actor.name,
            "state": actor.authored_state(),
            "sil": format!("sil/{}.sil", actor.name),
            "entries": entries,
        }));
    }
    let mut manifest = json!({
        "app": &model.app_name,
        "root": manifest_path(program.root_path()),
        "modules": program.module_paths().map(manifest_path).collect::<Vec<_>>(),
        "templates": model.app_actors.iter().map(|actor| json!({
            "actor": actor,
            "symbol": hidden_template_name(actor),
            "hash": Value::Null,
        })).collect::<Vec<_>>(),
        "actors": actors,
    });
    if model.open_lineage {
        manifest["open_lineage"] = json!(true);
    }
    let mut out = serde_json::to_string_pretty(&manifest).map_err(|err| ArgentError::new(err.to_string()))?;
    out.push('\n');
    Ok(out)
}

fn project_compiled_artifact(
    program: &ResolvedModules,
    model: &AppCompilationContext<'_>,
    compiled_actors: &CompiledActors<'_>,
) -> Result<Artifact> {
    let (sil_abi, bases) = sil_abi_artifact(model, compiled_actors)?;
    let draft = artifact::TemplatePlanDraft::new(model, &sil_abi.contracts)?;
    let requests = draft.context_requests(model)?;
    let contexts = requests
        .iter()
        .map(|(actor, request)| Ok((*actor, compiled_actors.compile_context(*actor, &request.args)?)))
        .collect::<Result<BTreeMap<_, _>>>()?;
    let artifact = artifact::emit_artifact_compiled(program, model, sil_abi, draft, &requests, &contexts)?;
    super::compile::check_backend(model, &bases, &requests, &contexts, &artifact)?;
    super::compile::coverage::check(model, &artifact)?;
    super::compile::interactions::check(model, &artifact)?;
    CompiledActors::check_artifact_signatures(model, &artifact)?;
    CompiledActors::check_artifact_witnesses(model, &artifact)?;
    CompiledActors::check_artifact_layout(model, &artifact)?;
    compiled_actors.check_artifact_structs(model, &artifact)?;
    CompiledActors::check_artifact_links(model, &artifact)?;
    compiled_actors.check_constants(model, &artifact)?;
    super::compile::fixed::check(model, compiled_actors, &artifact)?;
    super::compile::routes::check(model, compiled_actors, &artifact)?;
    Ok(artifact)
}
