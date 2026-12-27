//! Borrow helper declarations, bodies and source clause shapes.

use argent_validator::ast::Cardinality;
use argent_validator::check::helpers::{self, DigestLayout, Dimension, RangeSource, ReturnType, Statement, StorageField, Syntax};
use silverscript_lang::ast::{self as sil, ArrayDim, FunctionAst, TypeBase};

use super::{AppCompilationContext, CompiledActors, ContractAst, DeclId, Reader, Result, check::Model, diagnostic};
use crate::compiler::model::{ContractStateLowering, SilStateType, SourceStateId};
use crate::compiler::syntax::node::RootSlot;
use crate::compiler::syntax::{self, EntryDecl, ObserveDecl, ObservedActorDecl, SpawnDecl, SpawnOutputDecl};

impl Syntax for Reader<'_> {
    fn attributes_len(&self, f: &FunctionAst<'_>) -> usize {
        f.attributes.len()
    }

    fn returns_tuple(&self, f: &FunctionAst<'_>) -> bool {
        f.returns_tuple
    }

    fn returns_len(&self, f: &FunctionAst<'_>) -> usize {
        f.return_types.len()
    }

    fn return_type(&self, f: &FunctionAst<'_>, i: usize) -> Option<ReturnType> {
        let ty = f.return_types.get(i)?;
        Some(match (&ty.base, ty.array_dims.as_slice()) {
            (TypeBase::Int, []) => ReturnType::Int,
            (TypeBase::Byte, [ArrayDim::Fixed(32)]) => ReturnType::Bytes32,
            _ => ReturnType::Other,
        })
    }

    fn custom_parameter_type<'a>(&self, f: &'a FunctionAst<'_>, i: usize) -> Option<&'a [u8]> {
        let ty = &f.params.get(i)?.type_ref;
        match (&ty.base, ty.array_dims.as_slice()) {
            (TypeBase::Custom(name), []) => Some(name.as_bytes()),
            _ => None,
        }
    }

    fn statement<'a>(&self, s: &'a Self::S) -> Statement<'a, Self::E> {
        match s {
            sil::Statement::Require { expr, message, .. } => Statement::Require(expr, message.is_some()),
            sil::Statement::Return { exprs, .. } => Statement::Return(exprs),
            _ => Statement::Other,
        }
    }
}

fn cardinality(cardinality: &syntax::Cardinality) -> Cardinality {
    match cardinality {
        syntax::Cardinality::One => Cardinality::One,
        syntax::Cardinality::Range { .. } => Cardinality::Range,
    }
}

impl RangeSource for Reader<'_> {
    type Observe = ObserveDecl;
    type Observed = ObservedActorDecl;
    type Spawn = SpawnDecl;
    type SpawnOutput = SpawnOutputDecl;

    fn observes<'a>(&self, entry: &'a EntryDecl) -> &'a [ObserveDecl] {
        &entry.observes
    }

    fn observed_inputs<'a>(&self, observe: &'a ObserveDecl) -> &'a [ObservedActorDecl] {
        &observe.inputs
    }

    fn observed_outputs<'a>(&self, observe: &'a ObserveDecl) -> &'a [ObservedActorDecl] {
        &observe.outputs
    }

    fn observed_cardinality(&self, observed: &ObservedActorDecl) -> Cardinality {
        cardinality(&observed.cardinality)
    }

    fn spawns<'a>(&self, entry: &'a EntryDecl) -> &'a [SpawnDecl] {
        &entry.spawns
    }

    fn spawn_outputs<'a>(&self, spawn: &'a SpawnDecl) -> &'a [SpawnOutputDecl] {
        &spawn.outputs
    }

    fn spawned_cardinality(&self, output: &SpawnOutputDecl) -> Cardinality {
        cardinality(&output.cardinality)
    }
}

struct States<'m, 'src> {
    model: &'m AppCompilationContext<'src>,
    lowering: &'m ContractStateLowering,
}

impl DigestLayout for States<'_, '_> {
    type State = SourceStateId;

    fn state_for_helper(&self, helper: &[u8]) -> Option<SourceStateId> {
        let name = str::from_utf8(helper.strip_prefix(helpers::DIGEST_PREFIX)?).ok()?;
        self.model.source_state_id(name).ok()
    }

    fn authored_type(&self, state: &SourceStateId) -> Option<&[u8]> {
        match self.lowering.source_representation(state)?.sil_type() {
            SilStateType::State => Some(b"State"),
            SilStateType::Source(named) if named == state => Some(named.as_str().as_bytes()),
            _ => None,
        }
    }

    fn fields_len(&self, state: &SourceStateId) -> Option<usize> {
        Some(self.model.storage_state_by_source(state).ok()?.fields.len())
    }

    fn field(&self, state: &SourceStateId, index: usize) -> Option<StorageField<'_>> {
        let field = self.model.storage_state_by_source(state).ok()?.fields.get(index)?;
        let dimension = match field.ty.array {
            None => Dimension::Scalar,
            Some(syntax::ArrayDim::Fixed(_)) => Dimension::Fixed,
            Some(syntax::ArrayDim::Dynamic) => Dimension::Dynamic,
        };
        Some(StorageField {
            name: field.name.as_bytes(),
            type_name: field.ty.name.as_bytes(),
            dimension,
            actor_type: field.ty.is_actor_type(),
            virtual_slot: field.virtual_slot,
        })
    }

    fn expansion(&self, state: &SourceStateId, field: &[u8]) -> Option<Option<SourceStateId>> {
        let source = self.model.state_by_source(state).ok()?;
        let Some(expansion) = &source.expansion else { return Some(None) };
        let Some((index, digest)) = expansion.digests.iter().enumerate().find(|(_, digest)| digest.field.as_bytes() == field) else {
            return Some(None);
        };
        let nested = if let Some(id) = self.model.state_decl_id_by_source(state) {
            let target = self.model.bound_state_use(id, RootSlot::DigestState(index)).ok()?;
            self.model.source_state_id_by_decl(target).ok()?
        } else {
            self.model.source_state_id(&digest.state).ok()?
        };
        Some(Some(nested))
    }
}

pub(super) fn check_actor(model: &AppCompilationContext<'_>, id: DeclId, sil: &ContractAst<'_>) -> Result<()> {
    let entries = model.entries(id)?;
    let reader = Reader::default();
    if !helpers::check(&reader, entries, sil) {
        return Err(diagnostic(model, argent_validator::check::Error::Actor(id, "checked range index helper differs from source")));
    }
    let states = States { model, lowering: model.state_lowering_by_id(id)? };
    if !helpers::check_digests(&reader, &states, sil) {
        return Err(diagnostic(
            model,
            argent_validator::check::Error::Actor(id, "state digest helper differs from source storage layout"),
        ));
    }
    Ok(())
}

pub(super) fn check(model: &AppCompilationContext<'_>, actors: &CompiledActors<'_>) -> Result<()> {
    for (id, _) in model.app_actors.iter_with_ids() {
        check_actor(model, id, actors.contract(id)?)?;
    }
    Ok(())
}
