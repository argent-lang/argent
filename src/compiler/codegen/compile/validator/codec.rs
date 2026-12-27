//! Read the resolver's dispatch schemas and the retained Sil codec syntax.

use argent_artifact::dispatch::DispatchType;
use argent_validator::check::codec::{self, Field, Helper, Method, Schema, Serve, ServeSource, Syntax, Target, Type};
use argent_validator::check::{
    Error, matching,
    serve::{self, Lambda},
};
use silverscript_lang::ast::{ArrayDim, ContractAst, Expr, ExprKind, FunctionAst, StateFieldExpr, Statement, TypeBase, TypeRef};

use crate::compiler::model::dispatch::{DispatchTarget, MethodKey};
use crate::compiler::model::{AppCompilationContext, EntryModel, ResolvedType, ResolvedTypeBase, SilStateType};
use crate::compiler::resolve::Binding;
use crate::compiler::syntax::AuthoredEntryStatement;
use crate::compiler::syntax::node::{ChildEdge, DeclId, EntryId, RootSlot, SourceNodeCursor};
use crate::error::ArgentError;

use super::{CompiledActors, Reader};

fn sil_type(ty: &TypeRef) -> Type<'_> {
    match (&ty.base, ty.array_dims.as_slice()) {
        (TypeBase::Int, []) => Type::Int,
        (TypeBase::Bool, []) => Type::Bool,
        (TypeBase::Byte, []) => Type::Byte,
        (TypeBase::Byte, [ArrayDim::Dynamic]) => Type::Bytes,
        (TypeBase::Byte, [ArrayDim::Fixed(width)]) => Type::FixedBytes(*width),
        (TypeBase::Custom(name), []) => Type::Struct(name.as_bytes()),
        _ => Type::Other,
    }
}

impl<'i> Syntax for Reader<'i> {
    type Field = StateFieldExpr<'i>;

    fn signature<'a>(&self, f: &'a FunctionAst<'i>) -> (usize, bool, usize, Option<Type<'a>>) {
        (f.attributes.len(), f.returns_tuple, f.return_types.len(), f.return_types.first().map(sil_type))
    }

    fn codec_param<'a>(&self, f: &'a FunctionAst<'i>, index: usize) -> Option<(&'a [u8], Type<'a>)> {
        let param = f.params.get(index)?;
        Some((param.name.as_bytes(), sil_type(&param.type_ref)))
    }

    fn local<'a>(&self, stmt: &'a Statement<'i>) -> Option<(&'a [u8], Type<'a>, usize, &'a Expr<'i>)> {
        let Statement::VariableDefinition { type_ref, modifiers, name, expr: Some(expr), .. } = stmt else { return None };
        Some((name.as_bytes(), sil_type(type_ref), modifiers.len(), expr))
    }

    fn return_values<'a>(&self, stmt: &'a Statement<'i>) -> Option<&'a [Expr<'i>]> {
        let Statement::Return { exprs, .. } = stmt else { return None };
        Some(exprs)
    }

    fn index<'a>(&self, expr: &'a Expr<'i>) -> Option<(&'a Expr<'i>, &'a Expr<'i>)> {
        let ExprKind::ArrayIndex { source, index } = &expr.kind else { return None };
        Some((source, index))
    }

    fn structure<'a>(&self, expr: &'a Expr<'i>) -> Option<(&'a [u8], &'a [Self::Field])> {
        let ExprKind::StructLiteral { name, fields, .. } = &expr.kind else { return None };
        Some((name.as_bytes(), fields))
    }

    fn field_value<'a>(&self, field: &'a Self::Field) -> (&'a [u8], &'a Expr<'i>) {
        (field.name.as_bytes(), &field.expr)
    }

    fn block_site(&self, stmt: &Statement<'i>) -> Option<(usize, usize)> {
        let Statement::Block { span, .. } = stmt else { return None };
        Some((span.start(), span.end()))
    }
}

fn schema(model: &AppCompilationContext<'_>, actor: DeclId, ty: &ResolvedType, dispatch: &DispatchType) -> Option<Schema> {
    Some(match dispatch {
        DispatchType::Bool => Schema::Bool,
        DispatchType::Int => Schema::Int,
        DispatchType::Byte => Schema::Byte,
        DispatchType::Bytes { len } => Schema::FixedBytes(*len),
        DispatchType::Struct { fields } => {
            let ResolvedTypeBase::State(state) = ty.base else { return None };
            let source = model.source_state_id_by_decl(state).ok()?;
            let plan = model.state_lowering_by_id(actor).ok()?.source_representation(&source)?;
            let name = match plan.sil_type() {
                SilStateType::State => b"State".to_vec(),
                SilStateType::Source(planned) if planned == &source => planned.as_str().as_bytes().to_vec(),
                _ => return None,
            };
            let fields = fields
                .iter()
                .enumerate()
                .map(|(index, field)| {
                    let ty = model.types.state_fields.get(&(state, index))?;
                    Some(Field { name: field.name.as_bytes().to_vec(), schema: schema(model, actor, ty, &field.ty)? })
                })
                .collect::<Option<_>>()?;
            Schema::Struct { name, fields }
        }
    })
}

pub(super) fn method(model: &AppCompilationContext<'_>, actor: DeclId, key: MethodKey) -> Option<Method> {
    let method = model.types.dispatch_methods.get(&key)?;
    let layout = method.schema.layout().ok()?;
    if method.params.len() != method.schema.params.len() {
        return None;
    }
    let params = method
        .schema
        .params
        .iter()
        .zip(&method.params)
        .map(|(dispatch, ty)| schema(model, actor, ty, dispatch))
        .collect::<Option<_>>()?;
    let result = schema(model, actor, &method.result, &method.schema.result)?;
    Some(Method { method_id: layout.method_id, push_header: layout.push_header, statement_len: layout.statement_len, params, result })
}

fn helper(model: &AppCompilationContext<'_>, actor: DeclId, key: MethodKey, target: DispatchTarget) -> Option<Helper> {
    let (target, suffix) = match target {
        DispatchTarget::CovenantId => (Target::Covenant, ""),
        DispatchTarget::P2shInput => (Target::P2sh, "_p2sh"),
    };
    let name = format!("gen__dispatch_read_{}_{}_{}{suffix}", key.0.module.index(), key.0.index, key.1).into_bytes();
    Some(Helper { name, target, method: method(model, actor, key)? })
}

pub(super) fn serve(
    model: &AppCompilationContext<'_>,
    entry: EntryId,
    position: usize,
    authored: &AuthoredEntryStatement<'_>,
) -> Option<Serve> {
    let AuthoredEntryStatement::Serve { binders, span, .. } = authored else { return None };
    let target = SourceNodeCursor::new(entry.actor, RootSlot::Entry(entry.index))
        .child(ChildEdge::Body)
        .child(ChildEdge::Statement(position))
        .child(ChildEdge::CallTarget);
    let site = model.resolution.nodes().find(&target.address)?;
    let Binding::InterfaceMethod { interface, index } = model.resolution.bindings(entry.actor).sites.get(&site)? else {
        return None;
    };
    let method = method(model, entry.actor, (*interface, *index))?;
    let binders = binders.iter().map(|(name, _)| name.as_bytes().to_vec()).collect();
    Some(Serve { site: (span.start(), span.end()), binders, method })
}

impl<'i> ServeSource<AuthoredEntryStatement<'i>> for AppCompilationContext<'i> {
    fn serve_at(&self, entry: &EntryModel<'i>, position: usize, statement: &AuthoredEntryStatement<'i>) -> Option<Serve> {
        serve(self, entry.id, position, statement)
    }
}

pub(super) fn actor(
    model: &AppCompilationContext<'_>,
    id: DeclId,
    contract: &ContractAst<'_>,
) -> Result<(), Error<DeclId, ArgentError>> {
    let reader = Reader::default();
    let helpers = model
        .dispatch
        .called_methods(id)
        .into_iter()
        .map(|(key, target)| helper(model, id, key, target))
        .collect::<Option<Vec<_>>>()
        .ok_or(Error::Actor(id, "missing dispatch reader schema"))?;
    if !codec::check(&reader, contract, &helpers) {
        return Err(Error::Actor(id, "dispatch reader codec"));
    }
    let actor = model.actor_by_decl(id).map_err(Error::Lookup)?;
    for (index, entry) in actor.entries.iter().enumerate() {
        let entry_id = EntryId { actor: id, index };
        let resolved = model.entry_model_by_id(entry_id).map_err(Error::Lookup)?;
        let authored = model.resolution.entry_body(entry_id).map_err(Error::Lookup)?;
        if !codec::check_serve(&reader, model, entry, resolved, authored, contract) {
            return Err(Error::Entry(id, index, "dispatch serve codec"));
        }
        for (position, statement) in authored.iter().enumerate() {
            let AuthoredEntryStatement::Serve { prefix, answer, .. } = statement else { continue };
            let method = serve(model, entry_id, position, statement).ok_or(Error::Entry(id, index, "missing serve declaration"))?;
            let ordinal =
                matching::unique(&reader, contract, entry.name.as_bytes()).ok_or(Error::Entry(id, index, "missing service entry"))?;
            let source = Lambda {
                environment: super::access::environment(model, entry_id).map_err(Error::Lookup)?,
                method: &method,
                prefix,
                answer: answer.as_ref(),
            };
            if !serve::check(
                &reader,
                &reader,
                &reader,
                model,
                super::values::BodyKey::entry(entry_id),
                source,
                &contract.functions[ordinal],
            ) {
                return Err(Error::Entry(id, index, "authored serve body or return value"));
            }
        }
    }
    Ok(())
}

pub(super) fn check(model: &AppCompilationContext<'_>, actors: &CompiledActors<'_>) -> Result<(), Error<DeclId, ArgentError>> {
    for (id, _) in model.app_actors.iter_with_ids() {
        actor(model, id, actors.contract(id).map_err(Error::Lookup)?)?;
    }
    Ok(())
}
