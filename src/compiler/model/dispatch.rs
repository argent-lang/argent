//! Bind public methods and validate dispatch sites before Sil lowering.

use std::collections::{BTreeMap, BTreeSet};

use argent_artifact::dispatch::{DISPATCH_CODEC_VERSION, DispatchBus, DispatchField, DispatchLayout, DispatchMethod, DispatchType};
use silverscript_lang::ast::{
    Expr, ExprKind, Span, Statement,
    visit::{AstVisitorMut, walk_expr_mut, walk_statement_mut},
};

use crate::compiler::loader::{ResolvedDeclaration, ResolvedModules};
use crate::compiler::resolve::{Binding, ResolvedName};
use crate::compiler::syntax::node::{ChildEdge, DeclId, EntryId, RootSlot, SourceNodeCursor, SymbolKind};
use crate::compiler::syntax::source::Origin;
use crate::compiler::syntax::{ArrayDim, AuthoredEntryStatement, EntryKind, word};
use crate::error::{ArgentError, Result};

use super::source_values::{SourceValueResolver, SourceValueType};
use super::{AppCompilationContext, ResolvedType, ResolvedTypeBase, TypeTable};

#[cfg(test)]
mod tests;

pub(crate) type MethodKey = (DeclId, usize);

#[derive(Debug)]
pub(crate) struct MethodPlan {
    pub(crate) schema: DispatchMethod,
    pub(crate) layout: DispatchLayout,
    pub(crate) params: Vec<ResolvedType>,
    pub(crate) result: ResolvedType,
}

#[derive(Debug, Default)]
pub(crate) struct DispatchPlan {
    pub(crate) has_bus: bool,
    pub(crate) serves: BTreeMap<EntryId, MethodKey>,
    calls: CallSites,
}

impl DispatchPlan {
    pub(crate) fn bus(&self, entry: EntryId, types: &TypeTable) -> Option<DispatchBus> {
        self.has_bus.then(|| match self.serves.get(&entry) {
            Some(key) => DispatchBus::Serve { method: types.dispatch_methods[key].schema.clone() },
            None => DispatchBus::Empty,
        })
    }

    pub(crate) fn call(&self, owner: DeclId, span: Span<'_>) -> Option<MethodKey> {
        self.calls.get(&(owner, span.start(), span.end())).copied()
    }

    pub(crate) fn called_methods(&self, actor: DeclId) -> BTreeSet<MethodKey> {
        self.calls.iter().filter_map(|((owner, _, _), key)| (*owner == actor).then_some(*key)).collect()
    }

    pub(crate) fn build(model: &AppCompilationContext<'_>, constants: &super::ConstResolver) -> Result<Self> {
        let mut plan = Self::default();
        for (owner, _) in model.app_actors.iter_with_ids() {
            let actor = model.actor_by_decl(owner)?;
            let bound = &model.resolution.bindings(owner).names;
            let mut implemented = BTreeMap::new();
            for interface in &actor.implements {
                let ResolvedName::Declaration(id) = bound[interface] else { unreachable!("bound interface declaration") };
                if implemented.insert(id, interface).is_some() {
                    return Err(ArgentError::at(
                        model.resolution.declaration_path(owner),
                        format!("repeated implements `{interface}`"),
                    ));
                }
                plan.has_bus = true;
            }
            let mut served = BTreeSet::new();
            for (index, entry) in actor.entries.iter().enumerate() {
                let id = EntryId { actor: owner, index };
                let body = model.resolution.entry_body(id)?;
                let cursor = SourceNodeCursor::new(owner, RootSlot::Entry(index)).child(ChildEdge::Body);
                for (index, stmt) in body.iter().enumerate() {
                    let AuthoredEntryStatement::Serve { interface, method, method_span, binders, .. } = stmt else { continue };
                    let name = interface.segments.join("::");
                    let target = cursor.child(ChildEdge::Statement(index)).child(ChildEdge::CallTarget);
                    let target = model.resolution.nodes().find(&target.address).expect("indexed serve method");
                    let Binding::InterfaceMethod { interface, index } = model.resolution.bindings(owner).sites[&target] else {
                        unreachable!("bound serve method")
                    };
                    let error = |message| source_error(model.resolution, owner, *method_span, message);
                    if !implemented.contains_key(&interface) {
                        return Err(error(format!("actor `{}` must implement `{name}` to `serve {name}::{method}`", actor.name)));
                    }
                    if entry.kind == EntryKind::Delegate {
                        return Err(error(format!(
                            "a delegate cannot `serve {name}::{method}` because serving requires the slot-zero leader"
                        )));
                    }
                    let key = (interface, index);
                    let spec = &model.types.dispatch_methods[&key];
                    if binders.len() != spec.params.len() {
                        return Err(error(format!(
                            "serve `{name}::{method}` expects {} binders, got {}",
                            spec.params.len(),
                            binders.len()
                        )));
                    }
                    plan.serves.insert(id, key);
                    served.insert(key);
                }
            }
            for (key, method) in &model.types.dispatch_methods {
                if let Some(name) = implemented.get(&key.0)
                    && !served.contains(key)
                {
                    return Err(ArgentError::at(
                        model.resolution.declaration_path(owner),
                        format!("actor `{}` implements `{name}` but has no serve for `{name}::{}`", actor.name, method.schema.method),
                    ));
                }
            }
            let mut visitor = CallPlanner::new(model, owner, constants);
            for (index, _) in actor.entries.iter().enumerate() {
                let entry = EntryId { actor: owner, index };
                visitor.serving_entry = plan.serves.contains_key(&entry);
                for stmt in model.resolution.entry_body(entry)? {
                    if let AuthoredEntryStatement::Serve { answer, .. } = stmt {
                        let spec = &model.types.dispatch_methods[&plan.serves[&entry]];
                        visitor.check_dispatch_value(answer, &SourceValueType::declared(&spec.result), "serve result");
                    }
                    stmt.visit_with(&mut visitor);
                }
            }
            plan.calls.extend(visitor.finish()?);
        }
        Ok(plan)
    }
}

impl AppCompilationContext<'_> {
    pub(crate) fn dispatch_call(&self, owner: DeclId, span: Span<'_>) -> Option<(MethodKey, &MethodPlan)> {
        let key = self.dispatch.call(owner, span)?;
        Some((key, &self.types.dispatch_methods[&key]))
    }
}

impl TypeTable {
    pub(super) fn build_dispatch_methods(&mut self, program: &ResolvedModules<'_>, declarations: BTreeSet<DeclId>) -> Result<()> {
        for id in declarations.into_iter().filter(|id| id.kind() == SymbolKind::Interface) {
            let ResolvedDeclaration::Interface(interface) = program.declaration(id) else { unreachable!() };
            for (index, method) in interface.methods.iter().enumerate() {
                let params =
                    method.params.iter().map(|param| Self::resolve_type(program, id, &param.ty)).collect::<Result<Vec<_>>>()?;
                let result = Self::resolve_type(program, id, method.return_ty.as_ref().expect("interface result type"))?;
                let field = |ty: &ResolvedType, edge| {
                    let cursor = SourceNodeCursor::new(id, RootSlot::InterfaceMethod(index)).child(edge);
                    let site = program.nodes().find(&cursor.address).expect("indexed interface type");
                    let origin = program.nodes().node(site).origin;
                    schema_type(program, self, ty, origin, None, &mut BTreeSet::new())
                };
                let schema = DispatchMethod {
                    version: DISPATCH_CODEC_VERSION,
                    interface: interface.name.clone(),
                    method: method.name.clone(),
                    params: params
                        .iter()
                        .enumerate()
                        .map(|(index, ty)| field(ty, ChildEdge::ParamType(index)))
                        .collect::<Result<_>>()?,
                    result: field(&result, ChildEdge::ReturnType)?,
                };
                let layout = schema.layout().map_err(|error| {
                    let cursor = SourceNodeCursor::new(id, RootSlot::InterfaceMethod(index)).child(ChildEdge::Name);
                    let site = program.nodes().find(&cursor.address).expect("indexed interface method");
                    program.error_at_origin(
                        program.nodes().node(site).origin,
                        format!("interface method `{}::{}`: {error}", interface.name, method.name),
                    )
                })?;
                self.dispatch_methods.insert((id, index), MethodPlan { schema, layout, params, result });
            }
        }
        Ok(())
    }
}

fn schema_type(
    program: &ResolvedModules<'_>,
    types: &TypeTable,
    ty: &ResolvedType,
    origin: Origin,
    field_name: Option<(&str, &str)>,
    visiting: &mut BTreeSet<DeclId>,
) -> Result<DispatchType> {
    let error = |message: String| {
        let message = match field_name {
            Some((state, field)) => format!("state `{state}` field `{field}`: {message}"),
            None => message,
        };
        program.error_at_origin(origin, message)
    };
    match (&ty.base, ty.array) {
        (ResolvedTypeBase::Builtin(name), None) if name == "bool" => Ok(DispatchType::Bool),
        (ResolvedTypeBase::Builtin(name), None) if name == "int" => Ok(DispatchType::Int),
        (ResolvedTypeBase::Builtin(name), None) if name == "byte" => Ok(DispatchType::Byte),
        (ResolvedTypeBase::Builtin(name), Some(ArrayDim::Fixed(len))) if name == "byte" && len > 0 => Ok(DispatchType::Bytes { len }),
        (ResolvedTypeBase::State(id), None) => {
            let ResolvedDeclaration::State(state) = program.declaration(*id) else { unreachable!() };
            if state.expansion.is_some() || state.fields.is_empty() || !visiting.insert(*id) {
                return Err(error(format!("state `{}` has no fixed dispatch layout", state.name)));
            }
            let mut fields = Vec::new();
            for (index, field) in state.fields.iter().enumerate() {
                let slot = if field.virtual_slot { RootSlot::FieldName(index) } else { RootSlot::FieldType(index) };
                let cursor = SourceNodeCursor::new(*id, slot);
                let site = program.nodes().find(&cursor.address).expect("indexed state field");
                let field_origin = program.nodes().node(site).origin;
                if field.virtual_slot {
                    return Err(program.error_at_origin(
                        field_origin,
                        format!("virtual field `{}.{}` has no fixed dispatch layout", state.name, field.name),
                    ));
                }
                let ty = schema_type(
                    program,
                    types,
                    &types.state_fields[&(*id, index)],
                    field_origin,
                    Some((&state.name, &field.name)),
                    visiting,
                )?;

                fields.push(DispatchField { name: field.name.clone(), ty });
            }
            visiting.remove(id);
            Ok(DispatchType::Struct { fields })
        }
        _ => Err(error("dispatch fields require bool, int, byte, nonempty fixed bytes, or a fixed-layout state".into())),
    }
}

type CallSite = (DeclId, usize, usize);
type CallSites = BTreeMap<CallSite, MethodKey>;

struct CallPlanner<'a, 'src> {
    source: SourceValueResolver<'a, 'src>,
    model: &'a AppCompilationContext<'src>,
    owner: DeclId,
    calls: CallSites,
    serving_entry: bool,
    error: Option<ArgentError>,
}

impl<'a, 'src> CallPlanner<'a, 'src> {
    fn new(model: &'a AppCompilationContext<'src>, owner: DeclId, constants: &super::ConstResolver) -> Self {
        Self {
            source: SourceValueResolver::new(model.resolution, &model.types, owner, constants),
            model,
            owner,
            calls: BTreeMap::new(),
            serving_entry: false,
            error: None,
        }
    }

    fn reject(&mut self, span: Span<'_>, message: String) {
        self.error.get_or_insert_with(|| source_error(self.model.resolution, self.owner, span, message));
    }

    fn check_value(&mut self, expr: &Expr<'_>, expected: &SourceValueType, context: &str) {
        let Some(actual) = self.source.expression(expr) else { return };
        if let ExprKind::String(text) = &expr.kind
            && matches!(&expected.base, ResolvedTypeBase::Builtin(name) if name == "byte")
            && expected.dimensions == [silverscript_lang::ast::ArrayDim::Fixed(text.len())]
        {
            return;
        }
        if actual.base != expected.base || actual.has_proven_shape_mismatch(expected) {
            self.reject(
                expr.span,
                format!("{context} expects `{}`, got `{}`", self.source.display(expected), self.source.display(&actual)),
            );
        }
    }

    fn check_dispatch_value(&mut self, expr: &Expr<'_>, expected: &SourceValueType, context: &str) {
        self.require_named_literals(expr, context);
        self.check_value(expr, expected, context);
    }

    fn require_named_literals(&mut self, expr: &Expr<'_>, context: &str) {
        match &expr.kind {
            ExprKind::StructLiteral { name, .. } if name.is_empty() => {
                self.reject(expr.span, format!("{context} requires an explicitly named struct literal (`Type {{ ... }}`)"));
            }
            ExprKind::StructLiteral { fields, .. } => {
                for field in fields {
                    self.require_named_literals(&field.expr, context);
                }
            }
            _ => {}
        }
    }

    fn check_result_binding(&mut self, expr: &Expr<'_>, expected: Option<SourceValueType>) {
        if let Some(expected) = expected
            && let ExprKind::Call { name_span, .. } = &expr.kind
            && self.method_key(*name_span).is_some()
        {
            self.check_value(expr, &expected, "dispatch result binding");
        }
    }

    fn finish(self) -> Result<CallSites> {
        self.error.map_or(Ok(self.calls), Err)
    }
}

impl CallPlanner<'_, '_> {
    fn method_key(&self, span: Span<'_>) -> Option<MethodKey> {
        match self.source.binding(span)? {
            Binding::InterfaceMethod { interface, index } => Some((*interface, *index)),
            _ => None,
        }
    }

    fn call(&mut self, name: &str, args: &[Expr<'_>], name_span: Span<'_>) {
        let Some(key) = self.method_key(name_span) else { return };
        let method = &self.model.types.dispatch_methods[&key];
        let expected = method.params.len() + 1;
        if args.len() != expected {
            self.reject(
                name_span,
                format!("method `{name}` expects {expected} arguments including the covenant ID, got {}", args.len()),
            );
            return;
        }
        let (id, arguments) = args.split_first().expect("dispatch call has a covenant ID argument");
        let covenant_id = ResolvedType { base: ResolvedTypeBase::Builtin(word::COVENANT_ID.to_string()), array: None };
        self.check_dispatch_value(id, &SourceValueType::declared(&covenant_id), "dispatch covenant ID argument");
        for (index, (argument, param)) in arguments.iter().zip(&method.params).enumerate() {
            self.check_dispatch_value(argument, &SourceValueType::declared(param), &format!("dispatch argument {}", index + 2));
        }
        self.calls.insert((self.owner, name_span.start(), name_span.end()), key);
    }
}

impl<'ast> AstVisitorMut<'ast> for CallPlanner<'_, '_> {
    fn visit_expr(&mut self, expr: &mut Expr<'ast>) {
        walk_expr_mut(self, expr);
        if let ExprKind::Call { name, args, name_span } = &expr.kind {
            self.call(name, args, *name_span);
        }
    }

    fn visit_statement(&mut self, statement: &mut Statement<'ast>) {
        walk_statement_mut(self, statement);
        match statement {
            Statement::Return { span, .. } if self.serving_entry => {
                self.reject(*span, "return is forbidden in an entry that must serve unconditionally".into());
            }
            Statement::FunctionCall { name_span, .. } if self.method_key(*name_span).is_some() => {
                self.reject(*name_span, "dispatch result cannot be discarded; use the result or bind it to a local".into());
            }
            Statement::FunctionCallAssign { name_span, .. } | Statement::StateFunctionCallAssign { name_span, .. }
                if self.method_key(*name_span).is_some() =>
            {
                self.reject(*name_span, "bind the dispatch result to a local before destructuring".into());
            }
            Statement::VariableDefinition { type_span, expr: Some(expr), .. } => {
                self.check_result_binding(expr, self.source.type_at(*type_span));
            }
            Statement::Assign { name, name_span, expr, .. } => {
                self.check_result_binding(expr, self.source.named_value(*name_span, name));
            }
            _ => {}
        }
    }
}

fn source_error(program: &ResolvedModules<'_>, owner: DeclId, span: Span<'_>, message: String) -> ArgentError {
    program.error_at_origin(Origin::Authored { source: program.nodes().source(owner), start: span.start(), end: span.end() }, message)
}
