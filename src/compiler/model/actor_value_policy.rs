//! Checks source-level value transfers before Sil erases nominal types.

use std::collections::BTreeSet;

use silverscript_lang::ast::visit::{AstVisitorMut, walk_expr_mut, walk_statement_mut};
use silverscript_lang::ast::{ArrayDim, BinaryOp, Expr, ExprKind, Span, Statement, TypeBase, UnarySuffixKind};

use crate::compiler::resolve::{Binding, ResolvedDeclaration, ResolvedModules, ResolvedName};
use crate::compiler::syntax::node::{DeclId, EntryId, ReferenceRole, SymbolKind};
use crate::compiler::syntax::source::Origin;
use crate::compiler::syntax::word;
use crate::error::{ArgentError, Result};

use super::ConstResolver;
use super::source_values::{SourceValueResolver, SourceValueType};
use super::types::{CallableId, ResolvedTypeBase, TypeTable};

#[cfg(test)]
mod tests;

struct ActorValuePolicy<'a, 'src> {
    values: SourceValueResolver<'a, 'src>,
    result: Option<SourceValueType>,
    p2sh_casts: BTreeSet<usize>,
    error: Option<ArgentError>,
}

impl<'a, 'src> ActorValuePolicy<'a, 'src> {
    fn new(program: &'a ResolvedModules<'src>, types: &'a TypeTable, owner: DeclId, constants: &ConstResolver) -> Result<Self> {
        for (site, binding) in &program.bindings(owner).sites {
            let node = program.nodes().node(*site);
            if node.reference_role == Some(ReferenceRole::Value)
                && let Binding::Source(ResolvedName::Declaration(actor)) = binding
                && actor.kind() == SymbolKind::Actor
                && let Origin::Authored { start, .. } = node.origin
            {
                return Err(ArgentError::at_source(
                    program.declaration_path(owner),
                    program.source_text(owner.module),
                    start,
                    format!(
                        "in-app actor `{}` can only be referenced as a value through an actor enum group",
                        program.declaration(*actor).name()
                    ),
                ));
            }
        }
        Ok(Self {
            values: SourceValueResolver::new(program, types, owner, constants),
            result: None,
            p2sh_casts: BTreeSet::new(),
            error: None,
        })
    }

    fn reject(&mut self, span: Span<'_>, message: String) {
        let program = self.values.program;
        let owner = self.values.owner;
        self.error.get_or_insert_with(|| {
            ArgentError::at_source(program.declaration_path(owner), program.source_text(owner.module), span.start(), message)
        });
    }

    fn check_known(&mut self, expected: &SourceValueType, actual: &SourceValueType, span: Span<'_>, declaration: Option<&str>) {
        if matches!(expected.base, ResolvedTypeBase::ActorHandle(_)) && matches!(actual.base, ResolvedTypeBase::ActorEnum(_)) {
            let enumeration = self.values.display(actual);
            let suggestion = declaration.map_or_else(
                || format!("use the explicit actor-enum type `{enumeration}` for in-app selection"),
                |name| format!("declare `{enumeration} {name} = {};` instead", span.as_str()),
            );
            self.reject(span, format!("actor_type<State> is an external actor handle, not an actor-enum selector; {suggestion}"));
            return;
        }
        let incompatible = match (&expected.base, &actual.base) {
            (ResolvedTypeBase::ActorHandle(expected_state), ResolvedTypeBase::ActorHandle(actual_state)) => {
                (*expected_state != *actual_state && actual.literal_base != Some(*expected_state))
                    || expected.has_proven_shape_mismatch(actual)
            }
            (ResolvedTypeBase::ActorEnum(expected_enum), ResolvedTypeBase::ActorEnum(actual_enum)) => {
                *expected_enum != *actual_enum || expected.has_proven_shape_mismatch(actual)
            }
            (ResolvedTypeBase::ActorHandle(_), _)
            | (_, ResolvedTypeBase::ActorHandle(_))
            | (ResolvedTypeBase::ActorEnum(_), _)
            | (_, ResolvedTypeBase::ActorEnum(_)) => true,
            (left, right) if left.is_p2sh() || right.is_p2sh() => left != right || expected.has_proven_shape_mismatch(actual),
            _ => false,
        };
        if incompatible {
            let expected_display = self.values.display(expected);
            let actual_display = self.values.display(actual);
            let message = declaration.map_or_else(
                || format!("cannot use `{actual_display}` as `{expected_display}`"),
                |name| match expected.base {
                    ResolvedTypeBase::ActorHandle(_) => {
                        format!("declares actor handle `{name}` as {expected_display}, but its initializer has {actual_display}")
                    }
                    ResolvedTypeBase::ActorEnum(_) => {
                        format!("declares actor enum value `{name}` as {expected_display}, but its initializer has {actual_display}")
                    }
                    _ => format!("cannot initialize `{name}` of type `{expected_display}` with `{actual_display}`"),
                },
            );
            self.reject(span, message);
        }
    }

    fn is_byte_literal_value(expr: &Expr<'_>) -> bool {
        match &expr.kind {
            ExprKind::Byte(_) => true,
            ExprKind::Int(value) => u8::try_from(*value).is_ok(),
            _ => false,
        }
    }

    fn is_handle_byte_literal(expected: &SourceValueType, expression: &Expr<'_>) -> bool {
        matches!(expected.base, ResolvedTypeBase::ActorHandle(_))
            && expected.dimensions.is_empty()
            && matches!(
                &expression.kind,
                ExprKind::Array { type_ref, values, .. }
                    if matches!(type_ref.base, TypeBase::Byte)
                        && matches!(type_ref.array_dims.as_slice(), [ArrayDim::Fixed(32)])
                        && values.len() == 32
                        && values.iter().all(Self::is_byte_literal_value)
            )
    }

    fn is_handle_array_literal_carrier(expected: &SourceValueType, actual: &SourceValueType, expression: &Expr<'_>) -> bool {
        if !matches!(expected.base, ResolvedTypeBase::ActorHandle(_)) || expected.dimensions.is_empty() {
            return false;
        }
        if !matches!(expression.kind, ExprKind::Array { .. }) {
            return false;
        }
        let ResolvedTypeBase::Builtin(name) = &actual.base else { return false };
        if name != "byte" || actual.dimensions.first() != Some(&ArrayDim::Fixed(32)) {
            return false;
        }
        let carrier = SourceValueType { base: expected.base.clone(), dimensions: actual.dimensions[1..].to_vec(), literal_base: None };
        !expected.has_proven_shape_mismatch(&carrier)
    }

    /// Allows explicit one-way erasure of a scalar nominal actor value into its
    /// underlying SilverScript carrier (`byte[32](h)`, `byte[](h)`, `int(e)`,
    /// `e as byte`, `e as byte[N]`). Reverse wrapping into a nominal actor type
    /// remains rejected, so handles and enums cannot be laundered through raw types.
    fn is_explicit_nominal_unwrap(name: &str, target: &SourceValueType, actual: &SourceValueType) -> bool {
        if !actual.dimensions.is_empty() {
            return false;
        }
        let is_as_cast = name.starts_with("__as_cast_");
        match (&actual.base, &target.base) {
            (ResolvedTypeBase::ActorHandle(_), ResolvedTypeBase::Builtin(base)) if !is_as_cast && base == "byte" => {
                matches!(target.dimensions.as_slice(), [ArrayDim::Fixed(32) | ArrayDim::Dynamic])
            }
            (ResolvedTypeBase::ActorEnum(_), ResolvedTypeBase::Builtin(base)) if !is_as_cast && base == "int" => {
                target.dimensions.is_empty()
            }
            (ResolvedTypeBase::ActorEnum(_), ResolvedTypeBase::Builtin(base)) if is_as_cast && base == "byte" => {
                target.dimensions.is_empty() || matches!(target.dimensions.as_slice(), [ArrayDim::Fixed(_) | ArrayDim::Constant(_)])
            }
            _ => false,
        }
    }

    fn check_p2sh_cast(&mut self, target: &SourceValueType, argument: &Expr<'_>, as_cast: Option<Span<'_>>) -> bool {
        let actual = self.values.expression(argument);
        if !target.base.is_p2sh() && !actual.as_ref().is_some_and(|ty| ty.base.is_p2sh()) {
            return false;
        }
        if actual.as_ref().is_some_and(|ty| {
            (target.base.is_p2sh() && target.dimensions.is_empty() && ty.is_bytes32())
                || (target.is_bytes32() && ty.base.is_p2sh() && ty.dimensions.is_empty())
        }) {
            if let Some(span) = as_cast {
                self.p2sh_casts.insert(span.start());
            }
        } else {
            self.reject(argument.span, "`p2sh` conversions require a scalar `p2sh` and `byte[32]`".to_string());
        }
        true
    }

    fn reject_scalar_nominal_sequence_op(&mut self, source: &Expr<'_>, op: &str, span: Span<'_>) {
        if let Some(actual) = self.values.expression(source)
            && (actual.base.is_p2sh() || matches!(actual.base, ResolvedTypeBase::ActorHandle(_)))
            && actual.dimensions.is_empty()
        {
            let display = self.values.display(&actual);
            self.reject(
                span,
                format!("cannot use `{op}` on scalar `{display}`; unwrap to bytes explicitly with `byte[32](...)` first"),
            );
        }
    }

    fn reject_unproven_nominal(&mut self, expected: &SourceValueType, span: Span<'_>, declaration: Option<&str>) {
        let expected_display = self.values.display(expected);
        let message = declaration.map_or_else(
            || {
                let category = if expected.base.is_p2sh() { "type" } else { "actor type" };
                format!("cannot prove nominal {category} `{expected_display}` from expression")
            },
            |name| format!("declares `{name}` as `{expected_display}`, but its initializer does not prove `{expected_display}`"),
        );
        self.reject(span, message);
    }

    fn check_value(&mut self, expected: &SourceValueType, expression: &Expr<'_>, declaration: Option<&str>) {
        if Self::is_handle_byte_literal(expected, expression) {
            return;
        }
        if let ExprKind::Ternary { then_expr, else_expr, .. } = &expression.kind {
            self.check_value(expected, then_expr, declaration);
            self.check_value(expected, else_expr, declaration);
            return;
        }
        match self.values.expression(expression) {
            Some(actual) if !Self::is_handle_array_literal_carrier(expected, &actual, expression) => {
                self.check_known(expected, &actual, expression.span, declaration);
            }
            None if expected.is_nominal() => {
                self.reject_unproven_nominal(expected, expression.span, declaration);
                return;
            }
            None | Some(_) => {}
        }
        match &expression.kind {
            ExprKind::Array { values, .. } => {
                if let Some(element) = expected.element() {
                    for value in values {
                        self.check_value(&element, value, None);
                    }
                }
            }
            ExprKind::StructLiteral { fields, .. } if expected.dimensions.is_empty() => {
                for field in fields {
                    if let Some(ty) = self.values.field(expected, &field.name) {
                        self.check_value(&ty, &field.expr, None);
                    }
                }
            }
            _ => {}
        }
    }

    fn check_call(&mut self, name: &str, name_span: Span<'_>, span: Span<'_>, args: &[Expr<'_>]) {
        if let Some(target) = self.values.cast_target(name, name_span) {
            if let [argument] = args {
                let as_cast = name.starts_with("__as_cast_").then_some(name_span);
                if !self.check_p2sh_cast(&target, argument, as_cast)
                    && !self.values.expression(argument).is_some_and(|actual| Self::is_explicit_nominal_unwrap(name, &target, &actual))
                {
                    self.check_value(&target, argument, None);
                }
            } else if target.base.is_p2sh() {
                self.reject(span, "`p2sh` conversion expects one `byte[32]` argument".to_string());
            }
            return;
        }
        let expected = self
            .values
            .callable(name_span)
            .map(|signature| signature.params.iter().map(SourceValueType::declared).collect::<Vec<_>>());
        if let Some(expected) = expected {
            for (expected, actual) in expected.iter().zip(args) {
                self.check_value(expected, actual, None);
            }
        } else if matches!(self.values.binding(name_span), Some(Binding::Builtin))
            && !matches!(name, word::BIND_INPUT | word::CO_SPENT)
        {
            for argument in args {
                if self.values.expression(argument).is_some_and(|ty| ty.base.is_p2sh()) {
                    self.reject(argument.span, format!("`{name}` requires an explicit conversion from `p2sh`"));
                }
            }
        }
    }

    fn check_p2sh_operands(&mut self, left: &Expr<'_>, right: &Expr<'_>) {
        let left_type = self.values.expression(left);
        let right_type = self.values.expression(right);
        if let Some(expected) = left_type.filter(|ty| ty.base.is_p2sh()) {
            self.check_value(&expected, right, None);
        } else if let Some(expected) = right_type.filter(|ty| ty.base.is_p2sh()) {
            self.check_value(&expected, left, None);
        }
    }

    fn check_destructure(
        &mut self,
        source: Option<SourceValueType>,
        require_resolved: bool,
        bindings: &[silverscript_lang::ast::StructBindingAst<'_>],
    ) {
        match source {
            Some(source) => {
                for binding in bindings {
                    if let Some(expected) = self.values.type_at(binding.type_span) {
                        match self.values.field(&source, &binding.field_name) {
                            Some(actual) => self.check_known(&expected, &actual, binding.span, Some(&binding.name)),
                            None if require_resolved && expected.is_nominal() => {
                                self.reject_unproven_nominal(&expected, binding.span, Some(&binding.name));
                            }
                            None => {}
                        }
                    }
                }
            }
            None if require_resolved => {
                for binding in bindings {
                    if let Some(expected) = self.values.type_at(binding.type_span)
                        && expected.is_nominal()
                    {
                        self.reject_unproven_nominal(&expected, binding.span, Some(&binding.name));
                    }
                }
            }
            None => {}
        }
    }
}

impl<'src> AstVisitorMut<'src> for ActorValuePolicy<'_, '_> {
    fn visit_statement(&mut self, statement: &mut Statement<'src>) {
        match statement {
            Statement::VariableDefinition { name, type_span, expr: Some(expression), .. } => {
                if let Some(expected) = self.values.type_at(*type_span) {
                    self.check_value(&expected, expression, Some(name));
                }
            }
            Statement::Assign { name, name_span, expr, .. } => {
                if let Some(expected) = self.values.named_value(*name_span, name) {
                    self.check_value(&expected, expr, None);
                }
            }
            Statement::Return { exprs, .. } => {
                if let Some(expected) = self.result.clone() {
                    for expr in exprs {
                        self.check_value(&expected, expr, None);
                    }
                }
            }
            Statement::FunctionCall { name, name_span, span, args } => self.check_call(name, *name_span, *span, args),
            Statement::FunctionCallAssign { bindings, name, name_span, args, span, .. } => {
                self.check_call(name, *name_span, *span, args);
                let result = (bindings.len() == 1).then(|| self.values.call_result(name, *name_span, args)).flatten();
                for binding in bindings {
                    if let Some(expected) = self.values.type_at(binding.type_span) {
                        match &result {
                            Some(actual) => self.check_known(&expected, actual, *span, Some(&binding.name)),
                            None if expected.is_nominal() => self.reject_unproven_nominal(&expected, *span, Some(&binding.name)),
                            None => {}
                        }
                    }
                }
            }
            Statement::StructDestructure { struct_name, bindings, expr, struct_name_span, .. } => {
                if !struct_name.is_empty() {
                    self.check_destructure(self.values.type_at(*struct_name_span), true, bindings);
                }
                self.check_destructure(self.values.expression(expr), true, bindings);
            }
            Statement::StateFunctionCallAssign { target_struct, bindings, name, name_span, args, target_struct_span, span } => {
                self.check_call(name, *name_span, *span, args);
                if !target_struct.is_empty() {
                    self.check_destructure(self.values.type_at(*target_struct_span), true, bindings);
                }
                let template_annotated = !target_struct.is_empty()
                    && name == "readInputStateWithTemplate"
                    && matches!(self.values.binding(*name_span), Some(Binding::Builtin));
                if !template_annotated {
                    let source = self.values.call_result(name, *name_span, args);
                    self.check_destructure(source, true, bindings);
                }
            }
            Statement::TupleAssignment { left_type_span, left_name, right_type_span, right_name, expr, .. } => {
                let part = matches!(expr.kind, ExprKind::Split { .. }).then(|| self.values.expression(expr)).flatten();
                for (span, name) in [(*left_type_span, left_name), (*right_type_span, right_name)] {
                    if let Some(expected) = self.values.type_at(span) {
                        match &part {
                            Some(actual) => self.check_known(&expected, actual, expr.span, Some(name)),
                            None if expected.is_nominal() => self.reject_unproven_nominal(&expected, expr.span, Some(name)),
                            None => {}
                        }
                    }
                }
            }
            _ => {}
        }
        walk_statement_mut(self, statement);
    }

    fn visit_expr(&mut self, expression: &mut Expr<'src>) {
        match &expression.kind {
            ExprKind::Call { name, name_span, args } | ExprKind::New { name, name_span, args } => {
                self.check_call(name, *name_span, expression.span, args);
            }
            ExprKind::Binary { op: BinaryOp::Add, left, right } => {
                let left_ty = self.values.concat_operand(left);
                let right_ty = self.values.concat_operand(right);
                if left_ty.as_ref().is_some_and(SourceValueType::is_nominal_concat_operand)
                    || right_ty.as_ref().is_some_and(SourceValueType::is_nominal_concat_operand)
                {
                    let valid =
                        matches!((&left_ty, &right_ty), (Some(l), Some(r)) if SourceValueType::concat_nominal_arrays(l, r).is_some());
                    if !valid {
                        let left_display = left_ty.as_ref().map(|ty| self.values.display(ty)).unwrap_or_else(|| "unknown".to_string());
                        let right_display =
                            right_ty.as_ref().map(|ty| self.values.display(ty)).unwrap_or_else(|| "unknown".to_string());
                        self.reject(expression.span, format!("cannot concatenate `{left_display}` and `{right_display}`"));
                    }
                }
            }
            ExprKind::Binary { op: BinaryOp::BitAnd | BinaryOp::BitOr | BinaryOp::BitXor, left, right } => {
                for operand in [left, right] {
                    if self.values.expression(operand).is_some_and(|ty| ty.base.is_p2sh()) {
                        self.reject(
                            operand.span,
                            "bitwise operations require an explicit conversion from `p2sh` to `byte[32]`".into(),
                        );
                    }
                }
            }
            ExprKind::Binary {
                op: BinaryOp::Eq | BinaryOp::Ne | BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge,
                left,
                right,
            } => {
                self.check_p2sh_operands(left, right);
            }
            ExprKind::Ternary { then_expr, else_expr, .. } => self.check_p2sh_operands(then_expr, else_expr),
            ExprKind::Append { source, args, .. } => {
                self.reject_scalar_nominal_sequence_op(source, "append", expression.span);
                if let Some(expected) = self.values.expression(source).and_then(|ty| ty.element()) {
                    for argument in args {
                        self.check_value(&expected, argument, None);
                    }
                }
            }
            ExprKind::Split { source, .. } => self.reject_scalar_nominal_sequence_op(source, "split", expression.span),
            ExprKind::Slice { source, .. } => self.reject_scalar_nominal_sequence_op(source, "slice", expression.span),
            ExprKind::ArrayIndex { source, .. } => self.reject_scalar_nominal_sequence_op(source, "index", expression.span),
            ExprKind::UnarySuffix { source, kind: UnarySuffixKind::Length, .. } => {
                self.reject_scalar_nominal_sequence_op(source, "length", expression.span);
            }
            ExprKind::Array { type_span, values, .. } => {
                if let Some(expected) = self.values.type_at(*type_span)
                    && let Some(element) = expected.element()
                {
                    for value in values {
                        if element.is_nominal()
                            || matches!(element.base, ResolvedTypeBase::State(_))
                            || self.values.expression(value).is_some_and(|ty| ty.base.is_p2sh())
                        {
                            self.check_value(&element, value, None);
                        }
                    }
                }
            }
            ExprKind::StructLiteral { name_span, .. } => {
                if let Some(expected) = self.values.type_at(*name_span) {
                    self.check_value(&expected, expression, None);
                }
            }
            _ => {}
        }
        walk_expr_mut(self, expression);
    }
}

pub(super) fn validate_actor_value_policy(
    program: &ResolvedModules<'_>,
    types: &TypeTable,
    actors: &[DeclId],
) -> Result<BTreeSet<(DeclId, usize)>> {
    let constants = ConstResolver::from_resolved(program, &types.display_names);
    let mut p2sh_casts = BTreeSet::new();
    for owner in types
        .display_names
        .keys()
        .copied()
        .filter(|owner| matches!(owner.kind(), SymbolKind::Const | SymbolKind::Function) || actors.contains(owner))
    {
        let mut policy = ActorValuePolicy::new(program, types, owner, &constants)?;
        match program.declaration(owner) {
            ResolvedDeclaration::Const(_) => {
                let mut expression = program.const_expression(owner)?;
                policy.check_value(
                    &SourceValueType::declared(&types.constants[&owner]),
                    &expression,
                    Some(program.declaration(owner).name()),
                );
                policy.visit_expr(&mut expression);
            }
            ResolvedDeclaration::Function(_) => {
                policy.result = types.callables[&CallableId { owner, member: None }].result.as_ref().map(SourceValueType::declared);
                for statement in program.function_body(owner, None)? {
                    policy.visit_statement(&mut statement.clone());
                }
            }
            ResolvedDeclaration::Actor(actor) => {
                for (index, _) in actor.functions.iter().enumerate() {
                    policy.result =
                        types.callables[&CallableId { owner, member: Some(index) }].result.as_ref().map(SourceValueType::declared);
                    for statement in program.function_body(owner, Some(index))? {
                        policy.visit_statement(&mut statement.clone());
                    }
                }
                policy.result = None;
                for (index, _) in actor.entries.iter().enumerate() {
                    for statement in program.entry_body(EntryId { actor: owner, index })? {
                        statement.visit_with(&mut policy);
                    }
                }
            }
            _ => {}
        }
        if let Some(error) = policy.error {
            return Err(error);
        }
        p2sh_casts.extend(policy.p2sh_casts.into_iter().map(|start| (owner, start)));
    }
    Ok(p2sh_casts)
}
