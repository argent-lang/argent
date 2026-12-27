mod names;
pub(super) use names::BodyKey;

use argent_validator::check::values::types::{Dimension, TypeBase};
use argent_validator::check::values::{Binder, Site, Terms, Values};
use silverscript_lang::ast::{ArrayDim, Expr, ExprKind, FunctionAst, Span, Statement, TypeBase as SilBase, TypeRef};

use super::Reader;

fn site(span: Span<'_>) -> Site {
    Site { start: span.start(), end: span.end() }
}

impl<'i> Terms for Reader<'i> {
    fn term_site(&self, expr: &Expr<'i>) -> Site {
        site(match &expr.kind {
            ExprKind::Call { name_span, .. } | ExprKind::New { name_span, .. } | ExprKind::StructLiteral { name_span, .. } => {
                *name_span
            }
            ExprKind::Array { type_span, .. } => *type_span,
            _ => expr.span,
        })
    }

    fn type_base<'a>(&self, ty: &'a TypeRef) -> TypeBase<'a> {
        match &ty.base {
            SilBase::Int => TypeBase::Builtin(b"int"),
            SilBase::Temporal => TypeBase::Builtin(b"temporal"),
            SilBase::Bool => TypeBase::Builtin(b"bool"),
            SilBase::String => TypeBase::Builtin(b"string"),
            SilBase::Pubkey => TypeBase::Builtin(b"pubkey"),
            SilBase::Sig => TypeBase::Builtin(b"sig"),
            SilBase::Datasig => TypeBase::Builtin(b"datasig"),
            SilBase::Byte => TypeBase::Builtin(b"byte"),
            SilBase::Tuple(_) => TypeBase::Tuple,
            SilBase::Custom(name) => TypeBase::Custom(name.as_bytes()),
        }
    }

    fn type_dimension<'a>(&self, ty: &'a TypeRef, index: usize) -> Option<Dimension<'a>> {
        Some(match ty.array_dims.get(index)? {
            ArrayDim::Dynamic => Dimension::Dynamic,
            ArrayDim::Inferred => Dimension::Inferred,
            ArrayDim::Fixed(n) => Dimension::Fixed(*n),
            ArrayDim::Constant(name) => Dimension::Named(name.as_bytes()),
        })
    }

    fn tuple_member<'a>(&self, ty: &'a TypeRef, index: usize) -> Option<&'a TypeRef> {
        let SilBase::Tuple(members) = &ty.base else { return None };
        members.get(index)
    }
}

struct LocalSite<'a, 'i> {
    name: &'a str,
    name_span: Span<'i>,
    field: &'a str,
    ty: Option<(&'a TypeRef, Span<'i>)>,
}

fn local_site<'a, 'i>(statement: &'a Statement<'i>, index: usize) -> Option<LocalSite<'a, 'i>> {
    let (name, name_span, field, ty) = match statement {
        Statement::VariableDefinition { name, name_span, type_ref, type_span, .. } if index == 0 => {
            (name, *name_span, "", Some((type_ref, *type_span)))
        }
        Statement::TupleAssignment { left_name, left_name_span, left_type_ref, left_type_span, .. } if index == 0 => {
            (left_name, *left_name_span, "", Some((left_type_ref, *left_type_span)))
        }
        Statement::TupleAssignment { right_name, right_name_span, right_type_ref, right_type_span, .. } if index == 1 => {
            (right_name, *right_name_span, "", Some((right_type_ref, *right_type_span)))
        }
        Statement::FunctionCallAssign { bindings, .. } => {
            let binding = bindings.get(index)?;
            (&binding.name, binding.name_span, "", Some((&binding.type_ref, binding.type_span)))
        }
        Statement::StateFunctionCallAssign { bindings, .. } | Statement::StructDestructure { bindings, .. } => {
            let binding = bindings.get(index)?;
            (&binding.name, binding.name_span, binding.field_name.as_str(), Some((&binding.type_ref, binding.type_span)))
        }
        Statement::For { ident, ident_span, .. } if index == 0 => (ident, *ident_span, "", None),
        _ => return None,
    };
    Some(LocalSite { name, name_span, field, ty })
}

impl<'i> Values for Reader<'i> {
    type Func = FunctionAst<'i>;

    fn param_type<'a>(&self, function: &'a FunctionAst<'i>, index: usize) -> Option<&'a TypeRef> {
        Some(&function.params.get(index)?.type_ref)
    }

    fn return_type<'a>(&self, function: &'a FunctionAst<'i>, index: usize) -> Option<&'a TypeRef> {
        function.return_types.get(index)
    }

    fn binder<'a>(&self, statement: &'a Statement<'i>, index: usize) -> Option<Binder<'a>> {
        let local = local_site(statement, index)?;
        Some(Binder { name: local.name.as_bytes(), site: site(local.name_span), field: local.field.as_bytes() })
    }

    fn binder_type<'a>(&self, statement: &'a Statement<'i>, index: usize) -> Option<(&'a TypeRef, Site)> {
        let (ty, span) = local_site(statement, index)?.ty?;
        Some((ty, site(span)))
    }

    fn call<'a>(&self, statement: &'a Statement<'i>) -> Option<(&'a [u8], Site)> {
        match statement {
            Statement::FunctionCall { name, name_span, .. }
            | Statement::FunctionCallAssign { name, name_span, .. }
            | Statement::StateFunctionCallAssign { name, name_span, .. } => Some((name.as_bytes(), site(*name_span))),
            _ => None,
        }
    }

    fn structure<'a>(&self, statement: &'a Statement<'i>) -> Option<(&'a [u8], Site)> {
        match statement {
            Statement::StateFunctionCallAssign { target_struct, target_struct_span, .. } => {
                Some((target_struct.as_bytes(), site(*target_struct_span)))
            }
            Statement::StructDestructure { struct_name, struct_name_span, .. } => {
                Some((struct_name.as_bytes(), site(*struct_name_span)))
            }
            _ => None,
        }
    }

    fn assignment<'a>(&self, statement: &'a Statement<'i>) -> Option<(&'a [u8], Site)> {
        let Statement::Assign { name, name_span, .. } = statement else { return None };
        Some((name.as_bytes(), site(*name_span)))
    }

    fn modifier<'a>(&self, statement: &'a Statement<'i>, index: usize) -> Option<&'a [u8]> {
        let Statement::VariableDefinition { modifiers, .. } = statement else { return None };
        Some(modifiers.get(index)?.as_bytes())
    }
}
