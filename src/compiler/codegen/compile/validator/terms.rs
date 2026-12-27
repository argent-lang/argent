//! Every expression constructor in Sil. Only source locations are omitted.
use super::Reader;
use argent_validator::check::terms::{Head, Kind::*, Tree};
use silverscript_lang::ast::{
    BinaryOp, Expr, ExprKind as E, IndexedIntrospectionKind as Tx, IntrospectionKind as I, SplitPart, Statement as S, TypeRef,
    UnaryOp, UnarySuffixKind,
};

impl<'i> Tree for Reader<'i> {
    type Type = TypeRef;

    fn head<'a>(&self, e: &'a Expr<'i>) -> Head<'a> {
        let mut name: &[u8] = &[];
        let mut number = 0;
        let (kind, arity) = match &e.kind {
            E::Int(n) => {
                number = *n;
                (Int, 0)
            }
            E::Temporal(n) => {
                number = *n;
                (Temporal, 0)
            }
            E::Bool(v) => {
                number = i64::from(*v);
                (Bool, 0)
            }
            E::Byte(n) => {
                number = i64::from(*n);
                (Byte, 0)
            }
            E::String(s) => {
                name = s.as_bytes();
                (String, 0)
            }
            E::DateLiteral(n) => {
                number = *n;
                (Date, 0)
            }
            E::NumberWithUnit { value, unit, .. } => {
                number = *value;
                name = unit.as_bytes();
                (NumberWithUnit, 0)
            }
            E::Identifier(s) => {
                name = s.as_bytes();
                (Ident, 0)
            }
            E::Array { values, .. } => (Array, values.len()),
            E::Call { name: s, args, .. } => {
                name = s.as_bytes();
                (Call, args.len())
            }
            E::New { name: s, args, .. } => {
                name = s.as_bytes();
                (New, args.len())
            }
            E::Split { part, .. } => (
                match part {
                    SplitPart::Left => SplitLeft,
                    SplitPart::Right => SplitRight,
                },
                2,
            ),
            E::Slice { .. } => (Slice, 3),
            E::Append { args, .. } => (Append, args.len() + 1),
            E::ArrayIndex { .. } => (Index, 2),
            E::Unary { op, .. } => (
                match op {
                    UnaryOp::Not => Not,
                    UnaryOp::Neg => Neg,
                },
                1,
            ),
            E::Binary { op, .. } => (
                match op {
                    BinaryOp::Or => Or,
                    BinaryOp::And => And,
                    BinaryOp::BitOr => BitOr,
                    BinaryOp::BitXor => BitXor,
                    BinaryOp::BitAnd => BitAnd,
                    BinaryOp::Eq => Eq,
                    BinaryOp::Ne => Ne,
                    BinaryOp::Lt => Lt,
                    BinaryOp::Le => Le,
                    BinaryOp::Gt => Gt,
                    BinaryOp::Ge => Ge,
                    BinaryOp::Add => Add,
                    BinaryOp::Sub => Sub,
                    BinaryOp::Mul => Mul,
                    BinaryOp::Div => Div,
                    BinaryOp::Mod => Mod,
                },
                2,
            ),
            E::Ternary { .. } => (Ternary, 3),
            E::Introspection(op) => (
                match op {
                    I::ActiveInputIndex => ActiveInputIndex,
                    I::ActiveScriptPubKey => ActiveScriptPubKey,
                    I::ThisBytecodeSize => ThisBytecodeSize,
                    I::ThisBytecodeSizeDataPrefix => ThisBytecodeSizeDataPrefix,
                    I::TxInputsLength => TxInputsLength,
                    I::TxOutputsLength => TxOutputsLength,
                    I::TxVersion => TxVersion,
                },
                0,
            ),
            E::IndexedIntrospection { kind, .. } => (
                match kind {
                    Tx::InputValue => InputValue,
                    Tx::InputScriptPubKey => InputScriptPubKey,
                    Tx::InputSigScript => InputSigScript,
                    Tx::InputOutpointTxId => InputOutpointTxId,
                    Tx::InputOutpointIndex => InputOutpointIndex,
                    Tx::OutputValue => OutputValue,
                    Tx::OutputScriptPubKey => OutputScriptPubKey,
                },
                1,
            ),
            E::StructLiteral { name: s, fields, .. } => {
                name = s.as_bytes();
                (Struct, fields.len())
            }
            E::FieldAccess { field, .. } => {
                name = field.as_bytes();
                (Field, 1)
            }
            E::UnarySuffix { kind: UnarySuffixKind::Length, .. } => (Length, 1),
        };
        Head { kind, number, name, arity }
    }

    fn child<'a>(&self, e: &'a Expr<'i>, i: usize) -> Option<(&'a [u8], &'a Expr<'i>)> {
        let child: &Expr<'i> = match &e.kind {
            E::Int(_)
            | E::Bool(_)
            | E::Byte(_)
            | E::String(_)
            | E::Temporal(_)
            | E::DateLiteral(_)
            | E::NumberWithUnit { .. }
            | E::Identifier(_)
            | E::Introspection(_) => return None,
            E::Array { values, .. } => values.get(i)?,
            E::Call { args, .. } | E::New { args, .. } => args.get(i)?,
            E::Append { source, args, .. } => {
                if i == 0 {
                    source
                } else {
                    args.get(i - 1)?
                }
            }
            E::StructLiteral { fields, .. } => {
                let field = fields.get(i)?;
                return Some((field.name.as_bytes(), &field.expr));
            }
            E::Unary { expr, .. }
            | E::FieldAccess { source: expr, .. }
            | E::UnarySuffix { source: expr, .. }
            | E::IndexedIntrospection { index: expr, .. } => (i == 0).then_some(expr.as_ref())?,
            E::Split { source, index, .. } | E::ArrayIndex { source, index } | E::Binary { left: source, right: index, .. } => {
                [source.as_ref(), index.as_ref()].get(i).copied()?
            }
            E::Slice { source, start, end, .. } | E::Ternary { condition: source, then_expr: start, else_expr: end, .. } => {
                [source.as_ref(), start.as_ref(), end.as_ref()].get(i).copied()?
            }
        };
        Some((&[], child))
    }

    fn array_type<'a>(&self, e: &'a Expr<'i>) -> Option<&'a TypeRef> {
        if let E::Array { type_ref, .. } = &e.kind { Some(type_ref) } else { None }
    }

    fn operand<'a>(&self, s: &'a S<'i>, i: usize) -> Option<&'a Expr<'i>> {
        match s {
            S::FunctionCall { args, .. }
            | S::FunctionCallAssign { args, .. }
            | S::StateFunctionCallAssign { args, .. }
            | S::Console { args, .. }
            | S::Return { exprs: args, .. } => args.get(i),
            S::VariableDefinition { expr, .. } => expr.as_slice().get(i),
            S::TupleAssignment { expr, .. }
            | S::Assign { expr, .. }
            | S::StructDestructure { expr, .. }
            | S::Require { expr, .. }
            | S::RequireAgeDaa { expr, .. }
            | S::RequireTxDaa { expr, .. }
            | S::RequireTxTime { expr, .. }
            | S::If { condition: expr, .. } => (i == 0).then_some(expr),
            S::For { start, end, max_iterations, .. } => [start, end, max_iterations].get(i).copied(),
            S::Block { .. } => None,
        }
    }
}
