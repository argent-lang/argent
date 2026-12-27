//! Preserve an authored expression, allowing only the co_spent rewrite.

use alloc::boxed::Box;

#[derive(PartialEq, Eq)]
pub enum Op {
    Or,
    And,
    BitOr,
    BitXor,
    BitAnd,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Add,
    Sub,
    Mul,
    Div,
    Mod,
}

pub enum Expr {
    Param(u32),
    /// Slot zero means self. A consumed handle at declaration index i uses i+1.
    InputValue(u32),
    /// A singleton output identified by its declaration index.
    OutputValue(u32),
    Int(i64),
    Bool(bool),
    Not(Box<Expr>),
    Binary(Op, Box<Expr>, Box<Expr>),
    CoSpent(Box<Expr>),
    CovInputCount(Box<Expr>),
}

/// Compare the *whole* expression, including parameter slots and operand order.
pub fn equivalent(source: &Expr, target: &Expr) -> bool {
    use Expr::*;
    match (source, target) {
        (Param(a), Param(b)) => a == b,
        (InputValue(a), InputValue(b)) => a == b,
        (OutputValue(a), OutputValue(b)) => a == b,
        (Int(a), Int(b)) => a == b,
        (Bool(a), Bool(b)) => a == b,
        (Not(a), Not(b)) => equivalent(a, b),
        (Binary(op, a, b), Binary(other, x, y)) => op == other && equivalent(a, x) && equivalent(b, y),
        (CoSpent(id), Binary(Op::Gt, count, zero)) => match (&**count, &**zero) {
            (CovInputCount(receiver), Int(0)) => equivalent(id, receiver),
            _ => false,
        },
        _ => false,
    }
}
