import Validator

open Aeneas Aeneas.Std Aeneas.Std.WP Validator.expression

namespace Expressions

-- IDs and input positions are opaque labels. Ordinary operators have the same
-- interpretation on both sides, including their behavior on failed operands.
inductive Value where
  | num (i : Int)
  | flag (b : Bool)
  | id (c : Nat)
  | fail

structure Env where
  param : U32 → Value
  inputs : Nat → List Nat
  negate : Value → Value
  binary : Op → Value → Value → Value

def gt : Value → Value → Value
  | .num i, .num j => .flag (decide (i > j))
  | _, _ => .fail

def applyOp (e : Env) : Op → Value → Value → Value
  | .Gt => gt
  | op => e.binary op

def present (e : Env) : Value → Value
  | .id c => .flag (!(e.inputs c).isEmpty)
  | _ => .fail

def inputCount (e : Env) : Value → Value
  | .id c => .num (e.inputs c).length
  | _ => .fail

def eval (e : Env) : Expr → Value
  | .Param p => e.param p
  | .Int i => .num i.val
  | .Bool b => .flag b
  | .Not a => e.negate (eval e a)
  | .Binary op a b => applyOp e op (eval e a) (eval e b)
  | .CoSpent id => present e (eval e id)
  | .CovInputCount id => inputCount e (eval e id)

private theorem coSpent (e : Env) (v : Value) :
    present e v = gt (inputCount e v) (.num 0) := by
  cases v with
  | id c => simp [present, inputCount, gt]; cases e.inputs c <;> simp
  | _ => rfl

private theorem sameOp (a b : Op) :
    Op.Insts.CoreCmpPartialEqOp.eq a b ⦃ yes => yes = true → a = b ⦄ := by
  cases a <;> cases b <;> simp [Op.Insts.CoreCmpPartialEqOp.eq, Op.read_discriminant, spec_ok]

theorem sound (e : Env) (source target : Expr) :
    equivalent source target ⦃ yes => yes = true → eval e source = eval e target ⦄ := by
  induction source generalizing target <;> cases target <;>
    try simp only [equivalent, spec_ok, Bool.false_eq_true, false_implies]
  case Param.Param =>
    simp only [lift, core.cmp.impls.PartialEqU32.eq, spec_ok, decide_eq_true_eq]
    rintro rfl; rfl
  case Int.Int =>
    simp only [lift, core.cmp.impls.PartialEqI64.eq, spec_ok, decide_eq_true_eq]
    rintro rfl; rfl
  case Bool.Bool =>
    simp only [core.cmp.impls.PartialEqBool.eq, spec_ok, decide_eq_true_eq]
    rintro rfl; rfl
  case Not.Not a ih x =>
    apply spec_mono (ih x)
    intro _ h yes
    exact congrArg e.negate (h yes)
  case Binary.Binary op a b left right other x y =>
    apply spec_bind (sameOp op other)
    intro okOp hop
    cases okOp
    · simp [spec_ok]
    apply spec_bind (left x)
    intro okLeft hl
    cases okLeft
    · simp [spec_ok]
    apply spec_mono (right y)
    intro _ hr yes
    simp only [eval, hop rfl, hl rfl, hr yes]
  case CoSpent.Binary id ih op count zero =>
    cases op <;> try simp [equivalent, spec_ok]
    cases count <;> try simp [equivalent, spec_ok]
    rename_i receiver
    cases zero <;> try simp [equivalent, spec_ok]
    rw [equivalent.eq_def]
    dsimp only
    split
    · apply spec_mono (ih receiver)
      intro _ heq yes
      simp only [eval, heq yes, coSpent, applyOp]
      rfl
    · simp [spec_ok]

end Expressions
