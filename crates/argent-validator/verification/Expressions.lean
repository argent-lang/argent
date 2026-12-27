import Semantics

open Aeneas Aeneas.Std Aeneas.Std.WP Validator.expression

namespace Expressions

private theorem coSpent (e : Env) (v : Value) :
    present e v = gt (inputCount e v) (.num 0) := by
  cases v with
  | id c => simp [present, inputCount, gt]; cases e.inputs c <;> simp
  | _ => rfl

set_option maxHeartbeats 1200000 in
private theorem sameOp (a b : Op) :
    Op.Insts.CoreCmpPartialEqOp.eq a b ⦃ yes => yes = true → a = b ⦄ := by
  cases a <;> cases b <;> simp [Op.Insts.CoreCmpPartialEqOp.eq, Op.read_discriminant, spec_ok]

theorem sound (e : Env) (source target : Expr) :
    equivalent source target ⦃ yes => yes = true → eval e source = eval e target ⦄ := by
  induction source generalizing target <;> cases target <;>
    try simp only [equivalent, spec_ok, Bool.false_eq_true, false_implies]
  case Param.Param | InputValue.InputValue | OutputValue.OutputValue =>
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
