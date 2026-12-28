import Semantics
import CurrentSpec

open Aeneas Aeneas.Std Validator

namespace GroupShape

variable {A S E : Type*}

/-- Syntax of the observation emitted by the retained group reader.
Count and slot observations are available only when the previous binding
is known. Each preserves the operand order used by the Rust matcher. -/
def Shape (sil : ast.Sil A S E) (a : A) (s : S) (bound : Bool) :
    check.groups.Observation → Prop
  | .Bind active => ReaderRule5.StatementShape a sil s (.BindCovenant active)
  | .Count n =>
    bound = true ∧ ∃ condition left right ident,
      sil.stmt a s = .ok (.Require condition) ∧
      sil.expr a condition = .ok (.Binary .Eq left right) ∧
      Current.Call sil a left "OpCovInputCount" [ident] ∧
      Current.Ident sil a ast.COV ident ∧ Current.Integer sil a n right
  | .Slot n =>
    bound = true ∧ ∃ condition left right ident ordinal,
      sil.stmt a s = .ok (.Require condition) ∧
      sil.expr a condition = .ok (.Binary .Eq left right) ∧
      Current.Call sil a left "OpCovInputIdx" [ident, ordinal] ∧
      Current.Ident sil a ast.COV ident ∧ Current.Integer sil a n ordinal ∧
      Current.Active sil a right
  | .Unrelated => ReaderRule5.StatementShape a sil s .Unrelated
  | .Stop => True

def Sound : Prop :=
  ∀ {A S E : Type*} {sil : ast.Sil A S E} {a : A} {s : S}
    {bound : Bool} {obs : check.groups.Observation},
    check.groups.project sil a s bound = .ok obs → Shape sil a s bound obs

end GroupShape
