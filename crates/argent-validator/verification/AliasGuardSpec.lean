import Validator

open Aeneas Aeneas.Std Validator

namespace AliasGuard

/-- The alias scan checks writes at every other statement. Fallthrough
rules out a return in the statement or one of its nested bodies. -/
def Sound : Prop :=
  ∀ {A S E : Type} {api : ast.Sil A S E} {a : A} {body : Slice S} {atPos : Usize}
    {label : Slice U8},
    check.prelude.no_other_write api a body atPos label = .ok true →
    ∀ (i : Nat) (s : S), body.val[i]? = some s → i ≠ atPos.val →
      ast.falls_through api a s = .ok true → ast.preserves api a s label = .ok true

end AliasGuard
