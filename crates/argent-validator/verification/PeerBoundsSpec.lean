import CurrentSpec
import ReaderSpec

open Aeneas Aeneas.Std Validator

namespace PeerBounds

/-- The initializer counts inputs for the covenant local. The bare count
has a zero offset. An explicit subtraction uses the returned literal. -/
def CountSyntax {A S E : Type*} (sil : ast.Sil A S E) (a : A)
    (value : E) (subtract : I64) : Prop :=
  (subtract = 0#i64 ∧ Current.Count sil a true value) ∨
  Current.Binary sil a value .Sub (Current.Count sil a true) (Current.Integer sil a subtract)

/-- An active guard read from the three-statement slice describes the actual
declaration and comparisons in the enclosing body. -/
def Sound : Prop :=
  ∀ {A S E : Type} {sil : ast.Sil A S E} {a : A}
    {body bounds : Slice S} {pos : Usize} {subtract lo hi : I64},
    bounds.val = body.val.slice pos.val (pos.val + 3) →
    check.outputs.bounded sil a bounds true = .ok (some (.Bounded true subtract lo hi)) →
    ∃ (id : Slice U8) (value : E) (room : pos.val + 2 < body.val.length),
      sil.stmt a body.val[pos.val] = .ok (.Let id .Int (some value)) ∧
      CountSyntax sil a value subtract ∧
      ReaderOutputs.BoundSyntax sil a body.val[pos.val + 1] id .Ge lo ∧
      ReaderOutputs.BoundSyntax sil a body.val[pos.val + 2] id .Le hi

end PeerBounds
