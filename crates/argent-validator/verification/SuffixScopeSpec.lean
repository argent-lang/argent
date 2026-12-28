import ScopeReachSpec

open Aeneas Aeneas.Std Validator Statements ActionRun
open ControlRun
open FrameRun (State)

namespace SuffixScope

variable {S E Ty V T : Type}

/-- The statement head and incoming state occur on a complete successful suffix
after a successful prefix. The prefix supplies the suffix's initial state. -/
def Visited (d : View S E Ty) (m : Model S E Ty V T) (xs ys : List S)
    (init final : State Bytes V) (s : S) (rt : State Bytes V) : Prop :=
  ∃ mid, Run d m.entry (Plain d m) (.sequence xs) init (.next mid) ∧
    Reaches d m (.sequence ys) mid (.next final) s rt

/-- Record suffix visits as the model's validity predicate. -/
def focus (d : View S E Ty) (m : Model S E Ty V T) (xs ys : List S)
    (init final : State Bytes V) : Model S E Ty V T :=
  { m with valid := Visited d m xs ys init final }

/-- The focused model's own retained execution yields the same suffix visits. -/
def Sound : Prop :=
  ∀ {S E Ty V T : Type} (d : View S E Ty) (m : Model S E Ty V T) (xs ys : List S)
    (init final : State Bytes V),
    let f := focus d m xs ys init final
    ∀ s rt, f.valid s rt ↔ Visited d f xs ys init final s rt

end SuffixScope
