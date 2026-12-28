import RouteGuardSpec

open ControlRun (Model)
open TermRun (Domain)

namespace RouteLoop

/-- A successful zero-based range uses the evaluated integer count and
visits each ordinal below that count exactly once, in order. -/
structure Schedule {S E K V T : Type} (dom : Domain V) (m : Model S E K V T) : Prop where
  ticks : ∀ {hi : V} {maximum : Int} {values : List V},
    m.ops.schedule (dom.num 0) hi (dom.num maximum) values →
    ∃ n : Int, hi = dom.num n ∧ 0 ≤ n ∧ n ≤ maximum ∧
      values = (List.range n.toNat).map (fun j : Nat => dom.num (j : Int))

end RouteLoop
