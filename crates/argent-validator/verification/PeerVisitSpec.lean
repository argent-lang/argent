import EntryFrameSpec

open Aeneas Aeneas.Std Validator Statements ControlRun
open FrameRun (State)

namespace PeerVisit

/-- A tick in a normally completing entry loop has a body execution with the
binder set to that tick. Its statement visits belong to the enclosing run. -/
def Sound : Prop :=
  ∀ {S E Ty V T : Type} {d : View S E Ty} {m : Model S E Ty V T}
    {loop : S} {body : List S} {ticks : List V} {initial final : State Bytes V}
    {binder} {j : Nat} {v : V},
    m.entry = true →
    d.binder loop 0#usize = .ok (some binder) →
    EntryFrame.Empty initial →
    Run d m.entry (Plain d m) (.loop loop body ticks) initial (.next final) →
    ticks[j]? = some v →
    ∃ mid out, EntryFrame.Empty mid ∧ mid.frame.globals binder.name = some v ∧
      Run d m.entry (Plain d m) (.sequence body) mid (.next out) ∧
      (∀ {s before}, Reaches d m (.sequence body) mid (.next out) s before →
        Reaches d m (.loop loop body ticks) initial (.next final) s before)

end PeerVisit
