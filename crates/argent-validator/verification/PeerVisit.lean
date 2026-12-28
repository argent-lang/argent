import PeerVisitSpec
import SilFor

open Aeneas Aeneas.Std Validator Statements ControlRun
open FrameRun (State leave)

namespace PeerVisit

variable {S E Ty V T : Type} {d : View S E Ty} {m : Model S E Ty V T}

local notation "Exec" => Run d m.entry (Plain d m)

private theorem bodySequence {body : List S} {mid : State Bytes V} {result : Exit Bytes V}
    (run : Exec (.block body) mid result) :
    match result with
    | .next _ =>
      ∃ out, Exec (.sequence body) mid (.next out) ∧
        (∀ {s before}, Reaches d m (.sequence body) mid (.next out) s before →
          Reaches d m (.block body) mid result s before)
    | .returned _ => True := by
  cases run with
  | block ending sequence =>
    rename_i out
    cases out with
    | next frame => exact ⟨frame, sequence, fun point => .block ending point⟩
    | returned _ => trivial

private theorem leaveEmpty {saved body : State Bytes V} {names : List Bytes}
    (empty : EntryFrame.Empty saved) : EntryFrame.Empty (leave names saved body) :=
  ⟨empty.1, by simp [leave, empty.1]⟩

/-- Follow the successful loop run to the requested tick and keep the remaining
execution as a witness that the selected body's visits reach the same exit. -/
theorem sound : Sound := by
  intro S E Ty V T d m loop body ticks initial final binder j v entry binderAt
  induction ticks generalizing initial j with
  | nil => simp
  | cons tick ticks ih =>
    intro empty run selected
    cases run with
    | iter install lifetime block tail =>
      cases j with
      | zero =>
        have value : tick = v := by simpa using selected
        subst v
        have binding := SilHead.loopBinding entry binderAt install
        obtain ⟨out, executed, reached⟩ := bodySequence block
        refine ⟨_, out, ?_, ?_, executed, fun point =>
          .iteration install lifetime (reached point) tail⟩
        · rw [binding]
          exact empty
        · simp [binding, Store.put]
      | succ j =>
        obtain ⟨mid, out, midEmpty, value, executed, reached⟩ :=
          ih (leaveEmpty empty) tail (by simpa only [List.getElem?_cons_succ] using selected)
        exact ⟨mid, out, midEmpty, value, executed, fun point =>
          .later install lifetime block (reached point)⟩

end PeerVisit
