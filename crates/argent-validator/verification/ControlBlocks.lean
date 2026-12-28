import ControlRunSpec
import FrameRun
import Lifetime
import Statements

open Aeneas Aeneas.Std Validator Statements
open Validator.check.values (Scope)
open FrameRun (State Related)

namespace ControlRun

variable {S E Ty V : Type} {d : View S E Ty} {entry : Bool}
variable {left : Machine S Usize V} {right : Machine S Bytes V}
variable {before mid after : Scope} {s t : S} {ls rs : List S}

/-- Scope extension at unchanged depth can affect only inactive slots. -/
theorem reindex {l : State Usize V} {r : State Bytes V}
    (ext : Extends before after) (used : after.used.val = before.used.val) :
    Related before l r ↔ Related after l r := by
  have same : Statements.restore before after = after := by
    unfold Statements.restore
    rw [← UScalar.eq_of_val_eq used]
  rw [← FrameRun.restore ext, same]

theorem emptySim : Sim d entry left right before before (.sequence []) (.sequence []) := by
  intro st rt out related run
  cases run
  exact ⟨_, .empty, .next related⟩

/-- A return bypasses the remaining statements on both sides. Only normal
execution of the first statement needs a related intermediate state. -/
theorem seqSim (first : Sim d entry left right before mid (.statement s) (.statement t))
    (rest : Sim d entry left right mid after (.sequence ls) (.sequence rs)) :
    Sim d entry left right before after (.sequence (s :: ls)) (.sequence (t :: rs)) := by
  intro st rt out related run
  cases run with
  | step head tail =>
    obtain ⟨_, one, same⟩ := first related head
    cases same with
    | next middle =>
      obtain ⟨result, more, final⟩ := rest middle tail
      exact ⟨result, .step one more, final⟩
  | early head =>
    obtain ⟨_, one, same⟩ := first related head
    cases same
    exact ⟨_, .early one, .returned⟩

/-- Restore the enclosing frame after the sequence. A return carries its
values unchanged and requires no reconstruction of the discarded stack. -/
theorem blockSim (wf : Lifetime.Mode d entry ls)
    (walk : Walk d (.sequence ls rs) before after)
    (seq : Sim d entry left right before after (.sequence ls) (.sequence rs)) :
    Sim d entry left right before before (.block ls) (.block rs) := by
  intro st rt out related run
  cases run with
  | block ending body =>
    obtain ⟨_, replay, same⟩ := seq related body
    refine ⟨_, .block (Lifetime.ending wf walk ending) replay, ?_⟩
    cases same with
    | returned => exact .returned
    | next result =>
      exact .next ((FrameRun.restore walk.extends).mp (FrameRun.exit related result walk.extends _))

theorem emptyBlockSim : Sim d entry left right before before (.block []) (.block []) :=
  blockSim (by intro s mem; cases mem) .empty emptySim

end ControlRun
