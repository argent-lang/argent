import RouteLoopSpec
import RouteGuard
import SilFor

open Aeneas Aeneas.Std Validator ControlRun TransitionsSpec
open check.transition (Syntax Range)
open Statements (Bytes View)
open TermRun (Domain)
open FrameRun (State)

namespace RouteLoop

variable {A Ty S E K V T : Type} {api : Syntax A Ty S E} {a : A}
    {d : View S E K} {m : Model S E K V T} {dom : Domain V} {w : RouteSlot.World V}
    {range : Range} {ys body : Slice S} {i : Nat} {st : State Bytes V} {out : Exit Bytes V}

/-- The retained range head reads its checked count and runs the resulting
ordinal schedule with the checked position binder. -/
theorem scheduled (views : RouteGuard.Readers api a d)
    (laws : ∀ {s}, m.valid s st → RouteSlot.Laws api a dom w st.frame.globals (m.dst s st))
    (schedule : Schedule dom m) (checked : Loop api a range ys i body)
    (run : Run d m.entry (right d m) (.sequence (RouteGuard.code ys i (i + 1))) st out) :
    ∃ (n : Nat) (s : S), st.frame.globals (bytes range.count) = some (dom.num (n : Int)) ∧
      (n : Int) ≤ range.maximum.val ∧ At ys i s ∧
      (∃ binder, d.binder s 0#usize = .ok (some binder) ∧ binder.name = bytes range.position) ∧
      Run d m.entry (right d m) (.loop s body.val ((List.range n).map (fun j : Nat => dom.num (j : Int)))) st out := by
  obtain ⟨_, _, _, ⟨s, atStmt, stmtRead⟩, startRead, stopRead, maxRead⟩ := checked
  rw [RouteGuard.atOne atStmt rfl] at run
  have head := RouteGuard.single run
  have eval := laws (SilHead.live head)
  obtain ⟨command, startAt, stopAt, maxAt, binder⟩ := views.loop stmtRead
  obtain ⟨_, _, _, _, start, stop, cap, actual, loop⟩ :=
    SilHead.scheduled command startAt stopAt maxAt head
  rw [eval.int startRead start, eval.int maxRead cap] at actual
  obtain ⟨count, stopEq, nonneg, within, rfl⟩ := schedule.ticks actual
  have countEq := Int.toNat_of_nonneg nonneg
  refine ⟨count.toNat, s, ?_, ?_, atStmt, binder, loop⟩
  · rw [countEq, ← stopEq]
    exact eval.ident stopRead stop
  · rw [countEq]
    exact within

end RouteLoop
