import ScopeReachSpec

open Aeneas Aeneas.Std Validator Statements ActionRun
open FrameRun (State leave)

namespace ControlRun

variable {S E Ty V T : Type} {d : View S E Ty} {m : Model S E Ty V T}
  {task : Task S V} {initial : State Bytes V} {out : Exit Bytes V}

/-- Every reachable point has a complete execution witness, including
the path from that point to the specified exit. -/
theorem Reaches.run {t : S} {rt : State Bytes V}
    (reached : Reaches d m task initial out t rt) :
    Run d m.entry (Plain d m) task initial out := by
  induction reached with
  | head run => exact run
  | child read act choice _ body => exact .child read act choice body
  | loop read act _ ticks => exact .repeat read act ticks
  | first _ rest head => exact .step head rest
  | tail head _ rest => exact .step head rest
  | early _ head => exact .early head
  | block ending _ body => exact .block ending body
  | iteration install lifetime _ rest body => exact .iter install lifetime body rest
  | later install lifetime body _ rest => exact .iter install lifetime body rest
  | stop install _ body => exact .stop install body

/-- The indicated statement itself executes successfully in the indicated state. -/
theorem Reaches.statement {t : S} {rt : State Bytes V}
    (reached : Reaches d m task initial out t rt) :
    ∃ result, Run d m.entry (Plain d m) (.statement t) rt result := by
  induction reached with
  | head run => exact ⟨_, run⟩
  | _ => assumption

/-- Supply the invariant precisely when a statement executes. All choices,
values, iteration states and the final exit are preserved. -/
theorem annotate (live : Live d m task initial out)
    (run : Run d m.entry (Plain d m) task initial out) :
    Run d m.entry (right d m) task initial out := by
  induction run with
  | bind read act install =>
    exact .bind read ⟨live (.head (.bind read act install)), act.2⟩ install
  | write act assign =>
    exact .write ⟨live (.head (.write act assign)), act.2⟩ assign
  | finish act =>
    exact .finish ⟨live (.head (.finish act)), act.2⟩
  | child read act choice body ih =>
    exact .child read ⟨live (.head (.child read act choice body)), act.2⟩ choice
      (ih fun point => live (.child read act choice point))
  | «repeat» read act ticks ih =>
    exact .repeat read ⟨live (.head (.repeat read act ticks)), act.2⟩
      (ih fun point => live (.loop read act point))
  | empty => exact .empty
  | step head rest first tail =>
    exact .step (first fun point => live (.first point rest))
      (tail fun point => live (.tail head point))
  | early _ ih => exact .early (ih fun point => live (.early point))
  | block ending _ ih => exact .block ending (ih fun point => live (.block ending point))
  | done => exact .done
  | iter install lifetime body rest current later =>
    exact .iter install lifetime
      (current fun point => live (.iteration install lifetime point rest))
      (later fun point => live (.later install lifetime body point))
  | stop install _ ih => exact .stop install (ih fun point => live (.stop install point))

end ControlRun
