import SuffixScopeSpec
import ScopeReach

open Aeneas Aeneas.Std Validator Statements ActionRun
open ControlRun
open FrameRun (State)

namespace SuffixScope

variable {S E Ty V T : Type} {d : View S E Ty} {m : Model S E Ty V T}
  {task : Task S V} {st : State Bytes V} {out : Exit Bytes V} {s : S}
  {rt : State Bytes V}

/-- Reachability uses plain execution, which has no statement-head validity check. -/
theorem relabel (r : Reaches d m task st out s rt) (p : S → State Bytes V → Prop) :
    Reaches d { m with valid := p } task st out s rt := by
  induction r with
  | head run => exact .head run
  | child read act choice _ body => exact .child read act choice body
  | loop read act _ ticks => exact .loop read act ticks
  | first _ rest head => exact .first head rest
  | tail head _ rest => exact .tail head rest
  | early _ head => exact .early head
  | block ending _ body => exact .block ending body
  | iteration install lifetime _ rest body => exact .iteration install lifetime body rest
  | later install lifetime body _ rest => exact .later install lifetime body rest
  | stop install _ body => exact .stop install body

theorem sound : Sound := by
  intro S E Ty V T d m xs ys init final f s rt
  change Visited d m xs ys init final s rt ↔
    Visited d (focus d m xs ys init final) xs ys init final s rt
  constructor
  · rintro ⟨mid, prelude, reached⟩
    exact ⟨mid, prelude, relabel reached (Visited d m xs ys init final)⟩
  · rintro ⟨mid, prelude, reached⟩
    exact ⟨mid, prelude, relabel reached m.valid⟩

end SuffixScope
