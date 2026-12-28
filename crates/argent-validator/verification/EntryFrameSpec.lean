import ScopeReachSpec

open Aeneas Aeneas.Std Validator ControlRun Statements
open FrameRun (State Related)

namespace EntryFrame

/-- Entry declarations live in the named store. The local stack belongs to
helper execution. -/
def Empty {K V : Type} (st : State K V) : Prop :=
  st.keys = [] ∧ st.frame.slots = []

/-- Entry-scope setup and retained prelude execution discharge the target
layout conditions. Source setup and agreement of named reads suffice. -/
def Sound : Prop :=
  ∀ {S E Ty V T : Type} {d : View S E Ty} {m : Model S E Ty V T}
    {xs : List S} {initial mid : State Bytes V} {source : State Usize V}
    {env : check.access.Environment} {scope : check.values.Scope},
    check.values.Scope.entry env = .ok scope →
    m.entry = true →
    Empty initial →
    Run d m.entry (Plain d m) (.sequence xs) initial (.next mid) →
    (Related scope source mid ↔
      Empty source ∧ ∀ label, source.frame.globals label = mid.frame.globals label)

end EntryFrame
