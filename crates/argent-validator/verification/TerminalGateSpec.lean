import TerminalSpec

open Aeneas Aeneas.Std Validator

namespace TerminalGate

/-- Look up a local output by its resolved declaration ordinal. A
foreign or missing route is outside the list. It cannot supply a
local output in the proof or in the replay of the source body. -/
def group {Q S E X R : Type} (api : check.body.Source Q S E X R) (q : Q)
    (count : Nat) (route : R) : Nat :=
  match (api.current_output q route).match with
  | .ok (some i) => i.val
  | _ => count

/-- For any explicitly typed output list, the terminal checker proves
coverage separately on every arm. The group count is the current
prelude's output count. Reader agreement links it to the declaration. -/
def Sound : Prop :=
  ∀ {Q S E X R O : Type} {api : check.body.Source Q S E X R} {q : Q}
    {outputs : Slice O} {count : Usize} {xs : Slice X},
    check.body.terminal api q (.Outputs outputs) count xs = .ok true →
    Terminal.Named api q (group api q count.val) count.val xs.val

end TerminalGate
