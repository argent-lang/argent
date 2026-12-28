import RouteBodySpec
import RouteLoopSpec

open Aeneas Aeneas.Std Validator ControlRun TransitionsSpec
open check.transition (Syntax Location Range Matched)
open Statements (Bytes View)
open TermRun (Domain Eval)
open FrameRun (State Related)
open RouteSlot (Slot World)

open check.transition (Route)
open RoutePart (StoreAt)

namespace RouteTicks

variable {A Ty S E K V T : Type} (api : Syntax A Ty S E) (a : A)
    (d : View S E K) (m : Model S E K V T) (dom : Domain V) (w : World V)
    (ops : RouteCall.Builtins V)

def bind (st : StoreAt V) (label : Bytes) (value : V) : StoreAt V :=
  { st with frame := Store.put st.frame value (.symbol label) }

/-- Run the output check for each position, ending body declarations
before restoring the loop binder. The empty range performs no writes. -/
inductive Each (route : Route) (body : Slice S) (array : Option E) (visible : Bool)
    (step : Matched E) (label : Bytes) : List Nat → StoreAt V → StoreAt V → Prop where
  | done : Each route body array visible step label [] st st
  | next {j : Nat} : Lifetime.Block d body.val labels →
      RouteBody.Delivered api a m dom w ops route body 0 array visible step
        (bind st label (dom.num j)) post →
      Each route body array visible step label js
        (FrameRun.leave [label] st (FrameRun.leave labels (bind st label (dom.num j)) post)) final →
      Each route body array visible step label (j :: js) st final

/-- The checked loop covers its entire body once per ordinal in order.
The count is read from the store used for the head. -/
def Sound : Prop :=
  ∀ {A Ty S E K V T : Type} {api : Syntax A Ty S E} {a : A}
    {d : View S E K} {m : Model S E K V T} {dom : Domain V} {w : World V} {ops : RouteCall.Builtins V}
    {range : Range} {ys body : Slice S} {i : Nat} {route array visible step st out},
    RouteBody.Context api a d m dom w ops →
    RouteLoop.Schedule dom m →
    Loop api a range ys i body → Body api a route body 0 array visible step →
    step.next.val = body.val.length →
    Run d m.entry (right d m) (.sequence (RouteGuard.code ys i (i+1))) st out →
    ∃ n : Nat, ∃ post, out = .next post ∧
      st.frame.globals (bytes range.count) = some (dom.num n) ∧ (n : Int) ≤ range.maximum.val ∧
      Each api a d m dom w ops route body array visible step (bytes range.position) (List.range n) st post

end RouteTicks
