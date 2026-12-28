import RoutePartSpec

open Aeneas Aeneas.Std Validator ControlRun TransitionsSpec
open check.transition (Syntax Location Range Matched)
open Statements (Bytes View)
open TermRun (Domain Eval)
open FrameRun (State Related)
open RouteSlot (Slot World)

open check.transition (Route Materialized)
open RouteGuard (Readers)
open RoutePart (StoreAt)

namespace RouteBody

variable {A Ty S E K V T : Type} (api : Syntax A Ty S E) (a : A)
    (d : View S E K) (m : Model S E K V T) (dom : Domain V) (w : World V)
    (ops : RouteCall.Builtins V)

/-- Reader agreement and primitive laws at live points only. -/
structure Context : Prop where
  entry : m.entry = true
  views : Readers api a d
  live : ∀ {s st}, m.valid s st → RouteGuard.Laws api a m dom w st (m.dst s st)
  builtins : RouteCall.Laws m dom w ops

/-- A materialized successor carries the actual state values from one
operation to the next, in order. The state validation uses the store
resulting from the last generated declaration. -/
def Built (route : Route) (facts : Materialized) (ys : Slice S) (i : Nat)
    (array : Option E) (visible : Bool) (result : Matched E) (st post : StoreAt V) : Prop :=
  (route.state = .Absent → facts.layout.storage_fields.val = 0) ∧
  ∃ j k l source actual wrapped first second,
    i ≤ j ∧ j ≤ k ∧ k ≤ l ∧ result.next.val = l + 1 ∧
    RoutePart.Source api a m route facts ys i array source st first ∧
    RoutePart.Layout api a m route facts ys j source actual wrapped first second ∧
    RoutePart.Selector api a m facts visible ys k second post ∧
    RouteCall.Applied api a m dom w ops route facts wrapped actual result.source post

/-- One loop iteration or a singleton transition. Direct script checks
make no writes and identify a live guard state even inside a range. Other routes expose each generated declaration. -/
def Delivered (route : Route) (ys : Slice S) (i : Nat) (array : Option E)
    (visible : Bool) (result : Matched E) (st post : StoreAt V) : Prop :=
  let direct := fun fixed => result.source = none ∧ post = st ∧
    (∃ s, m.valid s st) ∧ RouteGuard.Locked dom w st.frame.globals route.location fixed
  let built := fun facts => Built api a m dom w ops route facts ys i array visible result st post
  match route.output with
  | .ExactSelf => direct none
  | .Foreign facts => built facts
  | .Current actor =>
    match Strategy route actor with
    | some .ActiveInput => direct none
    | some .Fixed => ∃ ident, actor.fixed = some ident ∧ direct (some (bytes ident))
    | none => ∃ facts, actor.materialized = some facts ∧ built facts

def Sound : Prop :=
  ∀ {A Ty S E K V T : Type} {api : Syntax A Ty S E} {a : A}
    {d : View S E K} {m : Model S E K V T} {dom : Domain V} {w : World V} {ops : RouteCall.Builtins V}
    {ys : Slice S} {i : Nat} {route array visible result st out},
    Context api a d m dom w ops → Body api a route ys i array visible result →
    Run d m.entry (right d m) (.sequence (RouteGuard.code ys i result.next.val)) st out →
    ∃ post, out = .next post ∧ Delivered api a m dom w ops route ys i array visible result st post

end RouteBody
