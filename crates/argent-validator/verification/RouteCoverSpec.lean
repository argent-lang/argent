import RouteDemandSpec
import RouteStoreSpec

open Aeneas Aeneas.Std Validator ControlRun TransitionsSpec
open check.transition (Syntax Location Range Matched)
open Statements (Bytes View)
open TermRun (Domain Eval)
open FrameRun (State Related)
open RouteSlot (Slot World)

open check.transition (Route)
open RoutePart (StoreAt)

open RouteDemand (Demand Check Holds Passes Positions start Direct)
open RouteStore (Kept Scratch)
open check.transition (Materialized)

namespace RouteCover

variable {A Ty S E K V T : Type} (api : Syntax A Ty S E) (a : A)
    (d : View S E K) (m : Model S E K V T) (dom : Domain V) (w : World V)
    (ops : RouteCall.Builtins V)

/-- The local state obligation concerns values supplied to validation.
It has no premise of a successful validation call, no output coin and
no assumption that the transaction paid the required destination. -/
def Values (route : Route) (facts : Materialized) (st : StoreAt V)
    (visible : Bool) (claim : Check V)
    (ys : Slice S) (i : Nat) (array : Option E) (result : Matched E) : Prop :=
  ∀ {j k source actual wrapped first second post s ident args operand state tail dst},
    RoutePart.Source api a m route facts ys i array source st first →
    RoutePart.Layout api a m route facts ys j source actual wrapped first second →
    RoutePart.Selector api a m facts visible ys k second post →
    m.valid s post → Validation api a facts.proof ident args →
    At args 1 operand → CheckedOperand api a route facts wrapped operand actual result.source →
    List.Forall₂ (m.dst s post) args.val (dst :: state :: tail) →
    m.dst s post operand state →
    ∃ accept, claim = .materialize accept ∧ accept ident state tail

def Item (route : Route) (st : StoreAt V) (visible : Bool) (claim : Check V)
    (ys : Slice S) (i : Nat) (array : Option E) (result : Matched E) : Prop :=
  let built := fun facts => Values api a m route facts st visible claim ys i array result
  match route.output with
  | .ExactSelf => Direct w st claim none
  | .Foreign facts => built facts
  | .Current actor =>
    match Strategy route actor with
    | some .ActiveInput => Direct w st claim none
    | some .Fixed => ∀ id, actor.fixed = some id → ∀ s, m.valid s st →
      Direct w st claim (some (bytes id))
    | none => ∀ facts, actor.materialized = some facts → built facts

/-- The retained code for the requested item is either the singleton
span itself or the checked body of its own range loop. -/
def Site (route : Route) (ys : Slice S) (i : Nat) (result : Matched E)
    (body : Slice S) (offset : Nat) (array : Option E) (step : Matched E) : Prop :=
  match route.location with
  | .Single _ => body = ys ∧ offset = i ∧ array = none ∧ step = result
  | .Range r => offset = 0 ∧ array = result.source ∧ step.next.val = body.val.length ∧
    ∃ j, result.next.val = j + 1 ∧ Loop api a r ys j body

/-- Match source indices to prelude bindings and the expected data at
each position to its actual input state. A singleton starts at the
route's incoming store. Prior iterations of a range may change private
temporaries. -/
def Items (scratch : Bytes → Prop) (route : Route) (st : StoreAt V)
    (visible : Bool) (demand : Demand V) (ys : Slice S) (i : Nat) (result : Matched E) : Prop :=
  ∀ {j first body offset array step}, j < demand.indices.length →
    Kept scratch (start dom st j route.location) first →
    (∀ label, route.location = .Single label → first = st) →
    Site api a route ys i result body offset array step →
    Item api a m w route first visible (demand.expect j) body offset array step

abbrev Ready (scratch : Bytes → Prop) (route : Route) (st : StoreAt V)
    (visible : Bool) (demand : Demand V) (ys : Slice S) (i : Nat) (result : Matched E) :=
  Scratch scratch route ∧ Positions dom w scratch st.frame.globals demand.indices route.location ∧
    Items api a m dom w scratch route st visible demand ys i result

def Sound : Prop :=
  ∀ {A Ty S E K V T : Type} {api : Syntax A Ty S E} {a : A}
    {d : View S E K} {m : Model S E K V T} {dom : Domain V} {w : World V}
    {ops : RouteCall.Builtins V} {size : V → Option Nat}
    {route ys i visible result st post scratch demand},
    Ready api a m dom w scratch route st visible demand ys i result →
    st.frame.slots.length = st.keys.length →
    RouteExec.Executed api a d m dom w ops size route ys i visible result st post →
    Kept scratch st post ∧ Holds w ops demand

end RouteCover
