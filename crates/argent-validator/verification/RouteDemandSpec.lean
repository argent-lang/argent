import RouteExecSpec

open Aeneas Aeneas.Std Validator ControlRun TransitionsSpec
open check.transition (Syntax Location Range Matched)
open Statements (Bytes View)
open TermRun (Domain Eval)
open FrameRun (State Related)
open RouteSlot (Slot World)

open check.transition (Route)
open RoutePart (StoreAt)

namespace RouteDemand

/-- A direct check identifies the script. A materialized check constrains
the physical state and template arguments sent to the validation primitive. -/
inductive Check (V : Type) where
  | exact
  | fixed (lock : Lineage.Bytes)
  | materialize (accept : Bytes → V → List V → Prop)

/-- Output indices in source declaration order. The expected state may
differ at each position in a range. -/
structure Demand (V : Type) where
  indices : List Nat
  expect : Nat → Check V

variable {V : Type} (dom : Domain V) (w : World V) (ops : RouteCall.Builtins V)

def Passes (coin : Lineage.Coin) : Check V → Prop
  | .exact => coin.lockingScript = w.input.lockingScript
  | .fixed lock => coin.lockingScript = lock
  | .materialize accept => ∃ ident state tail,
      accept ident state tail ∧ ops.validates ident coin state tail

def Holds (demand : Demand V) : Prop :=
  ∀ {j i : Nat}, demand.indices[j]? = some i →
    ∃ coin, w.outputs[i]? = some coin ∧ Passes w ops coin (demand.expect j)

/-- The prelude supplies the indices, the count and any live group or
spawn binding. Route temporaries must preserve these names. The loop
itself installs the position at each iteration. -/
def Positions (scratch : Bytes → Prop) (g : Bytes → Option V) (indices : List Nat) :
    Location → Prop
  | .Single id => ¬ scratch (bytes id) ∧ ∃ i : Nat, indices = [i] ∧ g (bytes id) = some (dom.num i)
  | .Range r =>
    let pos := bytes r.position
    ¬ scratch pos ∧ g (bytes r.count) = some (dom.num indices.length) ∧
    match r.index with
    | .Current => ∀ (j i : Nat), indices[j]? = some i →
        ∃ k : Nat, (k : Int) = r.start.val + (j : Int) ∧ w.authorized w.active k = some i
    | .Observed id => ¬ scratch (bytes id) ∧ bytes id ≠ pos ∧ ∃ v, g (bytes id) = some v ∧
        ∀ (j i : Nat), indices[j]? = some i →
          ∃ k : Nat, (k : Int) = r.start.val + (j : Int) ∧ w.covenant v k = some i
    | .Spawned id => ¬ scratch (bytes id) ∧ bytes id ≠ pos ∧ ∃ v,
        g (bytes id) = some v ∧ ∀ (j k : Nat), indices[j]? = some k → w.element v j = some (dom.num k)

def start (dom : Domain V) (st : StoreAt V) (j : Nat) : Location → StoreAt V
  | .Single _ => st
  | .Range r => RouteTicks.bind st (bytes r.position) (dom.num j)

def Direct (st : StoreAt V) (claim : Check V) : Option Bytes → Prop
  | none => claim = .exact
  | some label => ∃ lock, claim = .fixed lock ∧ st.frame.globals label = some (w.script lock)

end RouteDemand
