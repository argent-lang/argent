import LedgerProjectionSpec
import SourceSlotsSpec

open Lineage (Bytes Coin)
open LedgerProjection

namespace Displaced

/-- The covenant input is at position zero. The funding input is masked.
Only the successor is bound to the covenant input. -/
def transaction (input successor : Coin) (before after : List Coin) : Transaction :=
  { inputs := [some input, none]
    sigScripts := [[], []]
    outputs := (before.map fun coin => ⟨coin, none⟩) ++
      (⟨successor, some 0⟩ :: (after.map fun coin => ⟨coin, none⟩)) }

/-- The absolute reads of the transaction. Only the authorized lookup and
output reads are used by the singleton demand. -/
def world (t : Transaction) (input : Coin) : RouteSlot.World Bytes :=
  { active := 0
    input
    outputs := t.outputs.map Payment.coin
    script := id
    script_inj := fun _ _ h => h
    element := fun _ _ => none
    authorized := fun i k => (positions i t.outputs)[k]?
    covenant := fun _ _ => none }

def demand (w : RouteSlot.World Bytes) (check : RouteDemand.Check Bytes) : RouteDemand.Demand Bytes :=
  { indices := IndexMap.indices w (SourceSlots.slots 1 1 1 0)
    expect := fun _ => check }

/-- A source singleton resolves to the actual successor past any unrelated
payments. Its acceptance depends on the check at that coin. -/
def Sound : Prop :=
  ∀ (input successor : Coin) (before after : List Coin),
    let t := transaction input successor before after
    let w := world t input
    Valid t [input] ∧ Reads t w ∧ RouteStep.Ledger w (project t) ∧
    (project t).authorized input.outpoint = [successor] ∧
    w.authorized w.active 0 = some before.length ∧
    w.outputs[before.length]? = some successor ∧
    IndexMap.indices w (SourceSlots.slots 1 1 1 0) = [before.length] ∧
    ∀ ops check, RouteDemand.Holds w ops (demand w check) ↔ RouteDemand.Passes w ops successor check

end Displaced
