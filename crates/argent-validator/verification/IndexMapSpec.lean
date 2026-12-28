import AuthRunSpec
import SlotPartitionSpec

open Aeneas Aeneas.Std Validator
open RouteSlot (World)

namespace RouteStep

/-- The ledger numbers the active input's authorized outputs in
transaction order. The script sees their absolute transaction indices. -/
def Ledger {V : Type} (w : RouteSlot.World V) (tx : Lineage.Tx) : Prop :=
  ∀ {k : Nat} {coin}, (tx.authorized w.input.outpoint)[k]? = some coin →
    ∃ i, w.authorized w.active k = some i ∧ w.outputs[i]? = some coin

/-- For each in-bounds item, the source demand uses the absolute output
index prescribed by its handle. This is independent of the executing arm. -/
def Indices {S E X R V : Type} (eff : AuthRun.Effects S E X R V)
    (groups : List (List Nat)) (group : R → Nat) : Prop :=
  ∀ (x : R) st {slots} {j k : Nat}, groups[group x]? = some slots →
    slots[j]? = some k →
    (eff.demand false x st).indices[j]? = eff.world.authorized eff.world.active k

end RouteStep

namespace IndexMap

/-- Canonical source indices are absolute transaction positions.
The ledger will ensure that none of the lookups are absent. -/
def indices {V : Type} (w : World V) (slots : List Nat) : List Nat :=
  slots.filterMap (w.authorized w.active)

def Total {V : Type} (w : World V) (count : Nat) : Prop :=
  ∀ k < count, ∃ i, w.authorized w.active k = some i

structure Mapped {V : Type} (w : World V) (slots : List Nat) : Prop where
  size : (indices w slots).length = slots.length
  atSlot : ∀ {j k : Nat}, slots[j]? = some k → (indices w slots)[j]? = w.authorized w.active k

def ByGroup {S E X R V : Type} (eff : AuthRun.Effects S E X R V)
    (groups : List (List Nat)) (group : R → Nat) : Prop :=
  ∀ (r : R) st {slots}, groups[group r]? = some slots →
    (eff.demand false r st).indices = indices eff.world slots

def Sound : Prop :=
  ∀ {S E X R V : Type} {eff : AuthRun.Effects S E X R V} {groups group tx},
    RouteStep.Ledger eff.world tx →
    SlotPartition.Checked (tx.authorized eff.world.input.outpoint).length groups →
    ByGroup eff groups group →
    RouteStep.Indices eff groups group

end IndexMap
