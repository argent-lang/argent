import DisplacedSpec
import LedgerProjection

open Lineage (Bytes Coin)
open LedgerProjection

namespace Displaced

private theorem spentOnly {input successor : Coin} {before after : List Coin} {i : Nat} {coin : Coin}
    (read : spentAt (transaction input successor before after) i = some coin) :
    i = 0 ∧ coin = input := by
  cases i with
  | zero =>
    have same : input = coin := by simpa [spentAt, transaction] using read
    exact ⟨rfl, same.symm⟩
  | succ i => cases i <;> simp [spentAt, transaction] at read

private theorem unboundPositions (coins : List Coin) :
    positions 0 (coins.map fun coin => ⟨coin, none⟩) = [] := by
  induction coins with
  | nil => rfl
  | cons _ _ ih => simp [positions, ih]

private theorem successorPosition (input successor : Coin) (before after : List Coin) :
    positions 0 (transaction input successor before after).outputs = [before.length] := by
  induction before with
  | nil => simp [transaction, positions, unboundPositions]
  | cons first rest ih =>
    change positions 0 (⟨first, none⟩ :: (transaction input successor rest after).outputs) =
      [rest.length + 1]
    simp [positions, ih]

private theorem successorAt (input successor : Coin) (before after : List Coin) :
    (world (transaction input successor before after) input).outputs[before.length]? =
      some successor := by
  rw [world, List.getElem?_map, transaction, List.getElem?_append_right (by simp)]
  simp

theorem sound : Sound := by
  intro input successor before after t w
  have valid : Valid t [input] := by
    constructor
    · intro i coin read
      simp [(spentOnly read).2]
    · intro i j a b atI atJ _
      exact (spentOnly atI).1.trans (spentOnly atJ).1.symm
  have reads : Reads t w := ⟨rfl, rfl, fun _ => rfl⟩
  obtain ⟨size, ledger⟩ := (LedgerProjection.sound valid).2 reads
  have position : positions 0 t.outputs = [before.length] :=
    successorPosition input successor before after
  have slot : w.authorized w.active 0 = some before.length := by
    change (positions 0 t.outputs)[0]? = some before.length
    simp [position]
  have selected := successorAt input successor before after
  have one : ((project t).authorized input.outpoint).length = 1 := by
    simpa [w, world, position] using size
  obtain ⟨coin, authorization⟩ := List.length_eq_one_iff.mp one
  have atZero : ((project t).authorized w.input.outpoint)[0]? = some coin := by
    change ((project t).authorized input.outpoint)[0]? = some coin
    simp [authorization]
  obtain ⟨i, authorizedIndex, actual⟩ := ledger atZero
  have sameIndex := Option.some.inj (authorizedIndex.symm.trans slot)
  subst i
  have sameCoin := Option.some.inj (actual.symm.trans selected)
  subst coin
  have indices : IndexMap.indices w (SourceSlots.slots 1 1 1 0) = [before.length] := by
    change IndexMap.indices w [0] = _
    simp [IndexMap.indices, slot]
  refine ⟨valid, reads, ledger, authorization, slot, selected, indices, ?_⟩
  intro ops check
  constructor
  · intro holds
    have first : (demand w check).indices[0]? = some before.length := by simp [demand, indices]
    obtain ⟨actual, found, passed⟩ := holds first
    have same := Option.some.inj (found.symm.trans selected)
    subst actual
    exact passed
  · intro passed j i found
    change (IndexMap.indices w (SourceSlots.slots 1 1 1 0))[j]? = some i at found
    rw [indices] at found
    cases j with
    | zero =>
      have same := Option.some.inj found
      subst i
      exact ⟨successor, selected, passed⟩
    | succ j => simp at found

/-- Whether the selected lock agrees is independent of the other payments. -/
theorem lockAtSuccessor {input successor : Coin} {before after : List Coin}
    {ops : RouteCall.Builtins Bytes} {expected : Bytes} :
    let w := world (transaction input successor before after) input
    RouteDemand.Holds w ops (demand w (.fixed expected)) ↔ successor.lockingScript = expected := by
  obtain ⟨_, _, _, _, _, _, _, checks⟩ := sound input successor before after
  exact checks ops (.fixed expected)

/-- A lock read at the routed slot distinguishes the two script arrangements
in the one-payment regression. The binding stays on output slot
one. The fixed lock check here is a probe of the ledger slot. -/
theorem swapped (input successor decoy : Coin)
    (different : decoy.lockingScript ≠ successor.lockingScript) (ops : RouteCall.Builtins Bytes) :
    let good := world (transaction input successor [decoy] []) input
    let badSuccessor := { successor with lockingScript := decoy.lockingScript }
    let goodDecoy := { decoy with lockingScript := successor.lockingScript }
    let bad := world (transaction input badSuccessor [goodDecoy] []) input
    good.outputs[1]? = some successor ∧ bad.outputs[0]? = some goodDecoy ∧
    RouteDemand.Holds good ops (demand good (.fixed successor.lockingScript)) ∧
    ¬ RouteDemand.Holds bad ops (demand bad (.fixed successor.lockingScript)) := by
  dsimp only
  refine ⟨rfl, rfl, lockAtSuccessor.mpr rfl, ?_⟩
  intro passed
  have same := (lockAtSuccessor (input := input)
    (successor := { successor with lockingScript := decoy.lockingScript })
    (before := [{ decoy with lockingScript := successor.lockingScript }]) (after := [])
    (ops := ops) (expected := successor.lockingScript)).mp passed
  exact different same

end Displaced
