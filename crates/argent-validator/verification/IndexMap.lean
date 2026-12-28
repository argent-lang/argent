import IndexMapSpec
import SlotPartition

open Aeneas Aeneas.Std Validator
open RouteSlot (World)

namespace IndexMap

variable {V : Type} {w : World V} {count : Nat}

theorem total {tx : Lineage.Tx} (ledger : RouteStep.Ledger w tx) :
    Total w (tx.authorized w.input.outpoint).length := by
  intro k bound
  obtain ⟨i, index, _⟩ := ledger (List.getElem?_eq_getElem bound)
  exact ⟨i, index⟩

theorem mapped {slots : List Nat} (existsAt : Total w count)
    (inside : ∀ k ∈ slots, k < count) : Mapped w slots := by
  induction slots with
  | nil =>
    exact ⟨rfl, by simp⟩
  | cons k slots ih =>
    obtain ⟨i, found⟩ := existsAt k (inside k List.mem_cons_self)
    have rest := ih (fun j member => inside j (List.mem_cons_of_mem _ member))
    have head : indices w (k :: slots) = i :: indices w slots := by simp [indices, found]
    constructor
    · rw [head, List.length_cons, rest.size, List.length_cons]
    · intro j m atSlot
      rw [head]
      cases j with
      | zero =>
        cases Option.some.inj atSlot
        exact found.symm
      | succ j => exact rest.atSlot atSlot

theorem member {groups : List (List Nat)} {slots : List Nat} {g : Nat}
    (full : Total w count) (covered : SlotPartition.Checked count groups)
    (atGroup : groups[g]? = some slots) : Mapped w slots := by
  apply mapped full
  intro k part
  have all : k ∈ groups.flatten := List.mem_flatten.mpr ⟨slots, List.mem_of_getElem? atGroup, part⟩
  rw [(SlotPartition.sound covered).flatten] at all
  exact List.mem_range.mp all

theorem sound : Sound := by
  intro S E X R V eff groups group tx ledger covered natural x st slots j k atGroup atSlot
  rw [natural x st atGroup]
  exact (member (total ledger) covered atGroup).atSlot atSlot

end IndexMap
