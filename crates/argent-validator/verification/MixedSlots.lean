import MixedSlotsSpec
import ScanSlots
import Outputs

open Aeneas Aeneas.Std Aeneas.Std.WP Validator ReaderProof
open outputs (Slot)

namespace MixedSlots

private theorem subVal {x y result : Usize} (sub : (x - y : Result Usize) = .ok result) :
    result.val = x.val - y.val := by
  have equivalent := UScalar.sub_equiv x y
  rw [sub] at equivalent
  have value : x.val = result.val + y.val := equivalent.2.1
  omega

private theorem orderedRead {R : Type*} {readerApi : check.mixed.ReadSlot R} {reader : R}
    {handles count : Usize} {fromEnd reserveLeader : Bool} {slots : alloc.vec.Vec Slot}
    (collected : check.mixed.collect readerApi reader handles count fromEnd = .ok slots)
    (accepted : outputs.ordered_at count slots.deref reserveLeader = .ok true)
    {position : Nat} (inside : position < count.val) :
    ∃ slot, ScanSlots.Read readerApi reader handles fromEnd position slot ∧
      slot.active = true ∧ slot.ordinal.val = position + (if reserveLeader then 1 else 0) := by
  have checked := Outputs.orderedAtSound count slots.deref reserveLeader
  rw [accepted] at checked
  obtain ⟨full, ordered⟩ := (spec_ok _).mp checked rfl
  simp only [alloc.vec.Vec.deref, Slice.from_val] at full ordered
  obtain ⟨slot, atPosition, read⟩ := ScanSlots.sound (results := slots) full collected position inside
  have valid : position < slots.val.length := by omega
  rw [List.getElem?_eq_getElem valid] at atPosition
  obtain rfl := Option.some.inj atPosition
  exact ⟨_, read, ordered position valid⟩

/-- Acceptance supplies the active lookup and required ordinal on the same
reader at each singleton's original handle index. -/
theorem sound : Sound := by
  intro R readerApi reader handles range reserveLeader accepted j inside distinct
  unfold check.mixed.check at accepted
  split at accepted
  · simp at accepted
  rename_i inRange
  have rangeInside : range.val < handles.val := by
    change ¬ handles.val ≤ range.val at inRange
    omega
  obtain ⟨front, collectedFront, accepted⟩ := bindOk accepted
  dsimp only at accepted
  split at accepted
  · simp at accepted
  obtain ⟨remainder, removedRange, accepted⟩ := bindOk accepted
  obtain ⟨after, removedOne, accepted⟩ := bindOk accepted
  have remainderVal := subVal removedRange
  have afterVal : after.val = handles.val - range.val - 1 := by
    simpa [remainderVal] using subVal removedOne
  obtain ⟨back, collectedBack, accepted⟩ := bindOk accepted
  unfold Validator.mixed.ordered at accepted
  obtain ⟨ok, orderedFront, accepted⟩ := bindOk accepted
  cases ok
  · simp at accepted
  have distinctVal : j.val ≠ range.val := by
    intro same
    apply distinct
    scalar_tac
  by_cases suffix : range.val < j.val
  · let position := handles.val - 1 - j.val
    have scanned : position < after.val := by dsimp [position]; omega
    obtain ⟨slot, ⟨readIndex, indexVal, read⟩, active, distance⟩ :=
      orderedRead collectedBack accepted scanned
    have sameIndex : readIndex = j := by
      simp only [ite_true] at indexVal
      have sameVal : readIndex.val = j.val := by dsimp [position] at indexVal; omega
      scalar_tac
    refine ⟨slot, ?_, active, ?_⟩
    · simpa [suffix, sameIndex] using read
    · simp [suffix, position] at distance ⊢
      omega
  · have scanned : j.val < range.val := by omega
    obtain ⟨slot, ⟨readIndex, indexVal, read⟩, active, ordinal⟩ :=
      orderedRead collectedFront orderedFront scanned
    have sameIndex : readIndex = j := by
      simp only [Bool.false_eq_true, ite_false] at indexVal
      scalar_tac
    exact ⟨slot, by simpa [suffix, sameIndex] using read, active,
      by simpa [suffix] using ordinal⟩

end MixedSlots
