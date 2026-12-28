import GroupOrderSpec
import SlotPartition

open Aeneas Aeneas.Std Validator
open outputs (Slot)

namespace GroupOrder

private theorem singletonAt {count g : Nat} {slots : List Slot}
    (checked : Outputs.covers count slots) (inside : g < count) :
    (SlotPartition.fixedGroups slots)[g]? = some [g] := by
  have index : g < slots.length := by simpa only [checked.1] using inside
  rw [SlotPartition.fixedGroups, List.getElem?_map, List.getElem?_eq_getElem index,
    Option.map_some, (checked.2 g index).2]

/-- Each checked group occupies its declaration position, including the
range group and the trailing singletons indexed from the ledger end. -/
theorem sound : Sound := by
  intro count length range groups agreement
  cases agreement with
  | fixed checked position size =>
    refine ⟨.exact checked, by simp [SlotPartition.fixedGroups, checked.1, size], ?_, by omega⟩
    intro g inside
    rw [ite_eq_left (by omega)]
    exact singletonAt checked (by omega)
  | @mixed after front back width checked total declaredLength =>
    have positions := checked
    obtain ⟨frontLength, backLength, forward, reverse⟩ := positions
    have prefixSize : (SlotPartition.fixedGroups front).length = range := by
      simp [SlotPartition.fixedGroups, frontLength]
    have frontWithRangeSize :
        (SlotPartition.fixedGroups front ++ [List.range' range width]).length = range + 1 := by
      simp [prefixSize]
    refine ⟨.ranged checked total, ?_, ?_, by omega⟩
    · simp [SlotPartition.mixedGroups, prefixSize, backLength, declaredLength]
      omega
    · intro g inside
      by_cases before : g < range
      · rw [ite_eq_left before]
        unfold SlotPartition.mixedGroups
        rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
        exact singletonAt ⟨frontLength, fun j h => by simpa using forward j h⟩ before
      · rw [ite_eq_right before]
        by_cases center : g = range
        · subst g
          have widthEq : count - (length - 1) = width := by omega
          simpa only [ite_true, widthEq] using (SlotPartition.mixed checked total).2
        · rw [ite_eq_right center]
          have backIndex : g - (range + 1) < back.reverse.length := by
            simp only [List.length_reverse, backLength]
            omega
          have reverseIndex : back.length - 1 - (g - (range + 1)) < back.length := by
            rw [List.length_reverse, backLength] at backIndex
            omega
          have position := (reverse width (back.length - 1 - (g - (range + 1))) reverseIndex).2.2.2
          unfold SlotPartition.mixedGroups
          rw [List.getElem?_append_right (by omega), frontWithRangeSize, List.getElem?_map,
            List.getElem?_eq_getElem backIndex, Option.map_some, List.getElem_reverse]
          have ordinal : count - back[back.length - 1 - (g - (range + 1))].ordinal.val =
              range + width + (after - (back.length - 1 - (g - (range + 1))) - 1) := by
            simpa [total] using position
          have same : range + width + (after - (back.length - 1 - (g - (range + 1))) - 1) =
              count - (length - g) := by omega
          rw [ordinal, same]

end GroupOrder
