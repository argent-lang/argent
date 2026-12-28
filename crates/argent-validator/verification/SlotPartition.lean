import SlotPartitionSpec
import ReaderOutputs

open Aeneas Aeneas.Std Validator
open outputs (Slot)

namespace SlotPartition

private theorem fromFlatten {count : Nat} {groups : List (List Nat)}
    (flat : groups.flatten = List.range count) : Covers count groups := by
  refine ⟨flat, ?_⟩
  intro k hk
  have mem : k ∈ groups.flatten := by rw [flat]; exact List.mem_range.mpr hk
  obtain ⟨slots, groupMem, slotMem⟩ := List.mem_flatten.mp mem
  obtain ⟨g, groupAt⟩ := List.mem_iff_getElem?.mp groupMem
  obtain ⟨j, slotAt⟩ := List.mem_iff_getElem?.mp slotMem
  exact ⟨g, j, slots, groupAt, slotAt⟩

private theorem flattenSingleton {α : Type*} (f : α → Nat) (xs : List α) :
    (xs.map fun x => [f x]).flatten = xs.map f := by
  induction xs <;> simp_all

private theorem ordinals {count : Nat} {slots : List Slot}
    (checked : Outputs.covers count slots) : slots.map (·.ordinal.val) = List.range count := by
  apply List.ext_getElem
  · simp [checked.1]
  · intro j inside _
    simpa using (checked.2 j (by simpa using inside)).2

theorem fixed {count : Nat} {slots : List Slot} (checked : Outputs.covers count slots) :
    Covers count (fixedGroups slots) := by
  apply fromFlatten
  rw [fixedGroups, flattenSingleton, ordinals checked]

/-- Include the range as a single group at its declaration position,
even when the actual range width is zero. -/
theorem mixed {count before width after : Nat} {front back : List Slot}
    (checked : Mixed.positions before after front back false)
    (total : count = before + width + after) :
    Covers count (mixedGroups count before width front back) ∧
      (mixedGroups count before width front back)[before]? = some (List.range' before width) := by
  obtain ⟨frontLength, backLength, forward, reverse⟩ := checked
  have frontOrd : front.map (·.ordinal.val) = List.range before :=
    ordinals ⟨frontLength, fun j inside => by simpa using forward j inside⟩
  have backOrd : back.reverse.map (fun slot => count - slot.ordinal.val) =
      List.range' (before + width) after := by
    apply List.ext_getElem
    · simp [backLength]
    · intro j inside _
      have jInside : j < back.length := by simpa using inside
      have reverseInside : back.length - 1 - j < back.length := by omega
      have position := (reverse width (back.length - 1 - j) reverseInside).2.2.2
      rw [List.getElem_map, List.getElem_reverse, List.getElem_range']
      have eq : count - back[back.length - 1 - j].ordinal.val =
          before + width + (after - (back.length - 1 - j) - 1) := by
        simpa [total] using position
      omega
  constructor
  · apply fromFlatten
    simp only [mixedGroups, fixedGroups, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, flattenSingleton, frontOrd, backOrd]
    have join (n q : Nat) : List.range n ++ List.range' n q = List.range (n + q) := by
      simpa only [List.range_eq_range', Nat.zero_add] using
        (List.range'_append_1 (s := 0) (m := n) (n := q))
    rw [join before width, join (before + width) after, ← total]
  · have beforeEq : (fixedGroups front).length = before := by simp [fixedGroups, frontLength]
    unfold mixedGroups
    rw [List.append_assoc, List.getElem?_append_right (by omega), beforeEq, Nat.sub_self]
    rfl

/-- Keep the accepted reader projections with their coverage witness.
The checked range position is the group containing the actual range. -/
theorem mixedOfReader {R : Type*} {readerApi : check.mixed.ReadSlot R} {reader : R}
    {handles range : Usize} {count width : Nat}
    (checked : ReaderOutputs.MixedSlots readerApi reader handles range)
    (total : count = handles.val - 1 + width) :
    ∃ (after : Usize) (front back : alloc.vec.Vec Slot),
      range.val + 1 + after.val = handles.val ∧
      check.mixed.collect readerApi reader handles range false = .ok front ∧
      check.mixed.collect readerApi reader handles after true = .ok back ∧
      Covers count (mixedGroups count range.val width front.val back.val) ∧
      (mixedGroups count range.val width front.val back.val)[range.val]? =
        some (List.range' range.val width) := by
  obtain ⟨after, front, back, size, readFront, readBack, positions⟩ := checked
  exact ⟨after, front, back, size, readFront, readBack, mixed positions (by omega)⟩

/-- A fixed reader acceptance and its executed count guard supply the
checked singleton groups for the actual count. -/
theorem fixedOfReader {A B Decl Input Output Auth Route S E : Type}
    {api : ast.Source A Decl Input Output Auth Route S E} {boundsApi : ast.Bounds B} {a : A}
    {entry : Decl} {bounds : B} {body : Slice S} {n : I64} {count : Nat}
    (ordinary : api.kind a entry = .ok .Leader)
    (accepted : check.outputs.check_body api boundsApi a entry bounds body = .ok true)
    (declared : check.outputs.declared api boundsApi a entry bounds = .ok (some (.Exact n)))
    (run : ReaderOutputs.Execution api.SilInst a body count) :
    ∃ slots, check.outputs.slots api a entry body = .ok (some slots) ∧
      Covers count (fixedGroups slots.val) := by
  obtain ⟨source, _, read, _, guards⟩ :=
    ReaderOutputs.acceptedGuards a api boundsApi entry bounds body ordinary accepted
  cases Option.some.inj (Result.ok_injective (declared.symm.trans read))
  obtain ⟨_, _, slots, _, readSlots, checked⟩ := guards
  obtain ⟨source, read, allowed⟩ :=
    ReaderOutputs.allowedOfExecution a api boundsApi entry bounds body count ordinary accepted run
  cases Option.some.inj (Result.ok_injective (declared.symm.trans read))
  have countEq : count = n.val.toNat := congrArg Int.toNat allowed
  exact ⟨slots, readSlots, fixed (countEq.symm ▸ checked)⟩

theorem sound : Sound := by
  intro count groups checked
  cases checked with
  | exact ordered => exact fixed ordered
  | ranged ordered total => exact (mixed ordered total).1

end SlotPartition
