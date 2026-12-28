import Semantics

open Aeneas Aeneas.Std Validator
open outputs (Slot)

namespace SlotPartition

/-- Each fixed declaration contributes its checked authorization ordinal. -/
def fixedGroups (slots : List Slot) : List (List Nat) :=
  slots.map fun slot => [slot.ordinal.val]

/-- The reader returns the trailing slots from the end. Reverse them to
place their resolved ordinals after the range in declaration order. -/
def mixedGroups (count before width : Nat) (front back : List Slot) : List (List Nat) :=
  fixedGroups front ++ [List.range' before width] ++
    back.reverse.map fun slot => [count - slot.ordinal.val]

/-- The groups account for the authorized slots in order. Every slot in
the ledger can be found at an exact group and member position. -/
structure Covers (count : Nat) (groups : List (List Nat)) : Prop where
  flatten : groups.flatten = List.range count
  atSlot : ∀ k < count, ∃ (g j : Nat) (slots : List Nat), groups[g]? = some slots ∧ slots[j]? = some k

inductive Checked : Nat → List (List Nat) → Prop where
  | exact : Outputs.covers count slots → Checked count (fixedGroups slots)
  | ranged : Mixed.positions before after front back false →
      count = before + width + after → Checked count (mixedGroups count before width front back)

def Sound : Prop :=
  ∀ {count groups}, Checked count groups → Covers count groups

end SlotPartition
