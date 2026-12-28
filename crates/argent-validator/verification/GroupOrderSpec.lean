import SlotPartitionSpec

namespace GroupOrder

/-- Checked output groups together with the declaration length and the
range position. An all-singleton declaration uses its length as the
range position. -/
inductive Matches (count length range : Nat) : List (List Nat) → Prop where
  | fixed : Outputs.covers count slots → range = length → length = count →
      Matches count length range (SlotPartition.fixedGroups slots)
  | mixed : Mixed.positions range after front back false →
      count = range + width + after → length = range + 1 + after →
      Matches count length range (SlotPartition.mixedGroups count range width front back)

def Sound : Prop :=
  ∀ {count length range : Nat} {groups : List (List Nat)}, Matches count length range groups →
    SlotPartition.Checked count groups ∧ groups.length = length ∧
    (∀ g < length, groups[g]? =
      some (if g < range then [g]
        else if g = range then List.range' range (count - (length - 1))
        else [count - (length - g)])) ∧
    (range < length → length - 1 ≤ count)

end GroupOrder
