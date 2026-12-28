import PeerPartitionSpec

open Aeneas Aeneas.Std

namespace PeerPartition

private theorem member_iff {r n j q : Nat} :
    Member r n j q ↔
      (j < r ∧ q = j + 1) ∨
      (j = r ∧ r < q ∧ q ≤ r + n) ∨
      (r < j ∧ q = j + n) := by
  unfold Member RangeSides.slot
  split
  · omega
  · split <;> omega

private theorem unique {r n j k q : Nat}
    (left : Member r n j q) (right : Member r n k q) : j = k := by
  rcases member_iff.mp left with left | left | left <;>
    rcases member_iff.mp right with right | right | right <;> omega

/-- A slot assigned to a valid declaration is a non-leader slot in the group. -/
theorem inBounds {count r n j q : Nat} (rangeAt : r < count) (inputAt : j < count)
    (member : Member r n j q) : 0 < q ∧ q < count + n := by
  rcases member_iff.mp member with before | within | after <;> omega

theorem sound : Sound := by
  intro I xs r n q rangeAt nonLeader inGroup
  -- Invert the three slot intervals before converting the ordinal back to Usize.
  obtain ⟨ordinal, inside, member⟩ :
      ∃ j, j < xs.val.length ∧ Member r.val n j q := by
    by_cases before : q ≤ r.val
    · refine ⟨q - 1, by omega, member_iff.mpr (.inl ⟨?_, ?_⟩)⟩ <;> omega
    by_cases within : q ≤ r.val + n
    · exact ⟨r.val, rangeAt, member_iff.mpr (.inr (.inl ⟨rfl, by omega, within⟩))⟩
    refine ⟨q - n, by omega, member_iff.mpr (.inr (.inr ⟨?_, ?_⟩))⟩ <;> omega
  have fits : ordinal < 2^UScalarTy.Usize.numBits := by scalar_tac
  let j := Usize.ofNatCore ordinal fits
  have value : j.val = ordinal := Usize.ofNatCore_val_eq fits
  refine ⟨j, xs.val[ordinal]'inside, ?_, ?_, ?_⟩
  · rw [value, getElem?_pos xs.val ordinal inside]
  · rwa [value]
  · intro k belongs
    exact UScalar.eq_of_val_eq ((unique belongs member).trans value.symm)

end PeerPartition
