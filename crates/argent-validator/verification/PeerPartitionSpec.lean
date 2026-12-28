import RangeSidesSpec

open Aeneas Aeneas.Std

namespace PeerPartition

/-- Declaration j accounts for peer slot q. The range occupies
slots r+1 through r+n, and each singleton occupies one slot. -/
def Member (r n j q : Nat) : Prop :=
  if j = r then r < q ∧ q ≤ r + n else q = RangeSides.slot r n j

/-- Every non-leader slot has exactly one owning input declaration. -/
def Sound : Prop :=
  ∀ {I : Type} {xs : Slice I} {r : Usize} {n q : Nat},
    r.val < xs.val.length → 0 < q → q < xs.val.length + n →
    ∃ (j : Usize) (input : I), xs.val[j.val]? = some input ∧ Member r.val n j.val q ∧
      (∀ k : Usize, Member r.val n k.val q → k = j)

end PeerPartition
