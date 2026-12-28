import Validator

open Aeneas Aeneas.Std Validator

namespace MixedSlots

/-- The mixed checker verifies every declared singleton other than the range.
A prefix slot carries its literal ordinal, with room for a reserved leader
when requested. A suffix slot carries its distance from the end. -/
def Sound : Prop :=
  ∀ {R : Type*} {readerApi : check.mixed.ReadSlot R} {reader : R}
    {handles range : Usize} {reserveLeader : Bool},
    check.mixed.check readerApi handles range reserveLeader reader = .ok true →
    ∀ j : Usize, j.val < handles.val → j ≠ range →
      ∃ slot, readerApi.slot reader j (decide (range.val < j.val)) = .ok (some slot) ∧
        slot.active = true ∧
        slot.ordinal.val = if range.val < j.val then handles.val - j.val
          else j.val + (if reserveLeader then 1 else 0)

end MixedSlots
