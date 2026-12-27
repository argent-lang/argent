import Outputs

open Aeneas Aeneas.Std Aeneas.Std.WP Validator.mixed
open Validator.outputs (Slot)

namespace Mixed

/-- The two scans establish singleton positions for every possible width
of the range. This claim leaves the loop over the range itself separate. -/
theorem sound (before after : Usize) (front back : Slice Slot) (leader : Bool) :
    ordered before after front back leader ⦃ yes => yes = true →
      positions before.val after.val front.val back.val leader ⦄ := by
  unfold ordered
  apply spec_bind (Outputs.orderedAtSound before front leader)
  intro ok first
  cases ok
  · simp [spec_ok]
  apply spec_mono (Outputs.orderedAtSound after back true)
  intro _ last accepted
  obtain ⟨frontSize, forward⟩ := first rfl
  obtain ⟨backSize, reverse⟩ := last accepted
  refine ⟨frontSize, backSize, forward, ?_⟩
  intro n j hj
  obtain ⟨active, distance⟩ := reverse j hj
  simp at distance
  dsimp only
  exact ⟨active, by omega, by omega, by omega⟩

end Mixed
