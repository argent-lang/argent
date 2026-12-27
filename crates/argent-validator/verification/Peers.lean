import Outputs

open Aeneas Aeneas.Std Aeneas.Std.WP Validator.peers
open Validator.outputs (Slot Guard)

namespace Peers

/-- If the extracted checker accepts, all declared peer bindings select their
proper slots. Group size, leader position and actor identity are separate checks. -/
theorem orderedSound (declared : Usize) (bound : Bool) (peers : Slice Slot) :
    ordered declared bound peers ⦃ yes => yes = true → selects declared.val bound peers.val ⦄ := by
  cases bound
  · simp [ordered, spec_ok]
  · simpa [ordered, selects] using Outputs.orderedAtSound declared peers true

/-- The guard here uses OpCovInputCount on the covenant local. The arithmetic
is identical to an output range, so we reuse the guard semantics and proof.
The claim covers cardinality, leaving the loop that reads the peers separate. -/
theorem rangedSound (bound : Bool) (handles lo hi : I64) (guard : Guard) (total : Nat) :
    ranged bound handles lo hi guard ⦃ yes => yes = true → bound = true ∧
      (Outputs.passes total guard → groupSize handles lo hi total) ⦄ := by
  cases bound
  · simp [ranged, spec_ok]
  simp [ranged]
  split
  · apply spec_mono (Outputs.sound (.Range handles lo hi) guard total)
    intro _ sound accepted passes
    obtain ⟨_, _, n, lower, upper, count⟩ := sound accepted passes
    exact ⟨n, lower, upper, by omega⟩
  · simp [spec_ok]

end Peers
