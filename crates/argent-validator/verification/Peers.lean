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

/-- The Rust check compares the generated offset minus one with the
number of preceding peers. Positivity makes the subtraction safe. The
loop then visits precisely the expected interval for every legal count. -/
theorem traversalSound (before maximum : I64) (code : Traversal) :
    traverses before maximum code ⦃ yes => yes = true → traversal before maximum code ⦄ := by
  simp [traverses]
  split_ifs <;> try simp [spec_ok]
  rename_i start limit positive
  apply spec_bind (I64.sub_spec (by scalar_tac) (by scalar_tac))
  intro computed value
  simp only [spec_ok, decide_eq_true_eq]
  rintro rfl
  simp at value
  unfold traversal
  have zero : code.start.val = 0 := by simp [start]
  rw [zero, limit]
  refine ⟨rfl, rfl, ?_⟩
  intro n admissible slot
  dsimp
  split
  -- The unique iteration for any in-bounds slot is its distance from the first slot.
  · exact ⟨slot - code.offset.val, by omega, fun _ _ => by omega⟩
  · rintro ⟨i, hit⟩
    omega

end Peers
