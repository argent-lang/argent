import Outputs

open Aeneas Aeneas.Std Aeneas.Std.WP Validator.peers
open Validator.outputs (Slot Guard)

namespace Peers

/-!
## Rule 3, fixed consumed-input selection

The leader occupies position zero in its covenant's input group. For example,
`consumes { a: A, b: B }` must select positions 1 and 2, even when unrelated
inputs occur between those peers in the transaction.

The adapter projects a stable covenant binding and the peer lookups in source
order. `bound` says that the binding came from the executing input. For peers,
`active` says that the lookup uses that binding. `ordinal` is its integer slot.
-/

-- Read ∧ as “and” and ∀ as “for every”. The check must cover exactly the
-- declared number of peers, using the active covenant and skipping slot zero.
def selects (declared : Nat) (bound : Bool) (peers : List Slot) : Prop :=
  bound = true ∧ peers.length = declared ∧
  ∀ (j : Nat) (_ : j < peers.length), peers[j].active = true ∧ peers[j].ordinal.val = j + 1

/-- If the extracted checker accepts, all declared peer bindings select their
proper slots. Group size, leader position and actor identity are separate checks. -/
theorem orderedSound (declared : Usize) (bound : Bool) (peers : Slice Slot) :
    ordered declared bound peers ⦃ yes => yes = true → selects declared.val bound peers.val ⦄ := by
  cases bound
  · simp [ordered, spec_ok]
  · simpa [ordered, selects] using Outputs.orderedAtSound declared peers true

/-!
## Rule 3, one range of consumed peers

`handles` counts all declared consumes handles. Exactly one is a range. Read
`∃ n` as “there is a length n”. A valid group consists of one leader,
one peer per singleton handle and n more peers within the declared bounds.
-/

def groupSize (handles lo hi : I64) (total : Nat) : Prop :=
  ∃ n : Nat, lo.val ≤ n ∧ (n : Int) ≤ hi.val ∧ total = 1 + (handles.val.toNat - 1) + n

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
