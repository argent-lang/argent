import Outputs

open Aeneas Aeneas.Std Aeneas.Std.WP Validator.peers
open Validator.outputs (Slot)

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

end Peers
