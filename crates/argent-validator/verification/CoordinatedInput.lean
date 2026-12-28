import CoordinatedInputSpec
import OwnershipTrace

open Aeneas Aeneas.Std Validator
open LedgerProjection

namespace CoordinatedInput

theorem sound : Sound := by
  intro b t entries resolved k d tx live covenant readers origin valid world together laws run
  obtain ⟨body, retained, guard⟩ := origin.gate.rule5
  rw [readers.program] at retained guard
  cases Result.ok_injective (retained.symm.trans origin.checked.retained)
  have exclusive := OwnershipTrace.onlyLeader together guard laws run
  intro out present i coin auth spent
  have projected : (⟨coin.outpoint, out.coin⟩ : Lineage.Continuation) ∈ (project tx).outputs :=
    List.mem_filterMap.mpr ⟨out, present, by simp [continuation, auth, spent]⟩
  have owner : coin.outpoint ∈ owners tx :=
    List.mem_map.mpr ⟨_, projected, rfl⟩
  apply valid.unique spent world.active
  by_contra different
  have nonzero := List.count_pos_iff.mpr owner
  exact (Nat.ne_of_gt nonzero) (exclusive coin.outpoint different)

end CoordinatedInput
