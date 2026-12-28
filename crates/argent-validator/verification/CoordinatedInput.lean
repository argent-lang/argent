import CoordinatedInputSpec
import OwnershipTrace
import LedgerProjection

open Aeneas Aeneas.Std Validator
open LedgerProjection

namespace CoordinatedInput

/-- Count the active input's outputs in the projection using only its
spent outpoint. Unrelated payments do not enter either count. -/
private theorem tally (tx : Transaction) (input : Nat) :
    (owners tx).count input = ((project tx).authorized input).length := by
  unfold owners Lineage.Tx.authorized
  induction (project tx).outputs with
  | nil => rfl
  | cons head rest ih =>
    by_cases same : head.owner = input <;> simp [same, ih]

theorem sound : Sound := by
  intro b t entries resolved k d tx live covenant readers origin valid world together laws empty run
  obtain ⟨body, retained, guard⟩ := origin.gate.rule5
  rw [readers.program] at retained guard
  cases Result.ok_injective (retained.symm.trans origin.checked.retained)
  have observed : OwnershipTrace.Laws b.api.SourceInst.SilInst b.reader (PathRun.view k)
      d.call.runtime d.call.domain (owners tx) d.effects.world.input.outpoint d.effects.world.active covenant := by
    unfold OwnershipTrace.Laws
    rw [tally, ((LedgerProjection.sound valid).2 world).1]
    simpa [owners] using laws
  have exclusive := OwnershipTrace.onlyLeader together guard observed empty run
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
