import ChoiceDigestSpec
import RouteChoice

open Aeneas Aeneas.Std Validator

namespace ChoiceDigest

private theorem slot {data chosen : List U8} {j : Int} (nonnegative : 0 ≤ j)
    (within : (j * 32 + 32).toNat ≤ data.length)
    (selected : chosen = (data.drop (j * 32).toNat).take 32) :
    Lineage.slot (convert data) j.toNat = some (convert chosen) := by
  have offset : (j * 32).toNat = j.toNat * 32 := by omega
  have bounded : j.toNat * 32 + 32 ≤ data.length := by omega
  have length : (((convert data).drop (j.toNat * 32)).take 32).length = 32 := by
    simp only [List.length_take, List.length_drop, convert, List.length_map]
    omega
  rw [Lineage.slot, ite_eq_left length, selected, offset]
  simp only [convert, List.map_take, List.map_drop]

/-- The selected runtime bytes are the lineage digest for the same
ordinal, and they are installed at the generated template binding. -/
theorem sound : Sound := by
  intro A Ty S E K V T api a d m dom w ops s ys k st post h env variants table data
    ctx laws distinct selected variantCount incoming read faithful
  obtain ⟨j, observed, chosen, original, found, effect, installed⟩ :=
    RouteChoice.sound ctx laws distinct selected
  have same := faithful observed (Option.some.inj (found.symm.trans incoming))
  subst observed
  obtain ⟨nonnegative, inVariants, within, slice⟩ := effect
  refine ⟨j, chosen, original, ?_, installed⟩
  refine ⟨nonnegative, by omega, convert chosen, rfl, ?_⟩
  rw [read]
  exact slot nonnegative within slice

end ChoiceDigest
