import StorageOpeningSpec
import InputOpening
import PhysicalRead
import PhysicalSpan

open Lineage (Binding CoinOK Compatible)
open PhysicalSpan (Field)

namespace StorageOpening

theorem sound : Sound := by
  intro h p seen coin actor layout env script binding compatible valid read model
  obtain ⟨decoded, active, context⟩ := InputOpening.sound binding compatible valid read
  have parsed := decoded
  rw [model.decoder, PhysicalSpan.decode] at parsed
  refine ⟨⟨decoded, ?_⟩, active, context⟩
  cases found : PhysicalSpan.split layout (InputOpening.payload p actor script) with
  | none => simp [found] at parsed
  | some chunks =>
    have routing : PhysicalSpan.routingFields layout chunks = env.fields :=
      Option.some.inj (by simpa only [found, Option.map_some] using parsed)
    refine ⟨chunks, rfl, routing, ?_⟩
    intro i field id row stored
    have bound : PhysicalRead.offset layout i field + field.packed_len.val ≤ p.width actor := by
      rw [model.width]
      exact PhysicalRead.offsetFits row
    have slice :
        ((InputOpening.payload p actor script).drop (PhysicalRead.offset layout i field)).take
          field.packed_len.val = bytesAt p actor layout script i field := by
      unfold InputOpening.payload bytesAt
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
    have size : (bytesAt p actor layout script i field).length = field.packed_len.val := by
      rw [← slice, List.length_take, List.length_drop, (InputOpening.assemble read).1,
        Nat.min_eq_left (by omega)]
    have chunk := PhysicalRead.splitAt found row
    rw [slice] at chunk
    refine ⟨chunk, size, bound, ?_⟩
    simp [← routing, PhysicalSpan.routingFields, PhysicalSpan.generated, row, stored]

theorem committed : Committed := by
  intro h p seen actor layout env script state chunks binding member observed model opened packed lock
    i field id payload row stored value
  have size := (PhysicalSpan.packedWidth packed).trans model.width.symm
  have original := binding.opensLock actor member state script size observed lock
  have bytes : InputOpening.payload p actor script = state := by
    rw [original, InputOpening.payload, Lineage.Frame.redeem, List.append_assoc,
      List.drop_left, ← size, List.take_left]
  obtain ⟨_, _, parsed, _, fields⟩ := opened
  rw [bytes] at parsed
  have same := Option.some.inj (parsed.symm.trans (PhysicalSpan.splitPacked packed))
  subst chunks
  exact Option.some.inj ((fields row stored).1.symm.trans value)

end StorageOpening
