import StorageOpeningSpec
import InputOpening
import PhysicalRead

open Lineage (Binding CoinOK Compatible)
open PhysicalSpan (Field fieldWidth width)

namespace StorageOpening

private theorem fits {layout : List Field} {i : Nat} {field : Field}
    (row : layout[i]? = some field) :
    PhysicalRead.offset layout i field + field.packed_len.val ≤ width layout := by
  obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp row
  have tail : layout.drop i = field :: layout.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons inside, same]
  unfold PhysicalRead.offset
  conv_rhs => rw [← List.take_append_drop i layout, tail]
  simp only [width, List.map_append, List.map_cons, List.sum_append, List.sum_cons, fieldWidth]
  omega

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
      exact fits row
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

/-- In the singleton counter layout, the first payload occupies the eight
bytes following the single-byte push header. -/
theorem singletonCounter {h p seen coin actor env script} {field : Field} {id}
    (binding : Binding h p seen) (compatible : Compatible p) (valid : CoinOK h p coin)
    (read : InputOpening.Read h p seen coin actor env script)
    (model : PhysicalSpan.Models p actor [field]) (stored : field.id = .Storage id)
    (integer : field.packed_len.val = 8) :
    let bytes := (script.drop ((p.frame actor).pre.length + 1)).take 8
    p.decode actor (InputOpening.payload p actor script) = some env.fields ∧
    ∃ chunks, PhysicalSpan.split [field] (InputOpening.payload p actor script) = some chunks ∧
      chunks[0]? = some bytes ∧ bytes.length = 8 ∧ env.fields 0 = none := by
  obtain ⟨⟨decoded, chunks, split, _, fields⟩, _, _⟩ := sound binding compatible valid read model
  obtain ⟨chunk, size, _, hidden⟩ := fields (i := 0) rfl stored
  have slice : bytesAt p actor [field] script 0 field =
      (script.drop ((p.frame actor).pre.length + 1)).take 8 := by
    simp [bytesAt, PhysicalRead.offset, width, integer, PhysicalSpan.pushHeader]
  rw [slice] at chunk size
  rw [integer] at size
  exact ⟨decoded, chunks, split, chunk, size, hidden⟩

end StorageOpening
