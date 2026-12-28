import Semantics

open Aeneas Aeneas.Std Aeneas.Std.WP Validator.bus

namespace Bus

private theorem sameBytes (a b : Slice U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b ⦃ yes => yes = true ↔ a = b ⦄ := by
  apply core.slice.cmp.PartialEqSlice.eq_homo_spec
  intro x y
  simp [spec_ok]

private theorem shape (header : Slice U8) (width : U32) (literal : Slice U8)
    (active first : Bool) (start stop : I64) :
    frame header width literal active first start stop ⦃ yes => yes = true →
      active = true ∧ first = true ∧ start.val = 0 ∧
      stop.val.toNat = header.val.length + width.val ∧ literal = header ⦄ := by
  unfold frame
  split <;> simp [spec_ok]
  split <;> try simp [spec_ok]
  split <;> try simp [spec_ok]
  split <;> try simp [spec_ok]
  apply spec_bind (UScalar.hcast_inBounds_spec .I64 header.len (by scalar_tac))
  intro len hs
  apply spec_bind (UScalar.hcast_inBounds_spec .I64 width (by scalar_tac))
  intro n hn
  apply spec_bind (I64.add_spec (by scalar_tac) (by scalar_tac))
  intro total ht
  split
  · apply spec_mono (sameBytes header literal)
    intro _ exactEq yes
    have hh : len.val = (header.val.length : Int) := hs
    exact ⟨by assumption, by assumption, by subst start; rfl, by subst stop; omega, (exactEq.mp yes).symm⟩
  · simp [spec_ok]

/-- Read the arrows as "if the checker accepts and the spend succeeds,
then the first push has the declared header and exactly the right width".
In particular, a non-serving entry can only carry an empty bus. -/
theorem sound (script bus : List U8) (header : Slice U8) (width : U32)
    (literal : Slice U8) (active first : Bool) (start stop : I64) :
    frame header width literal active first start stop ⦃ yes => yes = true →
      runs script bus literal active first start stop → framed script bus header width ⦄ := by
  apply spec_mono (shape header width literal active first start stop)
  intro _ facts yes execution
  obtain ⟨ha, hf, hz, length, rfl⟩ := facts yes
  obtain ⟨fits, matched⟩ := execution ha hf hz
  have size := congrArg List.length matched
  rw [List.length_take, min_eq_left fits, List.length_append] at size
  refine ⟨by omega, script.drop stop.val.toNat, ?_⟩
  rw [← matched, List.take_append_drop]

/-- If the selector check accepts the generated Sil, every successful run
uses the source method's full ID. The schema codec supplies the ID itself. -/
theorem selectorSound (bus : List U8) (method literal : Slice U8)
    (first : Bool) (start stop : I64) :
    selector method literal first start stop ⦃ yes => yes = true →
      stop.val = 32 ∧ (selectorRuns bus literal first start stop → selected bus method) ⦄ := by
  unfold selector
  split <;> simp [spec_ok]
  split <;> try simp [spec_ok]
  split <;> try simp [spec_ok]
  split <;> try simp [spec_ok]
  apply spec_mono (sameBytes method literal)
  intro _ equal yes
  refine ⟨by subst stop; rfl, ?_⟩
  intro execution
  have length : method.val.length = 32 := by
    change method.len.val = 32
    scalar_tac
  have matched := execution (by assumption) (by subst start; rfl)
  refine ⟨length, bus.drop stop.val.toNat, ?_⟩
  rw [equal.mp yes, ← matched, List.take_append_drop]

end Bus
