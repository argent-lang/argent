import ReaderProof
import Semantics

open Aeneas Aeneas.Std Aeneas.Std.WP Validator.routes

namespace Routes

/-- The adapter can suggest a slot. It cannot cause two different names
to be accepted at the same ordinal in the same table. -/
theorem actorName {T Name Entry SlotType Role : Type*}
    (api : Validator.check.routes.RouteArtifact T Name Entry SlotType Role)
    (artifact : T) (requested : Slice U8) (i : Usize)
    (accepted : Validator.check.routes.checked_actor_id api artifact requested = .ok (some i)) :
    ∃ names, api.actor_names artifact = .ok names ∧ names.val[i.val]? = some requested := by
  unfold Validator.check.routes.checked_actor_id at accepted
  obtain ⟨index, _, accepted⟩ := ReaderProof.bindOk accepted
  obtain ⟨names, readNames, accepted⟩ := ReaderProof.bindOk accepted
  dsimp only at accepted
  split at accepted
  · obtain ⟨actor, readActor, accepted⟩ := ReaderProof.bindOk accepted
    obtain ⟨eq, compared, accepted⟩ := ReaderProof.bindOk accepted
    cases eq
    · simp at accepted
    · have same := ReaderProof.byteEq _ _ compared
      have pos : index = i := by simpa using accepted
      exact ⟨names, readNames, by simpa [pos, same] using ReaderProof.sliceIndex readActor⟩
  · simp at accepted

-- Scan the remaining enum positions. Every accepted position has both a
-- matching actor and the expected offset. The initial size checks bound
-- indexing, multiplication and addition in the extracted Rust loop.
private theorem scan (variants : Slice Usize) (table : Slice Slot) (bytes : Usize)
    (count : variants.val.length ≤ table.val.length)
    (room : variants.val.length ≤ bytes.val / 32)
    (i : Usize) (n : Nat) (remaining : variants.val.length - i.val = n) :
    selector_fits_loop variants table i ⦃ yes => yes = true →
      ∀ (k : Nat) (hk : k < variants.val.length), i.val ≤ k →
        ∃ slot, table.val[k]? = some slot ∧
          slot.actor = variants.val[k] ∧ slot.offset.val = k * 32 ∧ slot.offset.val + 32 ≤ bytes.val ⦄ := by
  induction n generalizing i with
  | zero =>
    have done : ¬ i < variants.len := by
      change ¬ i.val < variants.val.length
      omega
    rw [selector_fits_loop.eq_1, ite_eq_right done, spec_ok]
    intro _ k hk
    omega
  | succ n ih =>
    have hi : i.val < variants.val.length := by omega
    have hit : i.val < table.val.length := by omega
    have max : bytes.val ≤ Usize.max := by scalar_tac
    rw [selector_fits_loop.eq_1, ite_eq_left (show i < variants.len from hi)]
    apply spec_bind (Slice.index_usize_spec table i hit)
    intro slot hs
    apply spec_bind (Slice.index_usize_spec variants i hi)
    intro actor ha
    split
    · simp [spec_ok]
    rename_i same
    subst actor
    have equal : slot.actor = variants.val[i.val] := by simpa only [bne_iff_ne, not_not] using same
    apply spec_bind (Usize.mul_spec (by simp; omega))
    intro offset hm
    simp at hm
    split
    · simp [spec_ok]
    rename_i aligned
    have pos : slot.offset.val = offset.val := by simpa using aligned
    apply spec_bind (Usize.add_spec (by simp; omega))
    intro next hn
    simp at hn
    apply spec_mono (ih next (by omega))
    intro _ rest yes k hk le
    by_cases eq : i.val = k
    · subst k
      exact ⟨slot, by rw [List.getElem?_eq_getElem hit, hs], equal, by omega, by omega⟩
    · exact rest yes k hk (by omega)

/-- If the extracted Rust checker accepts, every legal enum value points to
the actor declared at that position, in bounds. The bracketed text is a
postcondition on the returned Boolean. -/
theorem sound (variants : Slice Usize) (table : Slice Slot) (bytes : Usize) :
    selector_fits variants table bytes ⦃ yes => yes = true → Prefix variants table bytes ⦄ := by
  simp [selector_fits]
  split
  · simp [spec_ok]
  rename_i minimum
  split
  · simp [spec_ok]
  rename_i count
  apply spec_bind (Usize.div_spec bytes (by simp))
  intro capacity limit
  simp at limit
  split
  · simp [spec_ok]
  rename_i room
  have fit : variants.val.length ≤ bytes.val / 32 := by
    change ¬ variants.val.length > capacity.val at room
    omega
  apply spec_mono (scan variants table bytes (by omega) fit 0#usize _ rfl)
  intro _ post yes
  exact ⟨by omega, fun i hi => post yes i hi (Nat.zero_le i)⟩

/-- Compose the actual selector constants with the prefix property already
established by the table checker. -/
private theorem accessSound (variants : Slice Usize) (table : Slice Slot) (bytes : Usize) (code : Access) :
    slot_access code variants.len
      ⦃ yes => yes = true → Prefix variants table bytes → Selects variants table bytes code ⦄ := by
  unfold slot_access
  split <;> try simp [spec_ok]
  split <;> try simp [spec_ok]
  split <;> try simp [spec_ok]
  split <;> simp [spec_ok]
  rename_i lower upper start finish
  intro width layout
  constructor
  · simp [lower, upper]
  · intro i hi
    obtain ⟨slot, present, actor, offset, bound⟩ := layout.2 i hi
    exact ⟨slot, present, actor, by simp [start, offset], by simp [finish, width, offset], bound⟩

/-- Read each parenthesized premise as "the extracted Rust function returned
true". Together the two successes establish the selector property. -/
theorem selected (variants : Slice Usize) (table : Slice Slot) (bytes : Usize) (code : Access)
    (bounds : slot_access code variants.len = .ok true)
    (layout : selector_fits variants table bytes = .ok true) :
    Selects variants table bytes code := by
  have access := accessSound variants table bytes code
  have fit := sound variants table bytes
  rw [bounds, spec_ok] at access
  rw [layout, spec_ok] at fit
  exact access rfl (fit rfl)

end Routes
