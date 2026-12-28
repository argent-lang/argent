import PhysicalSpanSpec

open Lineage (Actor Bytes Plan)

namespace PhysicalSpan

theorem packedWidth {fields : List Field} {payloads : List Bytes} {bytes : Bytes}
    (packed : Packed fields payloads bytes) : bytes.length = width fields := by
  induction packed with
  | nil => rfl
  | cons size _ _ ih =>
    simp only [List.length_append, width, List.map_cons, List.sum_cons, fieldWidth]
    rw [size, ih]
    unfold width
    omega

theorem splitPacked {fields : List Field} {payloads : List Bytes} {bytes : Bytes}
    (packed : Packed fields payloads bytes) : split fields bytes = some payloads := by
  induction packed with
  | nil => rfl
  | @cons rest payloads tail field payload size room _ ih =>
    have suffix : ((pushHeader field.packed_len.val) ++ (payload ++ tail)).drop (fieldWidth field) =
        tail := by
      rw [← List.append_assoc]
      apply List.drop_left'
      simp [fieldWidth, size]
    have justPayload : (payload ++ tail).take field.packed_len.val = payload := List.take_left' size
    simp only [split, List.take_left, List.drop_left, justPayload, size, room, true_and, ite_true,
      suffix, ih, Option.map_some]

/-- The decoder recovers precisely the generated payloads from a
well-formed physical encoding. -/
theorem decodePacked {fields : List Field} {payloads : List Bytes} {bytes : Bytes}
    (packed : Packed fields payloads bytes) :
    decode fields bytes = some (routingFields fields payloads) := by
  simp only [decode, splitPacked packed, Option.map_some]

/-- In a packed span, a position has a routing value exactly when its
physical field exists and is generated. -/
theorem routingPresence {fields : List Field} {payloads : List Bytes} {bytes : Bytes}
    (packed : Packed fields payloads bytes) (i : Nat) :
    (routingFields fields payloads i).isSome = ((fields[i]?).map generated).getD false := by
  have length : payloads.length = fields.length := by
    induction packed with
    | nil => rfl
    | cons _ _ _ ih => simp [ih]
  cases found : fields[i]? with
  | none => simp [routingFields, found]
  | some field =>
    have inside : i < payloads.length := length.symm ▸ (List.getElem?_eq_some_iff.mp found).1
    cases isGenerated : generated field <;>
      simp [routingFields, found, isGenerated, List.getElem?_eq_getElem inside]

theorem withLayoutModels {p : Plan} {fields : Actor → List Field} {actor : Actor}
    (roles : ∀ i role, p.role actor i = some role →
      ∃ field, (fields actor)[i]? = some field ∧ generated field = true) :
    Models (withLayout p fields) actor (fields actor) :=
  ⟨rfl, rfl, roles⟩

private theorem readback {h env recipes fields payloads}
    (reads : Readbacks h env recipes fields payloads) :
    routingFields fields payloads = Lineage.evaluateFields h env recipes := by
  funext i
  by_cases hasField : ∃ field, fields[i]? = some field ∧ generated field = true
  · obtain ⟨field, found, routing⟩ := hasField
    obtain ⟨payload, atIndex, evaluated⟩ := reads.generated i found routing
    simpa [routingFields, found, routing, atIndex] using evaluated.symm
  · have noRecipe : recipes i = none := by
      cases read : recipes i with
      | none => rfl
      | some recipe => exact (hasField (reads.domain i read)).elim
    cases found : fields[i]? with
    | none => simp [routingFields, found, Lineage.evaluateFields, noRecipe]
    | some field =>
      have storage : ¬generated field = true := fun routing => hasField ⟨field, found, routing⟩
      simp [routingFields, found, storage, Lineage.evaluateFields, noRecipe]

theorem sound : Sound := by
  intro V codec h p owner target env recipes state fields models encode bytes encoded actor chosen
  obtain ⟨spanWidth, decoder, roles⟩ := models actor chosen
  obtain ⟨payloads, packed, reads⟩ := encode bytes encoded actor chosen
  refine ⟨(packedWidth packed).trans spanWidth.symm, ?_, ?_⟩
  · rw [decoder, decodePacked packed, readback reads]
  · intro i role assigned
    obtain ⟨field, atIndex, routing⟩ := roles i role assigned
    obtain ⟨value, _, evaluated⟩ := reads.generated i atIndex routing
    exact ⟨value, evaluated⟩

end PhysicalSpan
