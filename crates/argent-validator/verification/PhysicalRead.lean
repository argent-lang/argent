import PhysicalReadSpec
import InputOpeningSpec

open Lineage (Actor Bytes Env Fields Plan)
open PhysicalSpan (Field decode fieldWidth pushHeader routingFields split width)

namespace PhysicalRead

/-- A successful split exposes exactly the substring at every field's
physical position, independently of which fields are generated. -/
theorem splitAt {layout : List Field} {state : Bytes} {chunks : List Bytes}
    {i : Nat} {field : Field} (parsed : split layout state = some chunks)
    (atField : layout[i]? = some field) :
    chunks[i]? = some ((state.drop (offset layout i field)).take field.packed_len.val) := by
  induction layout generalizing state chunks i with
  | nil => simp at atField
  | cons head rest ih =>
    simp only [split] at parsed
    split at parsed
    · cases tail : split rest (state.drop (fieldWidth head)) with
      | none => simp [tail] at parsed
      | some payloads =>
        have same : (state.drop (pushHeader head.packed_len.val).length).take
            head.packed_len.val :: payloads = chunks := by
          exact Option.some.inj (by simpa only [tail, Option.map_some] using parsed)
        subst chunks
        cases i with
        | zero =>
          have sameField : head = field := Option.some.inj (by simpa using atField)
          subst field
          simp [offset, width]
        | succ i =>
          have tailAt : rest[i]? = some field := by simpa using atField
          rw [List.getElem?_cons_succ, ih tail tailAt, List.drop_drop]
          simp [offset, width, Nat.add_assoc]
    · simp at parsed

theorem sound : Sound := by
  intro layout state actual decoded
  unfold decode at decoded
  cases parsed : split layout state with
  | none => simp [parsed] at decoded
  | some chunks =>
    have same : routingFields layout chunks = actual :=
      Option.some.inj (by simpa only [parsed, Option.map_some] using decoded)
    rw [← same]
    funext i
    cases atField : layout[i]? with
    | none => simp [fields, routingFields, atField]
    | some field =>
      by_cases routing : PhysicalSpan.generated field = true
      · simp [fields, routingFields, atField, routing, splitAt parsed atField]
      · simp [fields, routingFields, atField, routing]

private theorem offsetFits {layout : List Field} {i : Nat} {field : Field}
    (atField : layout[i]? = some field) :
    offset layout i field + field.packed_len.val ≤ width layout := by
  induction layout generalizing i with
  | nil => simp at atField
  | cons head rest ih =>
    cases i with
    | zero =>
      have same : head = field := Option.some.inj (by simpa using atField)
      subst field
      simp only [offset, List.take_zero, width, List.map_nil, List.sum_nil, Nat.zero_add,
        List.map_cons, List.sum_cons, fieldWidth]
      omega
    | succ i =>
      have fit := ih (by simpa using atField)
      simp only [offset, List.take_succ_cons, width, List.map_cons, List.sum_cons] at fit ⊢
      omega

private theorem fieldsTake (layout : List Field) (state : Bytes) :
    fields layout (state.take (width layout)) = fields layout state := by
  funext i
  cases atField : layout[i]? with
  | none => simp [fields, atField]
  | some field =>
    have fit := offsetFits atField
    have same : (((state.take (width layout)).drop (offset layout i field)).take
        field.packed_len.val) = (state.drop (offset layout i field)).take field.packed_len.val := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    simp [fields, atField, same]

/-- The field-read premise for an input opening follows from the actual
interpreter reading the generated fields by their physical offsets. -/
theorem openingFields {p : Plan} {actor : Actor} {layout : List Field} {script : Bytes} {env : Env}
    (model : PhysicalSpan.Models p actor layout)
    (read : env.fields = scriptFields p actor layout script) :
    ∀ actual, p.decode actor (InputOpening.payload p actor script) = some actual →
      env.fields = actual := by
  intro actual decoded
  rw [model.decoder] at decoded
  have agrees := sound decoded
  unfold InputOpening.payload at agrees
  rw [model.width, fieldsTake] at agrees
  exact read.trans agrees

end PhysicalRead
