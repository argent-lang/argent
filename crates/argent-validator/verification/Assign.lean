import AssignSpec
import ReaderProof
import LineageSpec

open Aeneas Aeneas.Std Validator ReaderProof
open Validator.check.transport

namespace Assign

private theorem sameName {left right : Name}
    (h : check.transport.same left.deref right.deref = .ok true) : left.val = right.val := by
  have compared : left.deref = right.deref :=
    byteEq _ _ (by simpa only [check.transport.same] using h)
  simpa [alloc.vec.Vec.deref] using congrArg Slice.val compared

private theorem guard {flag : Bool} {next : Result Bool}
    (h : (if flag then next else .ok false) = .ok true) :
    flag = true ∧ next = .ok true := by
  cases flag <;> simp_all

/-- Successful assignment selects the operation for the target's exact role.
Every provider premise is about the operand used by that operation. -/
theorem assigned_sound {app : App} {entry : Entry} {input : Actor} {field : PhysicalField}
    {value : check.transition.FieldValue}
    (h : check.transport.assigned app entry input field value = .ok true) :
    Assigned app entry input field value := by
  unfold check.transport.assigned at h
  cases role : field.role with
  | Storage => exact .storage role
  | Template actor =>
    rw [role] at h
    cases value <;> try solve | simp at h
    case Generated binding =>
      obtain ⟨_, compared, h⟩ := bindOk h
      obtain ⟨rfl, provided⟩ := guard h
      exact .template role (sameName compared) provided
  | Table owner family actors =>
    rw [role] at h
    obtain ⟨result, selected, h⟩ := bindOk h
    cases result with
    | none => simp at h
    | some expected =>
      obtain ⟨_, compared, h⟩ := bindOk h
      obtain ⟨rfl, h⟩ := guard h
      obtain ⟨_, ordered, h⟩ := bindOk h
      obtain ⟨rfl, h⟩ := guard h
      have target : TableTarget app field expected :=
        ⟨⟨owner, family, actors, role, selected, ordered⟩, sameName compared⟩
      cases value <;> try solve | simp at h
      case Generated binding =>
        exact .table target (.read h)
      case TemplateTable ty templates =>
        obtain ⟨_, compared, h⟩ := bindOk h
        obtain ⟨rfl, provided⟩ := guard h
        exact .table target (.assemble (sameName compared) provided)
  | Commitment owner family =>
    rw [role] at h
    obtain ⟨result, selected, h⟩ := bindOk h
    cases result with
    | none => simp at h
    | some expected =>
      obtain ⟨_, compared, h⟩ := bindOk h
      obtain ⟨rfl, h⟩ := guard h
      have target : CommitmentTarget app field expected :=
        ⟨⟨owner, family, role, selected⟩, sameName compared⟩
      cases value <;> try solve | simp at h
      case Generated binding => exact .commitment target (.carry h)
      case DigestTable binding => exact .commitment target (.hashRead h)
      case DigestTemplates templates => exact .commitment target (.hashAssembly h)

/-- The checker for one position establishes the field name, the presence
of an explicit assignment for a routing field, and its typed value form. -/
theorem sound {app : App} {entry : Entry} {input : Actor} {field : PhysicalField}
    {assignment : check.transition.Field} {wrapped : Bool}
    (h : check.transport.establishes_field app entry input field assignment wrapped = .ok true) :
    Established app entry input field assignment wrapped := by
  unfold check.transport.establishes_field at h
  obtain ⟨_, compared, h⟩ := bindOk h
  obtain ⟨rfl, h⟩ := guard h
  have checked : field.role = .Storage ∨ wrapped = true ∧
      check.transport.assigned app entry input field assignment.value = .ok true := by
    cases field with
    | mk label encoding role =>
      cases role
      · exact Or.inl rfl
      all_goals
        simp only [bind_ok, ite_true] at h
        exact Or.inr (guard h)
  rcases checked with storage | ⟨wrapped, assigned⟩
  · exact ⟨sameName compared, fun routing => (routing storage).elim, .storage storage⟩
  · exact ⟨sameName compared, fun _ => wrapped, assigned_sound assigned⟩

section Lineage

/-- An exact length and a checked read at every corresponding slot suffice
to resolve a whole assembly in the family's order. -/
theorem Bindings.ordered_reads {p : Lineage.Plan} {caller : Lineage.Actor}
    {bindings : Bindings} {operands : List Name} {actors : List Lineage.Actor}
    (length : operands.length = actors.length)
    (reads : ∀ (i : Nat) operand actor, operands[i]? = some operand → actors[i]? = some actor →
      ∃ read, bindings.template operand.val = some read ∧ read.Checked p caller actor) :
    ∃ parts, (operands.mapM fun operand => bindings.template operand.val) = some parts ∧
      Lineage.Assembles p caller parts actors := by
  induction operands generalizing actors with
  | nil =>
    cases actors with
    | nil => exact ⟨[], rfl, trivial⟩
    | cons _ _ => simp at length
  | cons operand operands ih =>
    cases actors with
    | nil => simp at length
    | cons actor actors =>
      obtain ⟨first, resolved, checked⟩ := reads 0 operand actor rfl rfl
      obtain ⟨rest, resolvedRest, checkedRest⟩ := ih (by simpa using length)
        (fun i operand actor atOperand atActor => reads (i + 1) operand actor atOperand atActor)
      refine ⟨first :: rest, ?_, ⟨checked, checkedRest⟩⟩
      simp [List.mapM_cons, resolved, resolvedRest]

/-- Given the provider interpretation, the actual assignment operands and
operation yield a checked lineage recipe for the target's resolved role. -/
theorem Assigned.checked_recipe {app : App} {entry : Entry} {input : Actor} {field : PhysicalField}
    {value : check.transition.FieldValue} {p : Lineage.Plan} {caller : Lineage.Actor}
    {familyId : List U8 → List U8 → Lineage.Family} {bindings : Bindings} {role : Lineage.Role}
    (assignment : Assigned app entry input field value)
    (reads : CheckedBindings app entry input p caller familyId bindings)
    (targetRole : lineageRole familyId field.role = some role) :
    ∃ recipe, bindings.recipe value = some recipe ∧ recipe.Checked p caller role := by
  cases assignment with
  | storage storage => simp [lineageRole, storage] at targetRole
  | template fieldRole _ provided =>
    obtain ⟨read, resolved, checked⟩ := reads.template provided
    simp [lineageRole, fieldRole] at targetRole
    subst role
    exact ⟨.template read, by simp [Bindings.recipe, Binding.recipe, resolved], checked⟩
  | table target table =>
    obtain ⟨owner, family, actors, fieldRole, selected, _⟩ := target.selected
    simp [lineageRole, fieldRole] at targetRole
    subst role
    cases table with
    | read provided =>
      obtain ⟨read, resolved, checked⟩ := reads.table selected provided
      exact ⟨.table (.read read), by simp [Bindings.recipe, Binding.recipe, resolved], checked⟩
    | assemble _ provided =>
      obtain ⟨parts, resolved, checked⟩ := reads.assembly selected provided
      exact ⟨.table (.assemble parts), by simp [Bindings.recipe, resolved], checked⟩
  | commitment target commitment =>
    obtain ⟨owner, family, fieldRole, selected⟩ := target.selected
    simp [lineageRole, fieldRole] at targetRole
    subst role
    cases commitment with
    | carry provided =>
      obtain ⟨id, resolved, checked⟩ := reads.commitment selected provided
      exact ⟨.carry id, by simp [Bindings.recipe, Binding.recipe, resolved], checked⟩
    | hashRead provided =>
      obtain ⟨read, resolved, checked⟩ := reads.table selected provided
      exact ⟨.commit (.read read), by simp [Bindings.recipe, Bindings.table, resolved], checked⟩
    | hashAssembly provided =>
      obtain ⟨parts, resolved, checked⟩ := reads.assembly selected provided
      exact ⟨.commit (.assemble parts), by simp [Bindings.recipe, resolved], checked⟩

end Lineage

end Assign
