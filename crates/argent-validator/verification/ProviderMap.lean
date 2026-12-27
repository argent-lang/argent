import Assign
import ProviderMapSpec
import Providers

open Aeneas Aeneas.Std Validator
open Validator.check.transport

namespace ProviderMap

@[local simp] private theorem derefVal (v : alloc.vec.Vec α) : v.deref.val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem selected_family {app : App} {owner label : Assign.Name} {family : Assign.Family}
    (selected : Assign.SelectsFamily app owner label family) :
    DeclaredFamily app family ∧ owner.val = app.name.val ∧ label.val = family.id.val := by
  obtain ⟨ownerName, i, first⟩ := Providers.family_sound selected
  have familyName : family.id.val = label.val := by simpa using first.2.1
  refine ⟨⟨i, first.1, rfl, ?_⟩, by simpa using ownerName, familyName.symm⟩
  intro j before other atOther same
  exact first.2.2 j before other atOther (by simpa [same] using familyName)

variable {app : App} {entry : Entry} {input : Actor} {p : Lineage.Plan}
  {caller : Lineage.Actor} {familyId : List U8 → List U8 → Lineage.Family} {lookup : Lookup}

private theorem physical_source (layout : CallerLayout app entry input p caller familyId)
    (retained : Faithful app entry input lookup) {key : Slice U8} {i : Nat} {role : Role}
    (located : Providers.PhysicalAt input key i role) (routing : role ≠ .Storage) :
    ∃ field, input.fields.val[i]? = some field ∧ lookup key.val = some (.field i) ∧
      field.role = role ∧ p.role caller i = Assign.lineageRole familyId role := by
  obtain ⟨field, first, fieldRole⟩ := located
  exact ⟨field, first.1, retained.physical first (fieldRole.symm ▸ routing), fieldRole,
    (layout.role first.1).trans (congrArg (Assign.lineageRole familyId) fieldRole)⟩

/-- The exact first commitment field is also the field reached from its
retained identifier, and has the caller's resolved commitment role. -/
theorem commitment_read (layout : CallerLayout app entry input p caller familyId)
    (retained : Faithful app entry input lookup) {family : Assign.Family} {key : Slice U8} {i : Nat}
    (checked : Providers.CommitmentAt app input family key i) :
    bindings input lookup key.val = some (.commitment i) ∧
      p.role caller i = some (.commitment (familyId app.name.val family.id.val)) := by
  obtain ⟨field, row, named, role, planRole⟩ :=
    physical_source layout retained checked.2 (by simp)
  exact ⟨by simp [bindings, named, row, role, physicalBinding], planRole⟩

/-- Both the table operand and the source of a slice resolve through the
same declaration. An opening uses its exact guard commitment and witness
parameter, with width measured against the plan's resolved slots. -/
theorem table_read (layout : CallerLayout app entry input p caller familyId)
    (source : SourceResolution app p familyId) (retained : Faithful app entry input lookup)
    {family : Assign.Family} {key : Slice U8} {provided : Providers.TableRead}
    (declared : DeclaredFamily app family)
    (checked : provided.Checked app entry input family key) :
    ∃ read, table input lookup key.val = some read ∧
      bindings input lookup key.val = some (.table read) ∧
      read.Checked p caller (familyId app.name.val family.id.val) := by
  cases provided with
  | field i =>
    obtain ⟨_, _, located, _⟩ := checked
    obtain ⟨_, row, named, role, planRole⟩ := physical_source layout retained located (by simp)
    exact ⟨.field i, by simp [table, named, row, role],
      by simp [bindings, named, row, role, physicalBinding], planRole⟩
  | opening i j width =>
    obtain ⟨keyEq, absent, row, first, rowWidth, widthEq, commitment⟩ := checked
    have noField : Providers.NoPhysical input family.table.name.deref := by
      intro pos field atField
      simpa only [derefVal, keyEq] using absent pos field atField
    have named := retained.opening declared first noField
    obtain ⟨_, atCommitment, commitmentName, role, planRole⟩ :=
      physical_source layout retained commitment.2 (by simp)
    have commitmentKey : lookup family.commitment.name.val = some (.field i) := by
      simpa only [derefVal] using commitmentName
    have opening : openingRead input lookup j family.commitment.name.val width =
        some (.opening i j width) := by
      simp [openingRead, physical, commitmentKey, atCommitment, role]
    obtain ⟨ids, order, planMembers⟩ := source.familySlots declared
    refine ⟨.opening i j width, ?_, ?_, planRole, ?_⟩
    · simp [table, keyEq, named, rowWidth, opening]
    · simp [bindings, keyEq, named, rowWidth, opening]
    · simpa only [planMembers, List.length_map, order.1] using widthEq

/-- The operand is either the checked physical template or the checked
slice, with its byte offset converted to the slot for this resolved actor. -/
theorem template_read (layout : CallerLayout app entry input p caller familyId)
    (source : SourceResolution app p familyId) (retained : Faithful app entry input lookup)
    {id : Usize} {key : Slice U8} {provided : Providers.TemplateRead}
    (checked : provided.Checked app entry input id key) :
    ∃ read, bindings input lookup key.val = some (.template read) ∧ read.Checked p caller id.val := by
  cases provided with
  | field i =>
    obtain ⟨_, _, _, located⟩ := checked
    obtain ⟨_, row, named, role, planRole⟩ := physical_source layout retained located (by simp)
    exact ⟨.field i, by simp [bindings, named, row, role, physicalBinding], planRole⟩
  | slot j i providedTable =>
    obtain ⟨actor, atActor, _, _, row, slot, pos, family, first, hasSlot, familyFirst,
      offset, slotName, checkedTable⟩ := checked
    have declared : DeclaredFamily app family := by
      refine ⟨pos, familyFirst.1, rfl, ?_⟩
      intro k before other atOther same
      exact familyFirst.2.2 k before other atOther (same.trans familyFirst.2.1)
    obtain ⟨tableRead, tableName, _, checkedRead⟩ :=
      table_read layout source retained declared checkedTable
    obtain ⟨ids, order, members⟩ := source.familySlots declared
    have atSlot := order.actor_at source.uniqueActors atActor slotName
    have named : lookup key.val = some (.slice j family.table.name.val slot.offset.val) := by
      rw [← first.2.1.1]
      exact retained.slice familyFirst first.1 hasSlot
    have ordinal : slot.offset.val / 32 = i := by rw [offset]; omega
    refine ⟨.slot tableRead i, ?_, familyId app.name.val family.id.val, checkedRead, ?_⟩
    · simp [bindings, named, ordinal, show
        table input lookup family.table.name.val = some tableRead by simpa only [derefVal] using tableName]
    · simp [members, List.getElem?_map, atSlot]

/-- The assignment interface follows from the extracted provider checks,
the physical caller layout, source resolution, and retained declarations. -/
theorem sound (layout : CallerLayout app entry input p caller familyId)
    (source : SourceResolution app p familyId) (retained : Faithful app entry input lookup) :
    Assign.CheckedBindings app entry input p caller familyId (bindings input lookup) := by
  constructor
  · intro actor binding accepted
    obtain ⟨_, checked⟩ := Providers.template_sound accepted
    simpa using template_read layout source retained checked
  · intro owner label family binding selected accepted
    obtain ⟨declared, ownerEq, nameEq⟩ := selected_family selected
    obtain ⟨_, checked⟩ := Providers.table_sound accepted
    obtain ⟨read, _, resolved, checkedRead⟩ := table_read layout source retained declared checked
    exact ⟨read, by simpa using resolved, by simpa [ownerEq, nameEq] using checkedRead⟩
  · intro owner label family binding selected accepted
    obtain ⟨_, ownerEq, nameEq⟩ := selected_family selected
    obtain ⟨i, checked⟩ := Providers.commitment_sound accepted
    obtain ⟨resolved, role⟩ := commitment_read layout retained checked
    exact ⟨i, by simpa using resolved, by simpa [ownerEq, nameEq] using role⟩
  · intro owner label family operands selected accepted
    obtain ⟨declared, ownerEq, nameEq⟩ := selected_family selected
    obtain ⟨ids, order, members⟩ := source.familySlots declared
    have ordered : Providers.OrderedTemplates app entry input family operands.val := by
      simpa using Providers.ordered_templates_sound accepted
    obtain ⟨_, _, reads⟩ := ordered.reads order source.uniqueActors
    rw [ownerEq, nameEq, members]
    apply Assign.Bindings.ordered_reads (ordered.1.trans (by simp [order.1]))
    intro i operand actor atOperand atActor
    rw [List.getElem?_map, Option.map_eq_some_iff] at atActor
    obtain ⟨id, atId, rfl⟩ := atActor
    obtain ⟨_, _, checked⟩ := reads i operand id atOperand atId
    obtain ⟨read, resolved, checkedRead⟩ := template_read layout source retained checked
    have atBinding : bindings input lookup operand.val = some (.template read) := by
      simpa only [derefVal] using resolved
    exact ⟨read, by simp [Assign.Bindings.template, atBinding], checkedRead⟩

/-- Close the assignment-to-lineage step at one actual checked field. -/
theorem assigned_recipe (layout : CallerLayout app entry input p caller familyId)
    (source : SourceResolution app p familyId) (retained : Faithful app entry input lookup)
    {field : PhysicalField} {value : check.transition.FieldValue} {role : Lineage.Role}
    (accepted : check.transport.assigned app entry input field value = .ok true)
    (targetRole : Assign.lineageRole familyId field.role = some role) :
    ∃ recipe, (bindings input lookup).recipe value = some recipe ∧ recipe.Checked p caller role :=
  (Assign.assigned_sound accepted).checked_recipe (sound layout source retained) targetRole

end ProviderMap
