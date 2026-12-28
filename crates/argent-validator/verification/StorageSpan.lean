import StorageSpanSpec
import PhysicalSpan

open Aeneas Aeneas.Std Validator
open Validator.check

namespace StorageSpan

private theorem noRecipe {bindings : Assign.Bindings} {value : transition.FieldValue}
    (storage : Value value) : bindings.recipe value = none := by
  cases storage <;> rfl

/-- A recipe can occupy only a generated position of an aligned layout. -/
theorem recipeDomain {facts : transition.Materialized} {fields : List PhysicalSpan.Field}
    {bindings : Assign.Bindings} (aligned : Aligned facts fields)
    (i : Nat) {recipe : Lineage.Recipe} (produced : RouteOutput.recipes bindings facts i = some recipe) :
    ∃ field, fields[i]? = some field ∧ PhysicalSpan.generated field = true := by
  unfold RouteOutput.recipes at produced
  cases found : facts.layout.fields.val[i]? with
  | none => simp [found] at produced
  | some assignment =>
    obtain ⟨inside, _⟩ := List.getElem_of_getElem? found
    have bound : i < fields.length := by simpa only [aligned.size] using inside
    have actual := List.getElem?_eq_getElem bound
    refine ⟨fields[i], actual, ?_⟩
    cases generated : PhysicalSpan.generated (fields[i]'bound) with
    | false =>
      have storage := aligned.storage i actual found generated
      simp [found, noRecipe (bindings := bindings) storage] at produced
    | true => rfl

/-- With no generated prefix, the shell's checked suffix covers every slot. -/
theorem storageOnly {source : shell.Source} {physical : Slice PhysicalSpan.Field}
    {contract : shell.Contract} (retained : Shell.ContractVerified source [] physical contract)
    {i : Nat} {field : PhysicalSpan.Field} (found : physical.val[i]? = some field) :
    PhysicalSpan.generated field = false := by
  obtain ⟨inside, _⟩ := List.getElem_of_getElem? found
  have size : physical.val.length = source.fields.val.length := by
    simpa using retained.physicalCount
  obtain ⟨_, actual, _, atField, _, id, _, _, _⟩ := retained.storage i (size ▸ inside)
  have read : physical.val[i]? = some actual := by simpa using atField
  have same := Option.some.inj (found.symm.trans read)
  subst actual
  simp [PhysicalSpan.generated, id]

theorem sound : Sound := by
  intro source physical contract facts bindings h env payloads retained aligned
  refine ⟨?_, recipeDomain aligned⟩
  intro i field found generated
  rw [storageOnly retained found] at generated
  contradiction

/-- Compose the storage readbacks with the codec's per-field packing for the
current-template successor, which chooses only the caller's layout. -/
theorem current {V : Type} {codec : RouteCoin.Codec V}
    {h : Lineage.Hashes} {p : Lineage.Plan} {owner : Lineage.Actor} {env : Lineage.Env}
    {source : shell.Source} {physical : Slice PhysicalSpan.Field} {contract : shell.Contract}
    {facts : transition.Materialized} {bindings : Assign.Bindings} {state : V}
    (retained : Shell.ContractVerified source [] physical contract)
    (aligned : Aligned facts physical.val)
    (model : PhysicalSpan.Models p owner physical.val)
    (encode : ∀ bytes, codec.encode state bytes →
      ∃ payloads, PhysicalSpan.Packed physical.val payloads bytes) :
    RouteCoin.Layout codec h p owner env .current (RouteOutput.recipes bindings facts) state := by
  refine PhysicalSpan.sound (fields := fun _ => physical.val) ?_ ?_
  · intro actor chosen
    change actor = owner at chosen
    subst actor
    exact model
  · intro bytes encoded _ _
    obtain ⟨payloads, packed⟩ := encode bytes encoded
    exact ⟨payloads, packed, sound retained aligned⟩

end StorageSpan
