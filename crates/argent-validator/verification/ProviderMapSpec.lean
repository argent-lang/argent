import AssignSpec
import ProvidersSpec

open Aeneas Aeneas.Std Validator
open Validator.check.transport

namespace ProviderMap

/-- The caller and field indices are the actual indices in the transport
projection of the physical layout. -/
structure CallerLayout (app : App) (entry : Entry) (input : Actor) (p : Lineage.Plan)
    (caller : Lineage.Actor) (familyId : List U8 → List U8 → Lineage.Family) : Prop where
  callerIndex : caller = entry.caller.val
  callerRow : app.actors.val[entry.caller.val]? = some input
  role : ∀ {i : Nat} {field : PhysicalField}, input.fields.val[i]? = some field →
    p.role caller i = Assign.lineageRole familyId field.role

/-- The family row selected by its exact application-local key. -/
def DeclaredFamily (app : App) (family : Assign.Family) : Prop :=
  ∃ pos, Providers.First app.families.val (fun row => row.id = family.id) pos family

/-- The plan uses the declared slot order, with each slot name resolved to
its actual actor row. Repeated slots are retained in the resulting list. -/
structure SourceResolution (app : App) (p : Lineage.Plan)
    (familyId : List U8 → List U8 → Lineage.Family) : Prop where
  uniqueActors : Providers.UniqueActorNames app
  familySlots : ∀ {family}, DeclaredFamily app family →
    ∃ ids : List Usize, Providers.TableOrder app family ids ∧
      p.members (familyId app.name.val family.id.val) = ids.map (fun id => id.val)

/-- The declaration reached by retained identifier lookup. Openings record
the prefix row, the guard's commitment name and the parameter width. Slices
record the prefix row, the initializer's table name and its byte offset. -/
inductive Origin where
  | field (position : Nat)
  | opening (row : Nat) (commitment : List U8) (width : Nat)
  | slice (row : Nat) (table : List U8) (offset : Nat)

abbrev Lookup := List U8 → Option Origin

/-- The retained reader agrees with the caller's physical routing names
and the opening and slice declarations of this entry. The lookup includes
the source names used by the guard and initializer, with the same binding
at their checked uses. -/
structure Faithful (app : App) (entry : Entry) (input : Actor) (lookup : Lookup) : Prop where
  physical : ∀ {key : List U8} {i : Nat} {field : PhysicalField},
    Providers.First input.fields.val (fun row => row.name.val = key) i field →
    field.role ≠ .Storage → lookup key = some (.field i)
  opening : ∀ {family : Assign.Family} {j : Nat} {row : check.prelude.templates.Opening},
    DeclaredFamily app family →
    Providers.First entry.openings.val (fun opening => opening.family = family.id) j row →
    Providers.NoPhysical input family.table.name.deref →
    lookup family.table.name.val = some (.opening j family.commitment.name.val row.width.val)
  slice : ∀ {family : Assign.Family} {j : Nat} {row : check.prelude.templates.Template}
      {slot : check.prelude.templates.Slot},
    Providers.First app.families.val (fun candidate => candidate.id = slot.family) j family →
    ∀ {i : Nat}, entry.templates.val[i]? = some row → row.slot = some slot →
      lookup row.local.val = some (.slice i family.table.name.val slot.offset.val)

/-- Only caller fields enter the binding map through this lookup. -/
def physical (input : Actor) (lookup : Lookup) (key : List U8) :
    Option (Nat × PhysicalField) := do
  let .field i ← lookup key | none
  let field ← input.fields.val[i]?
  pure (i, field)

def physicalBinding (id : Nat) : Role → Option Assign.Binding
  | .Storage => none
  | .Template _ => some (.template (.field id))
  | .Table _ _ _ => some (.table (.field id))
  | .Commitment _ _ => some (.commitment id)

/-- The lineage environment indexes witnesses by their checked opening row.
That row identifies the retained parameter supplying the candidate table. -/
def openingRead (input : Actor) (lookup : Lookup) (row : Nat)
    (commitment : List U8) (width : Nat) : Option Lineage.TableRead := do
  let (id, field) ← physical input lookup commitment
  let .Commitment _ _ := field.role | none
  pure (.opening id row width)

/-- Resolve the same table identifier whether it occurs in a retained
operand or in a prefix slice initializer. -/
def table (input : Actor) (lookup : Lookup) (key : List U8) : Option Lineage.TableRead := do
  match ← lookup key with
  | .field i =>
    let field ← input.fields.val[i]?
    let .Table _ _ _ := field.role | none
    pure (.field i)
  | .opening row commitment width => openingRead input lookup row commitment width
  | .slice _ _ _ => none

/-- Interpret raw declarations using just the caller's layout and this
entry's retained identifier lookup. -/
def bindings (input : Actor) (lookup : Lookup) : Assign.Bindings := fun key => do
  match ← lookup key with
  | .field i =>
    let field ← input.fields.val[i]?
    physicalBinding i field.role
  | .opening row commitment width =>
    (openingRead input lookup row commitment width).map Assign.Binding.table
  | .slice _ source offset =>
    (table input lookup source).map fun read => .template (.slot read (offset / 32))

end ProviderMap
