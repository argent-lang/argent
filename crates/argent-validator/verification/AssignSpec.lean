import LineageSpec
import Validator

open Aeneas Aeneas.Std Validator
open Validator.check.transport

namespace Assign

abbrev Name := alloc.vec.Vec U8
abbrev Family := check.prelude.templates.Family

/-- The name in a physical role resolves to this exact family row. -/
def SelectsFamily (app : App) (owner family : Name) (expected : Family) : Prop :=
  providers.family app owner.deref family.deref = .ok (some expected)

/-- A table field names the selected family's table and lists its actors in
the family's slot order. The provider proof interprets the order check. -/
structure TableTarget (app : App) (field : PhysicalField) (expected : Family) : Prop where
  selected : ∃ owner family actors, field.role = .Table owner family actors ∧
    SelectsFamily app owner family expected ∧
    providers.table_order app actors.deref expected = .ok true
  fieldName : field.name.val = expected.table.name.val

/-- A commitment field names the selected family's commitment. -/
structure CommitmentTarget (app : App) (field : PhysicalField) (expected : Family) : Prop where
  selected : ∃ owner family, field.role = .Commitment owner family ∧
    SelectsFamily app owner family expected
  fieldName : field.name.val = expected.commitment.name.val

/-- A table is either read from the entry's available bindings or assembled
from the actual template operands in family order. Assembly uses the target
field's physical encoding. -/
inductive TableAssignment (app : App) (entry : Entry) (input : Actor)
    (family : Family) (encoding : Name) : check.transition.FieldValue → Prop
  | read {binding : Name} : providers.table app entry input family binding.deref = .ok true →
      TableAssignment app entry input family encoding (.Generated binding)
  | assemble {ty : Name} {templates : alloc.vec.Vec Name} : ty.val = encoding.val →
      providers.ordered_templates app entry input family templates.deref = .ok true →
      TableAssignment app entry input family encoding (.TemplateTable ty templates)

/-- A commitment is carried from the actual input field, or computed by
hashing the available table or the ordered assembly for the same family. -/
inductive CommitmentAssignment (app : App) (entry : Entry) (input : Actor)
    (family : Family) : check.transition.FieldValue → Prop
  | carry {binding : Name} : providers.commitment app input family binding.deref = .ok true →
      CommitmentAssignment app entry input family (.Generated binding)
  | hashRead {binding : Name} : providers.table app entry input family binding.deref = .ok true →
      CommitmentAssignment app entry input family (.DigestTable binding)
  | hashAssembly {templates : alloc.vec.Vec Name} : providers.ordered_templates app entry input family templates.deref = .ok true →
      CommitmentAssignment app entry input family (.DigestTemplates templates)

/-- Each routing role admits only its own value forms, with provider checks
on the exact operands of the assigned value. Ordinary storage is handled by
the retained-body and physical layout checks. -/
inductive Assigned (app : App) (entry : Entry) (input : Actor)
    (field : PhysicalField) : check.transition.FieldValue → Prop
  | storage : field.role = .Storage → Assigned app entry input field value
  | template {binding : Name} : field.role = .Template actor → field.name.val = binding.val →
      providers.template app entry input actor binding.deref = .ok true →
      Assigned app entry input field (.Generated binding)
  | table : TableTarget app field family →
      TableAssignment app entry input family field.encoding value →
      Assigned app entry input field value
  | commitment : CommitmentTarget app field family →
      CommitmentAssignment app entry input family value →
      Assigned app entry input field value

/-- A physical position agrees with the paired layout assignment. Routing
fields require the explicit wrapper that writes the checked expressions. -/
structure Established (app : App) (entry : Entry) (input : Actor) (field : PhysicalField)
    (assignment : check.transition.Field) (wrapped : Bool) : Prop where
  fieldName : field.name.val = assignment.name.val
  explicit : field.role ≠ .Storage → wrapped = true
  value : Assigned app entry input field assignment.value

/-- A retained identifier resolves to one read of an input field or to a
prefix binding established by an opening or a template slice. -/
inductive Binding where
  | template (read : Lineage.TemplateRead)
  | table (read : Lineage.TableRead)
  | commitment (field : Lineage.Field)

abbrev Bindings := List U8 → Option Binding

def Bindings.template (bindings : Bindings) (key : List U8) : Option Lineage.TemplateRead :=
  match bindings key with
  | some (.template read) => some read
  | _ => none

def Bindings.table (bindings : Bindings) (key : List U8) : Option Lineage.TableRead :=
  match bindings key with
  | some (.table read) => some read
  | _ => none

def Binding.recipe : Binding → Lineage.Recipe
  | .template read => .template read
  | .table read => .table (.read read)
  | .commitment field => .carry field

/-- Resolve the retained operands, preserving assembly order and the hash
operation. The recipe depends only on the entry bindings and the assigned
expression, so it is shared across all destinations of a selector. -/
def Bindings.recipe (bindings : Bindings) :
    check.transition.FieldValue → Option Lineage.Recipe
  | .Generated binding => (bindings binding.val).map Binding.recipe
  | .TemplateTable _ operands =>
      (operands.val.mapM fun binding => bindings.template binding.val).map
        fun parts => .table (.assemble parts)
  | .DigestTable binding => (bindings.table binding.val).map fun read => .commit (.read read)
  | .DigestTemplates operands =>
      (operands.val.mapM fun binding => bindings.template binding.val).map
        fun parts => .commit (.assemble parts)
  | _ => none

/-- The lineage plan uses the resolved actor index and a shared resolution
of the full application and family key. -/
def lineageRole (familyId : List U8 → List U8 → Lineage.Family) : Role → Option Lineage.Role
  | .Storage => none
  | .Template id => some (.template id.val)
  | .Table owner family _ => some (.table (familyId owner.val family.val))
  | .Commitment owner family => some (.commitment (familyId owner.val family.val))

/-- The provider and prefix proofs certify the reads of an entry. This
interface uses the same binding resolver for individual operands and every
constituent of an assembly. Family reads use the exact row selected by the
physical role, under the lineage plan's resolution of that role's key. -/
structure CheckedBindings (app : App) (entry : Entry) (input : Actor) (p : Lineage.Plan)
    (caller : Lineage.Actor) (familyId : List U8 → List U8 → Lineage.Family)
    (bindings : Bindings) : Prop where
  template : ∀ {actor : Usize} {binding : Name},
    providers.template app entry input actor binding.deref = .ok true →
    ∃ read, bindings binding.val = some (.template read) ∧ read.Checked p caller actor.val
  table : ∀ {owner family : Name} {expected : Family} {binding : Name},
    SelectsFamily app owner family expected →
    providers.table app entry input expected binding.deref = .ok true →
    ∃ read, bindings binding.val = some (.table read) ∧
      read.Checked p caller (familyId owner.val family.val)
  commitment : ∀ {owner family : Name} {expected : Family} {binding : Name},
    SelectsFamily app owner family expected →
    providers.commitment app input expected binding.deref = .ok true →
    ∃ id, bindings binding.val = some (.commitment id) ∧
      p.role caller id = some (.commitment (familyId owner.val family.val))
  assembly : ∀ {owner family : Name} {expected : Family} {operands : alloc.vec.Vec Name},
    SelectsFamily app owner family expected →
    providers.ordered_templates app entry input expected operands.deref = .ok true →
    ∃ parts, (operands.val.mapM fun binding => bindings.template binding.val) = some parts ∧
      Lineage.Assembles p caller parts (p.members (familyId owner.val family.val))

end Assign
