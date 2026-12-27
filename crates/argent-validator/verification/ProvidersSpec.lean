import Validator

/-!
Provider witnesses key actual positions in the caller's physical layout
or in the checked entry prefix. Opening positions index the prefix plan;
the prefix proof links each position to its Sil parameter and hash guard.
-/

open Aeneas Aeneas.Std Validator
open check.transport check.prelude.templates

namespace Providers

/-- Position of the first matching declaration in a lookup. -/
def First (rows : List α) (predicate : α → Prop) (i : Nat) (row : α) : Prop :=
  rows[i]? = some row ∧ predicate row ∧
    ∀ j < i, ∀ other, rows[j]? = some other → ¬ predicate other

def NoPhysical (input : Actor) (key : Slice U8) : Prop :=
  ∀ (i : Nat) (field : PhysicalField), input.fields.val[i]? = some field → field.name.val ≠ key.val

/-- The read comes from the first physical field with this key. -/
def PhysicalAt (input : Actor) (key : Slice U8) (i : Nat) (role : Role) : Prop :=
  ∃ field, First input.fields.val (fun f => f.name.val = key.val) i field ∧
    field.role = role

def CommitmentAt (app : App) (input : Actor) (family : Family) (key : Slice U8)
    (i : Nat) : Prop :=
  key.val = family.commitment.name.val ∧
    PhysicalAt input key i (.Commitment app.name family.id)

/-- Each supplied actor must resolve to the actor named by the corresponding
family slot. A selector can use an initial segment of these slots. -/
def SlotPrefix (app : App) (family : Family) (actors : List Usize) : Prop :=
  actors.length ≤ family.slots.val.length ∧
    ∀ (i : Nat) (id : Usize), actors[i]? = some id →
      ∃ actor, app.actors.val[id.val]? = some actor ∧
        family.slots.val[i]? = some actor.name

def TableOrder (app : App) (family : Family) (actors : List Usize) : Prop :=
  actors.length = family.slots.val.length ∧ SlotPrefix app family actors

inductive TableRead where
  | field (field : Nat)
  | opening (commitment opening width : Nat)

/-- Physical tables carry the entire ordered family. An opening consumes a
witness of exactly the full table width and uses the caller's commitment. -/
def TableRead.Checked (app : App) (entry : Entry) (input : Actor) (family : Family)
    (key : Slice U8) : TableRead → Prop
  | .field i =>
    key.val = family.table.name.val ∧
      ∃ actors, PhysicalAt input key i (.Table app.name family.id actors) ∧
        TableOrder app family actors.val
  | .opening i j width =>
    key.val = family.table.name.val ∧ NoPhysical input key ∧
      ∃ opening, First entry.openings.val (fun o => o.family = family.id) j opening ∧
        opening.width.val = width ∧ width = family.slots.val.length * 32 ∧
        CommitmentAt app input family (alloc.vec.Vec.deref family.commitment.name) i

inductive TemplateRead where
  | field (field : Nat)
  | slot (binding index : Nat) (table : TableRead)

/-- A slot read uses an available table and a binding at the exact byte
offset of the requested actor. It also records the binding's prefix row. -/
def TemplateRead.Checked (app : App) (entry : Entry) (input : Actor) (id : Usize)
    (key : Slice U8) (read : TemplateRead) : Prop :=
  ∃ actor, app.actors.val[id.val]? = some actor ∧ key.val = actor.template.val ∧
    match read with
    | .field i => PhysicalAt input key i (.Template id)
    | .slot j i table =>
      NoPhysical input key ∧
        ∃ binding slot familyPos family,
          First entry.templates.val (fun b => b.local.val = key.val ∧ b.actor = actor.name) j binding ∧
          binding.slot = some slot ∧
          First app.families.val (fun f => f.id = slot.family) familyPos family ∧
          slot.offset.val = i * 32 ∧ family.slots.val[i]? = some actor.name ∧
          table.Checked app entry input family (alloc.vec.Vec.deref family.table.name)

/-- Every operand of a table assembly supplies the actor at its ordinal.
The length equality rules out omitted and extra operands. -/
def OrderedTemplates (app : App) (entry : Entry) (input : Actor) (family : Family)
    (names : List (alloc.vec.Vec U8)) : Prop :=
  names.length = family.slots.val.length ∧
    ∀ (i : Nat) (key : alloc.vec.Vec U8), names[i]? = some key →
      ∃ (id : Usize) (actor : Actor) (read : TemplateRead), app.actors.val[id.val]? = some actor ∧
        family.slots.val[i]? = some actor.name ∧
        TemplateRead.Checked app entry input id (alloc.vec.Vec.deref key) read

/-- Name resolution gives an unambiguous actor ID within the app. This
connects the named slots in a family to the resolved IDs used by Lineage. -/
def UniqueActorNames (app : App) : Prop :=
  ∀ (a b : Usize) (left right : Actor),
    app.actors.val[a.val]? = some left → app.actors.val[b.val]? = some right →
    left.name = right.name → a = b

/-- A provider obligation projected from a route target or field assignment. -/
inductive Request where
  | commitment (family : Family) (key : Slice U8)
  | table (family : Family) (key : Slice U8)
  | template (actor : Usize) (key : Slice U8)
  | assembly (family : Family) (keys : Slice (alloc.vec.Vec U8))
  | availableTable (family : Family) (key : Slice U8)
  | slotPrefix (family : Family) (variants : Slice Usize)

def Request.Checked (app : App) (entry : Entry) (input : Actor) : Request → Prop
  | .commitment family key => ∃ i, CommitmentAt app input family key i
  | .table family key => ∃ read, TableRead.Checked app entry input family key read
  | .template actor key => ∃ read, TemplateRead.Checked app entry input actor key read
  | .assembly family keys => OrderedTemplates app entry input family keys.val
  | .availableTable family key =>
    ∃ (i : Nat), app.families.val[i]? = some family ∧
      ∃ read, TableRead.Checked app entry input family key read
  | .slotPrefix family variants => SlotPrefix app family variants.val

/-- These are the local success equations recovered by the transport
target and assignment proofs. -/
def Request.Accepted (app : App) (entry : Entry) (input : Actor) : Request → Prop
  | .commitment family key => providers.commitment app input family key = .ok true
  | .table family key => providers.table app entry input family key = .ok true
  | .template id key => providers.template app entry input id key = .ok true
  | .assembly family keys => providers.ordered_templates app entry input family keys = .ok true
  | .availableTable family key => providers.available_table app entry input key = .ok (some family)
  | .slotPrefix family variants => providers.slot_prefix app variants family = .ok true

end Providers
