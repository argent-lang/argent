import Validator

/-!
The witness reader supplies entry-local roles and resolved use sites, and
resolves each artifact recipe ID to a position in the recipe table. The
contract below relates those views to the arguments supplied at runtime.
-/

open Aeneas Aeneas.Std Validator.check.witness

namespace Witness

abbrev Name := alloc.vec.Vec U8

inductive Use where
  | read
  | optionalRead
  | currentWrite
  | foreignWrite

/-- A fixed current input supplies its own layout. A current output needs
template material only for a nonfixed route. Foreign outputs need it even
when the declared target is static. -/
def SiteUse : Site → Use → Bool
  | .Input current fixed _, .read => !(current && fixed)
  | .Input _ _ minimum, .optionalRead => minimum == some 0#i64
  | .Route current fixed, .currentWrite => current && !fixed
  | .Route current _, .foreignWrite
  | .DeclaredOutput current, .foreignWrite => !current
  | _, _ => false

def Uses (entry : Entry) (actor : Name) (use : Use) : Prop :=
  ∃ site ∈ entry.sites.val, site.actor = actor ∧ SiteUse site.site use = true

def Writes (entry : Entry) (actor : Name) : Prop :=
  Uses entry actor .currentWrite ∨ Uses entry actor .foreignWrite

def TemplatePart (component : Component) (bytes : Prop) (purpose : Purpose) : Prop :=
  match component with
  | .Prefix => (bytes ∧ purpose = .PrefixBytes) ∨ (¬ bytes ∧ purpose = .PrefixLength)
  | .Suffix => (bytes ∧ purpose = .SuffixBytes) ∨ (¬ bytes ∧ purpose = .SuffixLength)
  | .Hash => False

/-- Only a local receipt for a template used solely by current output routes
permits current-output-only usage. An optional read can supply lengths, but
without an authenticated input it cannot supply the full output template. -/
def RoleUse (entry : Entry) (slot : Slot) (purpose : Purpose) (currentOnly : Bool) : Prop :=
  match slot.role, slot.subject with
  | .StaticTemplate part authenticated receipt, .Actor actor =>
      actor ≠ entry.owner ∧
      (Uses entry actor .read ∨ Writes entry actor) ∧
      TemplatePart part
        (Writes entry actor ∧
          (¬ Uses entry actor .read ∨ (Uses entry actor .optionalRead ∧ authenticated = false)))
        purpose ∧
      (currentOnly = true ↔ receipt.isSome = true ∧ Uses entry actor .currentWrite ∧
        ¬ Uses entry actor .read ∧ ¬ Uses entry actor .foreignWrite)
  | .Template part _, .Selector _
  | .Template part _, .Spawn .. => currentOnly = false ∧ TemplatePart part True purpose
  | .Template .Hash dynamic, .Observed _ .Input _ _ =>
      currentOnly = false ∧ dynamic = true ∧ purpose = .TemplateHash
  | .Template part _, .Observed _ .Input _ _ =>
      currentOnly = false ∧ TemplatePart part False purpose
  | .Template part _, .Observed _ .Output _ _ =>
      currentOnly = false ∧ TemplatePart part True purpose
  | .SpawnIndex ranged, .Spawn .. =>
      currentOnly = false ∧ purpose = (if ranged then .SpawnIndices else .SpawnIndex)
  | .FamilyTable, .Family _ => currentOnly = false ∧ purpose = .FamilyTable
  | .ExpansionPreimage, .Expansion .. => currentOnly = false ∧ purpose = .ExpansionPreimage
  | .OutputField, .OutputField .. => currentOnly = false ∧ purpose = .OutputFieldValue
  | _, _ => False

def Receipt : Role → Option Name
  | .StaticTemplate _ _ receipt => receipt
  | _ => none

/-- The artifact parameter and the selected recipe name the same argument
and the same resolved provider. Its role determines the template receipt.
These witness arguments do not consume route proof receipts. -/
def Binds (entry : Entry) (slot : Slot) (hidden : Hidden) (recipe : Recipe) : Prop :=
  RoleUse entry slot hidden.metadata.purpose hidden.current_outputs_only ∧
  hidden.metadata = ⟨slot.name, slot.subject, hidden.metadata.purpose, none⟩ ∧
  recipe.metadata = hidden.metadata ∧ recipe.template_receipt = Receipt slot.role

def StaticSlot (actor : Name) (part : Component) (slot : Slot) : Prop :=
  slot.subject = .Actor actor ∧ ∃ auth receipt, slot.role = .StaticTemplate part auth receipt

/-- A site that needs template data for an actor other than the entry owner
has both components in the entry's ordered argument list. -/
def CoversSites (entry : Entry) : Prop :=
  ∀ site ∈ entry.sites.val, site.actor ≠ entry.owner →
    (SiteUse site.site .read = true ∨ SiteUse site.site .currentWrite = true ∨
      SiteUse site.site .foreignWrite = true) →
    (∃ slot ∈ entry.slots.val, StaticSlot site.actor .Prefix slot) ∧
    (∃ slot ∈ entry.slots.val, StaticSlot site.actor .Suffix slot)

structure EntryBindings (recipes : Slice Recipe) (entry : Entry) : Prop where
  arity : entry.hidden.val.length = entry.slots.val.length
  sites : CoversSites entry
  bindings : ∀ (i : Nat) slot, entry.slots.val[i]? = some slot →
    ∃ (hidden : Hidden) (id : Usize) (recipe : Recipe), entry.hidden.val[i]? = some hidden ∧ hidden.recipe = some id ∧
      recipes.val[id.val]? = some recipe ∧ Binds entry slot hidden recipe

/-- Every entry has an exact positional binding and every recipe serves at
least one such argument. Sharing one recipe across arguments is allowed. -/
structure Verified (entries : Slice Entry) (recipes : Slice Recipe) : Prop where
  entryBindings : ∀ entry ∈ entries.val, EntryBindings recipes entry
  recipeCoverage : ∀ (j : Nat) recipe, recipes.val[j]? = some recipe →
    ∃ entry ∈ entries.val, ∃ (i : Nat) (slot : Slot) (hidden : Hidden) (id : Usize),
      entry.slots.val[i]? = some slot ∧ entry.hidden.val[i]? = some hidden ∧
      hidden.recipe = some id ∧ id.val = j ∧ Binds entry slot hidden recipe

end Witness
