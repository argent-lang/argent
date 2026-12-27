import Semantics

open Aeneas Aeneas.Std Aeneas.Std.WP Validator

namespace RouteProgram

/-!
The route gate ranges over the entry positions reported by the source model.
For a source entry with selectors it matches a retained Sil entrypoint and
artifact entry, finds the owner's family and its table, and checks every
source selector against those same objects. The definitions below describe
the reader observations needed to state that guarantee.
-/

/-! ## Reader-facing claims -/

/-- The reader decodes the item at this position to these name bytes. -/
def NameAt (nameReader : core.convert.AsRef N (Slice U8)) (items : Slice N)
    (i : Nat) (bytes : Slice U8) : Prop :=
  ∃ item, items.val[i]? = some item ∧ nameReader.as_ref item = .ok bytes

/-- Both sequences carry the same name bytes at every position. -/
def SameNames (leftReader : core.convert.AsRef L (Slice U8))
    (rightReader : core.convert.AsRef R (Slice U8)) (left : Slice L) (right : Slice R) : Prop :=
  left.val.length = right.val.length ∧
    ∀ i < left.val.length, ∃ bytes, NameAt leftReader left i bytes ∧ NameAt rightReader right i bytes

/-- The first retained function in slice order that is an entrypoint with
the required name. -/
def FirstSilEntry (reader : ast.Program A F C Decl Input Output Auth Route Stmt Expr)
    (a : A) (funcs : Slice F) (entryName : Slice U8) (target : F) : Prop :=
  ∃ i : Nat, funcs.val[i]? = some target ∧ reader.entrypoint a target = .ok true ∧
    reader.func_name a target = .ok entryName ∧
    ∀ j < i, ∀ other, funcs.val[j]? = some other →
      reader.entrypoint a other = .ok false ∨
        reader.entrypoint a other = .ok true ∧ ∃ otherName, reader.func_name a other = .ok otherName ∧ otherName ≠ entryName

/-- A constructed slice has the prescribed size and all positions are backed
by the corresponding reader observation. -/
def Enumerates (count : Nat) (items : Slice X) (atPosition : Nat → X → Prop) : Prop :=
  items.val.length = count ∧
    ∀ i < count, ∃ item, items.val[i]? = some item ∧ atPosition i item

section
variable {T N Emitted RawSlot Role : Type*}
variable (artifactReader : check.routes.RouteArtifact T N Emitted RawSlot Role) (artifact : T)

/-- The first receipt with the source selector's name. -/
def FirstReceipt (emitted : Emitted) (count : Usize) (selectorName : Slice U8)
    (receipt : check.routes.Selector N) : Prop :=
  ∃ i : Usize, i.val < count.val ∧ artifactReader.selector artifact emitted i = .ok receipt ∧
    receipt.name = selectorName ∧
    ∀ j : Usize, j.val < i.val → ∃ other,
      artifactReader.selector artifact emitted j = .ok other ∧ other.name ≠ selectorName

/-- The first field role with the table field's name carries the ordered
contract names. The same field name at a later position cannot repair a
first match with no contract list. -/
def FirstTableRole (roles : Slice Role) (field : Slice U8) (contracts : Slice N) : Prop :=
  ∃ i : Nat, ∃ item role, roles.val[i]? = some item ∧
    artifactReader.field_role artifact item = .ok role ∧ role.name = field ∧
    role.table_contracts = some contracts ∧
    ∀ j < i, ∃ other earlier, roles.val[j]? = some other ∧
      artifactReader.field_role artifact other = .ok earlier ∧ earlier.name ≠ field

/-- Every family position is readable. Exactly the selected family
contains the owner among its actor names. This states uniqueness of the
family position, allowing repeated actor names within one family. -/
def UniqueFamily (owner : Slice U8) (chosen : Usize)
    (family : check.routes.Family N) : Prop :=
  ∃ count, artifactReader.family_count artifact = .ok count ∧ chosen.val < count.val ∧
    artifactReader.family artifact chosen = .ok family ∧
    ∀ i : Usize, i.val < count.val → ∃ other, artifactReader.family artifact i = .ok other ∧
      ((∃ j : Nat, NameAt artifactReader.coreconvertAsRefSelf_NameSliceU8Inst
        other.actors j owner) ↔ i = chosen)

/-- This ordinal identifies the given name in the actual actor collection. -/
def ActorAt (ordinal : Usize) (bytes : Slice U8) : Prop :=
  ∃ names, artifactReader.actor_names artifact = .ok names ∧ names.val[ordinal.val]? = some bytes

/-- The checked slot comes from the contract name and the receipt offset at
the same position. -/
def SlotAt (contracts : Slice N) (entries : Slice RawSlot) (i : Nat) (slot : routes.Slot) : Prop :=
  ∃ bytes entry, NameAt artifactReader.coreconvertAsRefSelf_NameSliceU8Inst contracts i bytes ∧
    ActorAt artifactReader artifact slot.actor bytes ∧ entries.val[i]? = some entry ∧
    artifactReader.offset artifact entry = .ok slot.offset

/-- An enum name at this position resolves to the ordinal of the same bytes
in the artifact's actor collection. -/
def VariantAt (nameReader : core.convert.AsRef SrcName (Slice U8)) (variants : Slice SrcName)
    (i : Nat) (ordinal : Usize) : Prop :=
  ∃ bytes, NameAt nameReader variants i bytes ∧ ActorAt artifactReader artifact ordinal bytes

/-- The enum has at least two variants. At each position the same actor
name occurs in the enum and the table role, and the raw receipt places
that actor's 32-byte slot at the required offset. -/
def NamedTablePrefix (nameReader : core.convert.AsRef SrcName (Slice U8))
    (variants : Slice SrcName) (contracts : Slice N) (table : check.routes.Table RawSlot) : Prop :=
  2 ≤ variants.val.length ∧
    ∀ i < variants.val.length, ∃ bytes ordinal raw offset,
      NameAt nameReader variants i bytes ∧
      NameAt artifactReader.coreconvertAsRefSelf_NameSliceU8Inst contracts i bytes ∧
      ActorAt artifactReader artifact ordinal bytes ∧
      table.entries.val[i]? = some raw ∧ artifactReader.offset artifact raw = .ok offset ∧
      offset.val = i * 32 ∧ offset.val + 32 ≤ table.byte_len.val

end

section
variable {A F C Decl Input Output Auth Route Stmt Expr M Entry SrcName Err Id Binding
  T ArtName Emitted RawSlot Role : Type*}
variable (reader : ast.Program A F C Decl Input Output Auth Route Stmt Expr)
variable (sourceReader : check.routes.RouteModel M Route Entry Decl C Auth SrcName Err Id Binding)
variable (artifactReader : check.routes.RouteArtifact T ArtName Emitted RawSlot Role)
variable (a : A) (model : M) (artifact : T)

/-- The source enum's state agrees with the family, artifact enum and
receipt. Both enums and both selector records give the same ordered variant
names. The selector records also agree on the enum name and fixed choice. -/
structure SelectorMetadata (table : check.routes.SelectorTable)
    (source : check.routes.ActorEnum SrcName) (selector : check.routes.Selector SrcName)
    (declared : check.routes.ActorEnum ArtName) (receipt : check.routes.Selector ArtName) : Prop where
  familyState : source.state = table.state
  declaredState : source.state = declared.state
  receiptState : source.state = receipt.state
  selectorVariants : SameNames sourceReader.coreconvertAsRefSelf_NameSliceU8Inst
    sourceReader.coreconvertAsRefSelf_NameSliceU8Inst source.variants selector.variants
  declaredVariants : SameNames sourceReader.coreconvertAsRefSelf_NameSliceU8Inst
    artifactReader.coreconvertAsRefSelf_NameSliceU8Inst source.variants declared.variants
  receiptVariants : SameNames sourceReader.coreconvertAsRefSelf_NameSliceU8Inst
    artifactReader.coreconvertAsRefSelf_NameSliceU8Inst source.variants receipt.variants
  enumName : selector.actor_enum = receipt.actor_enum
  fixedActor : selector.fixed_actor = receipt.fixed_actor

/-- The access check compared the authored and retained use traces. The
authored scan uses the resolved selector binding. The retained scan starts
without a bound template and uses the generated name with suffix
`_template`. -/
def AccessScans (entry : Entry) (sourceSelector : check.routes.SourceSelector SrcName Binding)
    (field : Slice U8) (authored : Slice Auth) (body : Slice Stmt) : Prop :=
  ∃ expected suffix template uses,
    check.routes.access.authored reader.SourceInst sourceReader.successorResolvedRoutesInst
      a entry sourceSelector.binding authored (alloc.vec.Vec.new _) = .ok (some (), expected) ∧
    suffix.val = [95#u8, 116#u8, 101#u8, 109#u8, 112#u8, 108#u8, 97#u8, 116#u8, 101#u8] ∧
    ast.generated sourceSelector.selector.name suffix = .ok template ∧
    check.routes.access.block reader.SourceInst.SilInst sourceReader.coreconvertAsRefSelf_NameSliceU8Inst
      a body sourceSelector.selector.name sourceSelector.selector.variants
      sourceSelector.selector.fixed_actor field (alloc.vec.Vec.deref template) false
      (alloc.vec.Vec.new _) = .ok (some (), uses) ∧
    check.routes.access.same_uses (alloc.vec.Vec.deref expected) (alloc.vec.Vec.deref uses) = .ok true

/-- At each source selector position the checker found both enum declarations
and a matching receipt, checked the metadata, and ran the access check on the
authored and retained bodies with the resolved binding and family's table
field. The layout guarantee is about the ordinals of the source enum names. -/
def SelectorVerified (entry : Entry) (entryIndex selectorIndex count : Usize) (emitted : Emitted)
    (table : check.routes.SelectorTable) (body : Slice Stmt) : Prop :=
  ∃ sourceSelector source declared receipt authored ordinals,
    sourceReader.selector model entryIndex selectorIndex = .ok sourceSelector ∧
    sourceReader.actor_enum model sourceSelector.selector.actor_enum = .ok (some source) ∧
    artifactReader.actor_enum artifact sourceSelector.selector.actor_enum = .ok (some declared) ∧
    FirstReceipt artifactReader artifact emitted count sourceSelector.selector.name receipt ∧
    SelectorMetadata sourceReader artifactReader table source sourceSelector.selector declared receipt ∧
    sourceReader.authored_body model entry = .ok (.Ok authored) ∧
    check.routes.access.check reader.SourceInst sourceReader.successorResolvedRoutesInst
      sourceReader.coreconvertAsRefSelf_NameSliceU8Inst a entry sourceSelector.selector
      sourceSelector.binding table.field authored body = .ok true ∧
    AccessScans reader sourceReader a entry sourceSelector table.field authored body ∧
    Enumerates source.variants.val.length ordinals
      (VariantAt artifactReader artifact sourceReader.coreconvertAsRefSelf_NameSliceU8Inst
        source.variants) ∧
    routes.selector_fits ordinals table.slots table.byte_len = .ok true ∧
    Routes.Prefix ordinals table.slots table.byte_len

/-- The artifact entry and the first matching retained Sil entrypoint are
looked up by the source declaration name. -/
def EntryTargets (owner : Slice U8) (entry : Entry) (count : Usize) (emitted : Emitted)
    (body : Slice Stmt) : Prop :=
  ∃ declaration entryName contract funcs target,
    sourceReader.declaration model entry = .ok declaration ∧
    reader.SourceInst.entry_name a declaration = .ok entryName ∧
    sourceReader.contract model entry = .ok (.Ok contract) ∧
    reader.funcs a contract = .ok funcs ∧ FirstSilEntry reader a funcs entryName target ∧
    reader.body a target = .ok body ∧ artifactReader.entry artifact owner entryName = .ok (some emitted) ∧
    artifactReader.selector_count artifact emitted = .ok count

/-- The table is read by the unique owner family's table ID. Slot names and
offsets are paired in order up to the end of the shorter input, matching
the constructor's range. The route gate uses the enum-prefix property to
ensure that this range includes all enum positions. -/
def FamilyTable (owner : Slice U8) (family : check.routes.Family ArtName)
    (table : check.routes.Table RawSlot) (slots : Slice routes.Slot) : Prop :=
  ∃ chosen roles contracts,
    UniqueFamily artifactReader artifact owner chosen family ∧
    artifactReader.table artifact family.table_id = .ok (some table) ∧
    artifactReader.field_roles artifact owner = .ok roles ∧
    FirstTableRole artifactReader artifact roles table.field contracts ∧
    Enumerates (min contracts.val.length table.entries.val.length) slots
      (SlotAt artifactReader artifact contracts table.entries)

/-- Each entry has a source selector count. For a positive count, every
selector position is verified using the same retained body, artifact entry,
and family table. The checker skips the target reads when the count is zero. -/
def EntryVerified (owner : Slice U8) (entry : Entry) (entryIndex : Usize) : Prop :=
  ∃ count, sourceReader.selector_count model entryIndex = .ok count ∧
    (count = 0#usize ∨ (0 < count.val ∧
      ∃ emitted body family table slots,
        EntryTargets reader sourceReader artifactReader a model artifact owner entry count emitted body ∧
        FamilyTable artifactReader artifact owner family table slots ∧
        ∀ i : Usize, i.val < count.val →
          SelectorVerified reader sourceReader artifactReader a model artifact entry entryIndex
            i count emitted ⟨family.state, table.field, table.byte_len, slots⟩ body))

/-- Every position below the source model's entry count satisfies the route
gate's entry obligation. Coverage is over source entry and selector
positions, and artifact lookups use the names read at those positions. -/
def CoversRoutes : Prop :=
  ∃ count, sourceReader.entry_count model = .ok count ∧
    ∀ i : Usize, i.val < count.val → ∃ owner entry,
      sourceReader.entry_at model i = .ok (owner, entry) ∧
      EntryVerified reader sourceReader artifactReader a model artifact owner entry i

end

end RouteProgram
