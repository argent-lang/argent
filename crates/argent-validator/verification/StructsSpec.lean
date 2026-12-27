import Validator

open Aeneas Aeneas.Std Validator.check.structs

/-! Struct ABI correspondence at the reader boundary. All orders below are
orders of reader-supplied fields or dimensions. Global row positions only
identify rows within a table. -/
namespace StructsSpec

/-- Encodes the ASCII literals used by the ABI rules. -/
def ascii (nm : String) : List U8 :=
  nm.toList.map (fun c => U8.ofNat (c.toNat % 256) (by change _ ≤ 255; omega))

def Primitive (nm : List U8) : Prop :=
  nm ∈ (["int", "temporal", "bool", "byte", "string", "pubkey", "sig", "datasig"].map ascii)

def Semantic (ty : SourceType) : Prop :=
  ty.name.val = ascii "cov_id" ∨ ty.name.val = ascii "p2sh" ∨
    (ty.name.val = ascii "actor_type" ∧ ty.actor_state.isSome = true ∧ ty.array = none)

def LocalState (base : Base) : Prop :=
  base.primitive = false ∧ base.name.val = ascii "State"

/-- A primitive byte takes its first (innermost) dimension as a packed byte
constructor. All remaining dimensions are encoded from the outside in. -/
def Wire (actual : WireType) (base : List U8) (primitive : Bool) (dims : List Dim) : Prop :=
  actual.base.name.val = base ∧ actual.base.primitive = primitive ∧
    if primitive = true ∧ base = ascii "byte" then
      actual.packed = dims.head? ∧ actual.arrays.val = dims.tail.reverse
    else
      actual.packed = none ∧ actual.arrays.val = dims.reverse

open Classical in
noncomputable def SourceWire (actual : WireType) (ty : SourceType) : Prop :=
  if Semantic ty then
    Wire actual (ascii "byte") true (.Fixed 32#usize :: ty.array.toList)
  else if ty.name.val = ascii "bytes" then
    Wire actual (ascii "byte") true (.Dynamic :: ty.array.toList)
  else
    Wire actual ty.name.val (decide (Primitive ty.name.val)) ty.array.toList

open Classical in
noncomputable def Annotation (actual : Option SourceType) (ty : SourceType) : Prop :=
  actual = if Semantic ty then some ty else none

/-- The two lists have exactly the same positions, with related fields at
every position. This preserves declaration order even for equal field types. -/
def Ordered (rel : α → β → Prop) (actual : List α) (expected : List β) : Prop :=
  actual.length = expected.length ∧
    ∀ i : Nat, i < expected.length →
      ∃ a e, actual[i]? = some a ∧ expected[i]? = some e ∧ rel a e

def ArgentFields (actual : List ArgentField) (source : List SourceField) : Prop :=
  Ordered (fun a e => a.field.name = e.name ∧ a.virtual_slot = e.virtual_slot ∧
    SourceWire a.field.ty e.ty ∧ Annotation a.source_type e.ty) actual source

open Classical in
noncomputable def SilFields (actual : List WireField) (retained : List SilField)
    (canonical : List U8) : Prop :=
  Ordered (fun a e => a.name = e.name ∧
    if LocalState e.base then Wire a.ty canonical false e.dimensions.val
    else Wire a.ty e.base.name.val e.base.primitive e.dimensions.val) actual retained

def AliasFields (actual : List WireField) (source : SourceRow) : Prop :=
  source.base = none ∧
    Ordered (fun a e => a.name = e.name ∧ e.virtual_slot = false ∧
      SourceWire a.ty e.ty) actual source.fields.val

/-- A source expansion exposes the fields of its declared ordinary base. -/
def SourceLayout (sources : List SourceRow) (declaration storage : SourceRow) : Prop :=
  (declaration.base = none ∧ storage = declaration) ∨
  ∃ index : Usize, declaration.base = some index ∧
    sources[index.val]? = some storage ∧ storage.base = none

def NamedAt (getName : α → List U8) (rows : List α) (nm : List U8)
    (index : Nat) (row : α) : Prop :=
  rows[index]? = some row ∧ getName row = nm ∧
    ∀ j earlier, j < index → rows[j]? = some earlier → getName earlier ≠ nm

/-- Artifact state rows and nominal source declarations are in bijection.
Each artifact row carries the entire effective source layout. -/
def ArgentCoverage (sources : List SourceRow) (rows : List ArgentRow) : Prop :=
  ∃ position : Fin rows.length ≃ Fin sources.length,
    ∀ i : Fin rows.length,
      ∃ row declaration storage, rows[i.val]? = some row ∧
        NamedAt (fun s : SourceRow => s.name.val) sources row.name.val
          (position i).val declaration ∧
        SourceLayout sources declaration storage ∧ ArgentFields row.fields.val storage.fields.val

/-- A nominal source key and a lowered physical key are distinct.
Physical layouts merge only when the source and the ordered field identities
agree. Field identities are those interned by the compiler reader. -/
inductive MergeKey where
  | source (index : Usize)
  | physical (source : Usize) (fields : List Usize)

def IdentityCandidate (sources : List SourceRow) (contract : Contract)
    (nm : List U8) (key : MergeKey) : Prop :=
  match key with
  | .source index =>
      ∃ row, NamedAt (fun s : SourceRow => s.name.val) sources nm index.val row
  | .physical source fields =>
      ∃ binding ∈ contract.physical.val,
        binding.name.val = nm ∧ binding.source = source ∧ binding.fields.val = fields

/-- All bindings of this name in the contract resolve to the same key. -/
def NamedIdentity (sources : List SourceRow) (contract : Contract)
    (nm : List U8) (key : MergeKey) : Prop :=
  IdentityCandidate sources contract nm key ∧
    ∀ other, IdentityCandidate sources contract nm other → other = key

def NeedsAlias (contract : Contract) : Prop :=
  ∃ row ∈ contract.structs.val, ∃ field ∈ row.fields.val, LocalState field.base

def RetainedRow (sources : List SourceRow) (contract : Contract) (source : SourceRow)
    (retained : SilRow) (rows : List WireRow) (j : Nat) (key : MergeKey) : Prop :=
  ∃ row, NamedAt (fun r : WireRow => r.name.val) rows retained.name.val j row ∧
    retained.name.val ≠ ascii "State" ∧
    SilFields row.fields.val retained.fields.val source.name.val ∧
    NamedIdentity sources contract retained.name.val key

def AliasRow (sources : List SourceRow) (contract : Contract) (source : SourceRow)
    (rows : List WireRow) (j : Nat) (key : MergeKey) : Prop :=
  ∃ row, NamedAt (fun r : WireRow => r.name.val) rows source.name.val j row ∧
    AliasFields row.fields.val source ∧
    SilFields row.fields.val contract.runtime.val source.name.val ∧
    NamedIdentity sources contract source.name.val key

def AtContract (sources : List SourceRow) (contract : Contract) (rows : List WireRow)
    (marked : Nat → MergeKey → Prop) : Prop :=
  ∃ source, sources[contract.source.val]? = some source ∧
    (∀ retained ∈ contract.structs.val, ∃ j key,
      marked j key ∧ RetainedRow sources contract source retained rows j key) ∧
    (NeedsAlias contract → ∃ j key,
      marked j key ∧ AliasRow sources contract source rows j key)

def Origin (sources : List SourceRow) (contracts : List Contract) (rows : List WireRow)
    (j : Nat) (key : MergeKey) : Prop :=
  ∃ contract ∈ contracts, ∃ source, sources[contract.source.val]? = some source ∧
    ((∃ retained ∈ contract.structs.val,
      RetainedRow sources contract source retained rows j key) ∨
     (NeedsAlias contract ∧ AliasRow sources contract source rows j key))

/-- Every retained declaration and required State alias has its exact row.
Every artifact row has such an origin. All claims on a row share a key. -/
def SilCoverage (sources : List SourceRow) (contracts : List Contract)
    (rows : List WireRow) : Prop :=
  ∃ keys : Nat → Option MergeKey,
    (∀ contract ∈ contracts, AtContract sources contract rows (fun j key => keys j = some key)) ∧
    (∀ j, j < rows.length → ∃ key, keys j = some key ∧ Origin sources contracts rows j key)

end StructsSpec
