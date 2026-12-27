import Validator

/-!
Structural declarations are specified against the source/plan and Sil readers.
Positions count retained items and fields from zero.
-/

open Aeneas Aeneas.Std Validator
open check.schema check.schema.types

namespace Schema

/-- The finite sequence read by an indexed model operation. -/
inductive Rows (read : Usize → Result α) : Nat → Nat → List α → Prop where
  | done : Rows read stop stop []
  | next (index : Usize) :
      index.val = start → read index = .ok value → Rows read (start + 1) stop rest →
      Rows read start stop (value :: rest)

def Identity (api : Model M) (model : M) (source : Usize) : Prop :=
  ∃ decl count fields, api.source model source = .ok decl ∧ decl.expanded = false ∧
    api.storage_count model source = .ok count ∧
    Rows (api.storage_field model source) 0 count.val fields ∧
    ∀ field ∈ fields, field.virtual_slot = false

def Aliased (api : Model M) (model : M) (active : Active) (source : Usize) : Prop :=
  source = active.source ∧ active.augmented = false ∧ Identity api model source

def stateName : Slice U8 :=
  Array.to_slice (Array.make 5#usize [83#u8, 116#u8, 97#u8, 116#u8, 101#u8])

/-- Reading a connected field resolves its nominal identity to the Sil spelling
for that identity. An actor-like payload instead starts with a byte[32]. -/
def LoweredBase (api : Model M) (model : M) (active : Active)
    (base : Base) (actual : SilBase) (leading : List Dimension) : Prop :=
  match base with
  | .Plain expected => actual = expected ∧ expected ≠ .Tuple ∧ leading = []
  | .Bytes32 => actual = .Byte ∧ leading = [.Fixed 32#usize]
  | .Connected source =>
    ∃ count spelling, api.source_count model = .ok count ∧ source.val < count.val ∧
      actual = .Custom spelling ∧ leading = [] ∧
      ((Aliased api model active source ∧ spelling = stateName) ∨
        (¬ Aliased api model active source ∧ api.source_name model source = .ok spelling))

def FieldMatches (sil : Syntax A S F D) (api : Model M) (a : A) (model : M)
    (active : Active) (spelling : Slice U8) (ty : FieldType) (field : F) : Prop :=
  ∃ base dims leading, sil.field a field = .ok (spelling, base, dims) ∧
    LoweredBase api model active ty.base base leading ∧
    List.Forall₂ (fun dim expected => expected ≠ .Constant ∧ sil.dimension a dim = .ok expected)
      dims.val (leading ++ ty.array.toList)

abbrev Field := Slice U8 × FieldType

/-- A list of required fields occupies exactly the given retained range. -/
inductive FieldRange (rel : Field → F → Prop) (actual : Slice F) :
    Nat → Nat → List Field → Prop where
  | done : FieldRange rel actual stop stop []
  | next :
      actual.val[start]? = some field → rel expected field →
      FieldRange rel actual (start + 1) stop rest →
      FieldRange rel actual start stop (expected :: rest)

def authoredField (field : SourceField) : Option Field :=
  match field.digest with
  | some child => some (field.name, ⟨.Connected child, none⟩)
  | none => if field.virtual_slot then none else some (field.name, field.ty)

def AuthoredFields (api : Model M) (model : M) (source : Usize) (expected : List Field) : Prop :=
  ∃ count fields, api.storage_count model source = .ok count ∧
    Rows (api.storage_field model source) 0 count.val fields ∧
    expected = fields.filterMap authoredField

def PhysicalItem (sil : Syntax A S F D) (api : Model M) (a : A) (model : M)
    (active : Active) (target : Usize) (item : S) : Prop :=
  ∃ count fields actual,
    api.physical_count model target = .ok count ∧
    Rows (api.physical_field model target) 0 count.val fields ∧
    sil.fields a item = .ok actual ∧
    FieldRange (fun (spelling, ty) => FieldMatches sil api a model active spelling ty)
      actual 0 actual.val.length
      (((fields.filter (·.generated)) ++ (fields.filter (! ·.generated))).map
        (fun field => (field.name, field.ty)))


def NamedAt (sil : Syntax A S F D) (a : A) (structs : Slice S)
    (position : Nat) (spelling : Slice U8) (item : S) : Prop :=
  structs.val[position]? = some item ∧ sil.name a item = .ok spelling

def NoName (sil : Syntax A S F D) (a : A) (structs : Slice S)
    (start stop : Nat) (spelling : Slice U8) : Prop :=
  ∀ j item, start ≤ j → j < stop → ¬ NamedAt sil a structs j spelling item

/-- A source identity either uses the implicit State, has no authored fields,
or occupies the next position with its exact authored field sequence. -/
def AuthoredVisit (sil : Syntax A S F D) (api : Model M) (a : A) (model : M)
    (active : Active) (structs : Slice S) (source : Usize) (start stop : Nat) : Prop :=
  ∃ decl, api.source model source = .ok decl ∧
    ((Aliased api model active source ∧ decl.planned = .State ∧ stop = start) ∨
     (¬ Aliased api model active source ∧ decl.planned = .Source source ∧
      ((AuthoredFields api model source [] ∧ stop = start) ∨
       ∃ spelling item actual expected, api.source_name model source = .ok spelling ∧
         NamedAt sil a structs start spelling item ∧ NoName sil a structs 0 start spelling ∧
         sil.fields a item = .ok actual ∧ AuthoredFields api model source expected ∧ expected ≠ [] ∧
         FieldRange (fun (key, ty) => FieldMatches sil api a model active key ty)
           actual 0 actual.val.length expected ∧ stop = start + 1)))

def schedule (app declarations : Slice Usize) (count : Nat) : List Nat :=
  (app.val.map UScalar.val ++ declarations.val.map UScalar.val) ++ List.range count

/-- First occurrences in the source schedule consume the authored prefix.
The nominal-table suffix of the schedule includes every source identity. -/
inductive AuthoredOrder (visit : Usize → Nat → Nat → Prop) :
    List Nat → List Nat → Nat → Nat → Prop where
  | done : AuthoredOrder visit seen [] stop stop
  | alreadyVisited :
      source ∈ seen → AuthoredOrder visit seen rest start stop →
      AuthoredOrder visit seen (source :: rest) start stop
  | first {index : Nat} (source : Usize) :
      source.val = index → index ∉ seen → visit source start mid →
      AuthoredOrder visit (index :: seen) rest mid stop →
      AuthoredOrder visit seen (index :: rest) start stop


def NameRead (api : Model M) (model : M) (nominal : Name) (spelling : Slice U8) : Prop :=
  match nominal with
  | .Source source => api.source_name model source = .ok spelling
  | .Storage source => api.storage_name model source = .ok spelling
  | .Target target => api.target_name model target = .ok spelling

/-- Shared physical names can reuse a layout when field identities and
encodings agree at every position. -/
def Compatible (api : Model M) (model : M) (left right : Usize) : Prop :=
  ∃ count, api.physical_count model left = .ok count ∧ api.physical_count model right = .ok count ∧
    ∀ index : Usize, index.val < count.val → ∃ lhs rhs,
      api.physical_field model left index = .ok lhs ∧ api.physical_field model right index = .ok rhs ∧
      lhs.identity = rhs.identity ∧ lhs.encoding = rhs.encoding

def NoEarlierUse (api : Model M) (model : M) (needed : List PhysicalUse)
    (stop : Nat) (spelling : Slice U8) : Prop :=
  ∀ j use, j < stop → needed[j]? = some use → ¬ NameRead api model use.name spelling

/-- A physical use resolves to an authored declaration, a first physical
declaration with the full layout, or a compatible preceding use of its name. -/
def PhysicalVisit (sil : Syntax A S F D) (api : Model M) (a : A) (model : M)
    (active : Active) (structs : Slice S) (authoredEnd : Nat) (needed : List PhysicalUse)
    (index : Nat) (use : PhysicalUse) (fresh : Option Nat) : Prop :=
  ∃ spelling, NameRead api model use.name spelling ∧ spelling.val ≠ [] ∧
    match fresh with
    | none =>
      (∃ j item, j < authoredEnd ∧ NamedAt sil a structs j spelling item) ∨
      (∃ j earlier, j < index ∧ needed[j]? = some earlier ∧
        NameRead api model earlier.name spelling ∧ Compatible api model use.layout earlier.layout)
    | some j =>
      authoredEnd ≤ j ∧ NoEarlierUse api model needed index spelling ∧
      NoName sil a structs 0 authoredEnd spelling ∧
      ∃ item, NamedAt sil a structs j spelling item ∧ PhysicalItem sil api a model active use.layout item

/-- Every named use has one retained declaration. A physical declaration
supplies the checked field sequence for the same layout or a compatible
representative. An authored declaration supplies its own nominal type. -/
def PhysicalResolved (sil : Syntax A S F D) (api : Model M) (a : A) (model : M)
    (active : Active) (structs : Slice S) (authoredEnd : Nat) (use : PhysicalUse) : Prop :=
  ∃ pos spelling item, NameRead api model use.name spelling ∧ NamedAt sil a structs pos spelling item ∧
    (pos < authoredEnd ∨ ∃ target, (use.layout = target ∨ Compatible api model use.layout target) ∧
      PhysicalItem sil api a model active target item)

inductive PhysicalOrder (visit : Nat → PhysicalUse → Option Nat → Prop) :
    Nat → List PhysicalUse → List Nat → Prop where
  | done : PhysicalOrder visit index [] []
  | next :
      visit index use fresh →
      PhysicalOrder visit (index + 1) rest positions →
      PhysicalOrder visit index (use :: rest) (fresh.toList ++ positions)

def inputNeed (target : Usize) (repr : Representation) : Option PhysicalUse :=
  match repr with
  | .State => none
  | .Source source => some ⟨.Source source, target⟩
  | .Storage source => some ⟨.Storage source, target⟩
  | .Target id => some ⟨.Target id, target⟩

def outputNeed (output : Output) : Option PhysicalUse :=
  match output.planned with
  | .State | .Source _ => none
  | .Storage source => some ⟨.Storage source, output.canonical⟩
  | .Target id => some ⟨.Target id, output.canonical⟩

def Generated (api : Model M) (model : M) (target : Usize) : Prop :=
  ∃ count index field, api.physical_count model target = .ok count ∧ index.val < count.val ∧
    api.physical_field model target index = .ok field ∧ field.generated = true

/-- Non-active targets use a dedicated generated layout, an authored
identity layout, or a storage layout according to their source fields. -/
def RepresentationFor (api : Model M) (model : M) (target : Usize) (repr : Representation) : Prop :=
  ∃ active, api.active model = .ok active ∧
    if target = active then repr = .State
    else (Generated api model target ∧ repr = .Target target) ∨
      (¬ Generated api model target ∧
       ∃ layout count, api.target model target = .ok layout ∧
         api.source_count model = .ok count ∧ layout.source.val < count.val ∧
         ((Identity api model layout.source ∧ repr = .Source layout.source) ∨
          (¬ Identity api model layout.source ∧ repr = .Storage layout.source)))

def InputDemand (api : Model M) (model : M) (input : Input) (needed : Option PhysicalUse) : Prop :=
  ∃ count, api.target_count model = .ok count ∧ input.target.val < count.val ∧
    if input.fixed_script then api.physical_count model input.target = .ok 0#usize ∧ needed = none
    else ∃ target, api.target model input.target = .ok target ∧
      RepresentationFor api model input.target target.planned ∧ needed = inputNeed input.target target.planned

def OutputDemand (api : Model M) (model : M) (output : Output) (needed : Option PhysicalUse) : Prop :=
  ∃ count target, api.target_count model = .ok count ∧
    output.target.val < count.val ∧ output.canonical.val < count.val ∧
    api.target model output.target = .ok target ∧ output.canonical = target.first_variant.getD output.target ∧
    Compatible api model output.target output.canonical ∧ needed = outputNeed output ∧
    ∃ active, api.active model = .ok active ∧
      ((Compatible api model output.target active ∧ output.planned = .State) ∨
       (¬ Compatible api model output.target active ∧ RepresentationFor api model output.canonical output.planned))

def UseDemand (api : Model M) (model : M) (use : OutputUse) (needed : Option PhysicalUse) : Prop :=
  match use with
  | .Planned output => OutputDemand api model output needed
  | .Constructed target current fixed output =>
    if current && fixed then
      ∃ count, api.target_count model = .ok count ∧ target.val < count.val ∧
        api.physical_count model target = .ok 0#usize ∧ needed = none
    else ∃ plan, output = some plan ∧ target = plan.target ∧ OutputDemand api model plan needed

/-- Inputs and outputs each contribute zero or one named requirement in
reader order. Outputs may use the implicit State or the authored prefix. -/
inductive Demands (relation : α → Option PhysicalUse → Prop) : List α → List PhysicalUse → Prop where
  | done : Demands relation [] []
  | next : relation item need → Demands relation rest needed →
      Demands relation (item :: rest) (need.toList ++ needed)


def PhysicalNamesSorted (sil : Syntax A S F D) (a : A) (structs : Slice S) (start : Nat) : Prop :=
  ∀ index : Usize, start < index.val → index.val < structs.val.length →
    ∃ lhs rhs left right, NamedAt sil a structs (index.val - 1) left lhs ∧
      NamedAt sil a structs index.val right rhs ∧ List.Lex (· < ·) left.val right.val

/-- The retained structs consist of an authored prefix and named physical
declarations. Source resolution, name allocation and the primitive type
categories are supplied by the model and Sil readers. -/
def Verified (sil : Syntax A S F D) (api : Model M) (a : A) (model : M)
    (structs : Slice S) : Prop :=
  ∃ activeTarget targetCount activeLayout sourceCount active app declarations authoredEnd
      inputs outputCount outputs inputNames outputNames positions,
    api.active model = .ok activeTarget ∧
    api.target_count model = .ok targetCount ∧ activeTarget.val < targetCount.val ∧
    api.target model activeTarget = .ok activeLayout ∧ activeLayout.planned = .State ∧
    active.source = activeLayout.source ∧ api.active_source model = .ok active.source ∧
    api.source_count model = .ok sourceCount ∧ active.source.val < sourceCount.val ∧
    (active.augmented = true ↔ Generated api model activeTarget) ∧
    api.app_state_order model = .ok app ∧ api.declaration_order model = .ok declarations ∧
    AuthoredOrder (AuthoredVisit sil api a model active structs) []
      (schedule app declarations sourceCount.val) 0 authoredEnd ∧
    api.inputs model = .ok inputs ∧ Demands (InputDemand api model) inputs.val inputNames ∧
    api.output_count model = .ok outputCount ∧ Rows (api.output model) 0 outputCount.val outputs ∧
    Demands (UseDemand api model) outputs outputNames ∧
    PhysicalOrder (PhysicalVisit sil api a model active structs authoredEnd (inputNames ++ outputNames))
      0 (inputNames ++ outputNames) positions ∧
    PhysicalNamesSorted sil a structs authoredEnd ∧
    authoredEnd ≤ structs.val.length ∧
    ∀ pos, pos ∈ positions ↔ authoredEnd ≤ pos ∧ pos < structs.val.length

end Schema
