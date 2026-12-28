import Validator

open Aeneas Aeneas.Std Validator
open Validator.check.shell

namespace Shell

/-! These predicates concern the extracted reader records. Source identities,
route cuts, and the resolution of each storage declaration are inputs. The
predicates compare that input to the retained Sil, physical plan, and artifact
at their corresponding positions. -/

open Classical
noncomputable section

/-- Byte spelling of the ASCII literals used in this specification. -/
def bytes (s : String) : List U8 :=
  s.toList.map fun c => U8.ofNat (c.toNat % 256) (by change _ ≤ 255; omega)

def byteField (len : Usize) (ty : SourceType) : Prop :=
  ty.name.val = bytes "byte" ∧ ty.dim = .Fixed len ∧ ty.actor_state = none

def addressType (ty : SourceType) : Prop :=
  ty.name.val = bytes "cov_id" ∨ ty.name.val = bytes "p2sh"

def handleType (ty : SourceType) : Prop :=
  ty.name.val = bytes "actor_type" ∧ ty.dim = .Scalar ∧ ty.actor_state.isSome = true

def builtinType (key : List U8) : Prop :=
  key ∈ (["int", "temporal", "bool", "byte", "string", "pubkey", "sig", "datasig"] :
    List String).map bytes

/-- Addresses and actor handles occupy 32 bytes per element. The other
types preserve the source dimension and distinguish builtin and named types. -/
def Lowered (source : SourceType) (sil : SilType) : Prop :=
  if handleType source ∨ addressType source then
    sil.base.val = bytes "byte" ∧ sil.builtin = true ∧
      sil.inner = .Fixed 32#usize ∧ sil.outer = source.dim
  else
    sil.base = source.name ∧ (sil.builtin = true ↔ builtinType source.name.val) ∧
      sil.inner = source.dim ∧ sil.outer = .Scalar

/-- Position-wise coverage for the entire expected list. The offset is the
start of this list in the enclosing object. -/
def Covers (expected : List α) (actual : List β) (offset : Nat) (p : α → β → Prop) : Prop :=
  ∀ i, i < expected.length →
    ∃ e a, expected[i]? = some e ∧ actual[offset + i]? = some a ∧ p e a

def ActorIdentity (actor : ActorId) (key : alloc.vec.Vec U8) : Prop :=
  actor.resolved = key ∧ actor.label = key

def GeneratedIdentity (source : Source) (role : Role) (id : GeneratedId) : Prop :=
  match role, id with
  | .Template key, .Template actor => ActorIdentity actor key
  | .Digest family, .Digest app actual => app = source.app ∧ actual = family
  | .Table i, .Table app family actors =>
    ∃ f, source.families.val[i.val]? = some f ∧ app = source.app ∧ family = f.id ∧
      actors.val.length = f.table.val.length ∧ Covers f.table.val actors.val 0 (fun n a =>
        ActorIdentity a n)
  | _, _ => False

/-! Source routing determines the generated prefix in four ordered groups.
The read-side view keeps slot identity, name, and packed width together. -/

inductive RoutingRole where
  | template (actor : List U8)
  | digest (family : List U8)
  | table (familyIndex : Nat)

structure RoutingField where
  role : RoutingRole
  key : List U8
  bytes : Nat

def routingField (g : Generated) : RoutingField :=
  ⟨(match g.role with
    | .Template actor => .template actor.val
    | .Digest family => .digest family.val
    | .Table i => .table i.val), g.name.val, g.len.val⟩

def routeName (stem : List U8) (suffix : String) : List U8 :=
  bytes "gen__" ++ stem ++ bytes suffix

def actorIn (members : List Actor) (key : List U8) : Bool :=
  members.any fun actor => decide (actor.name.val = key)

def familyIndex (families : List Family) (id : List U8) : Option Nat :=
  families.findIdx? fun family => decide (family.id.val = id)

def ownerIndex (source : Source) : Option Nat :=
  source.families.val.findIdx? fun family => actorIn family.members.val source.actor.val

def templateField (actor : Actor) : RoutingField :=
  ⟨.template actor.name.val, routeName actor.stem.val "_template", 32⟩

def directTemplate (source : Source) (owner : Option Nat) (leaf : Leaf) : Option RoutingField :=
  match leaf with
  | .Actor actor =>
    match owner.bind (fun i => source.families.val[i]?) with
    | some family =>
      if actorIn family.members.val actor.name.val then none else some (templateField actor)
    | none => some (templateField actor)
  | .Family _ => none

def digestField (source : Source) (owner : Option Nat) (leaf : Leaf) : Option RoutingField :=
  match leaf with
  | .Actor _ => none
  | .Family id =>
    match familyIndex source.families.val id.val with
    | none => none
    | some i =>
      if owner = some i then none
      else source.families.val[i]?.map fun family =>
        ⟨.digest id.val, routeName family.stem.val "_routes_digest", 32⟩

def familyTemplate (family : Family) (actor : Actor) : Option RoutingField :=
  if family.table.val.any (fun n => decide (n.val = actor.name.val)) then none
  else some (templateField actor)

def ownFields (source : Source) (owner : Option Nat) : List RoutingField :=
  match owner with
  | none => []
  | some i =>
    match source.families.val[i]? with
    | none => []
    | some family =>
      family.members.val.filterMap (familyTemplate family) ++
        [⟨.table i, routeName family.stem.val "_routes", family.table.val.length * 32⟩]

def RoutingPrefix (source : Source) (headFields : List Generated) : Prop :=
  (∀ id, Leaf.Family id ∈ source.leaves.val → (familyIndex source.families.val id.val).isSome = true) ∧
  let owner := ownerIndex source
  headFields.map routingField =
    source.leaves.val.filterMap (directTemplate source owner) ++
    source.leaves.val.filterMap (digestField source owner) ++
    ownFields source owner

def StorageIdentity (source : Source) (field : SourceField) (id : layout.StorageFieldId) : Prop :=
  id.state = source.storage ∧ id.field = field.name

def AuthoredIdentity (source : Source) (field : SourceField) (id : layout.SourceFieldId) : Prop :=
  id.state = source.state ∧ id.field = field.name

def initializerName (generated : Bool) (key : List U8) : List U8 :=
  if generated then bytes "gen__init_" ++ key.drop 5 else bytes "init_" ++ key

def ConstructorSlot (contract : Contract) (i : Nat) (generated : Bool)
    (key : List U8) (ty : SourceType) : Prop :=
  ∃ param field sil init,
    contract.params.val[i]? = some param ∧ contract.fields.val[i]? = some field ∧
    Lowered ty sil ∧ param.ty = some sil ∧ field.declaration.ty = some sil ∧
    field.declaration.name.val = key ∧ param.name.val = initializerName generated key ∧
    field.initializer = some init ∧ init = param.name

/-- Decimal ASCII with exactly the requested width, descending by place. -/
def decimalDigits (value : Nat) : Nat → List U8
  | 0 => []
  | width + 1 =>
    let place := 10 ^ width
    let digit := value / place % 10
    U8.ofNat (48 + digit) (by
      have bound := Nat.mod_lt (value / place) (by decide : 0 < 10)
      change _ ≤ 255
      omega) :: decimalDigits (value % place) width

/-- Physical layout spells scalar handles and addresses as byte[32].
Other types keep the source name and use their source dimension.
Fixed dimensions are written in decimal with no redundant leading zero. -/
def LayoutSpelling (ty : SourceType) (spelling : List U8) : Prop :=
  if handleType ty ∨ (ty.dim = .Scalar ∧ addressType ty) then
    spelling = bytes "byte[32]"
  else
    match ty.dim with
    | .Scalar => spelling = ty.name.val
    | .Dynamic => spelling = ty.name.val ++ bytes "[]"
    | .Fixed len =>
      ∃ places : Nat, (places = 0 ∨ 10 ^ places ≤ len.val) ∧ len.val < 10 ^ (places + 1) ∧
        spelling = ty.name.val ++ bytes "[" ++ decimalDigits len.val (places + 1) ++ bytes "]"

def PhysicalSlot (actual : PhysicalField) (key : alloc.vec.Vec U8)
    (ty : SourceType) (len : Usize) : Prop :=
  actual.name = key ∧ actual.ty = ty ∧ actual.packed_len = len ∧
  LayoutSpelling ty actual.spelling.val

def GeneratedSlot (source : Source) (contract : Contract) (i : Nat)
    (expected : Generated) (actual : PhysicalField) : Prop :=
  ∃ id, actual.id = .Generated id ∧ GeneratedIdentity source expected.role id ∧
    byteField expected.len actual.ty ∧ PhysicalSlot actual expected.name actual.ty expected.len ∧
    ConstructorSlot contract i true expected.name.val actual.ty

def StorageSlot (source : Source) (contract : Contract) (i : Nat)
    (expected : SourceField) (actual : PhysicalField) : Prop :=
  ∃ id, actual.id = .Storage id ∧ StorageIdentity source expected id ∧
    PhysicalSlot actual expected.name expected.ty expected.packed_len ∧
    ConstructorSlot contract i false expected.name.val expected.ty

def Stored (source : Source) (expected : SourceField) (stored : layout.StorageField) : Prop :=
  StorageIdentity source expected stored.id ∧
    stored.ty = expected.ty ∧ stored.packed_len = expected.packed_len

def Projection (source : Source) (expected : SourceField) (projection : layout.StorageMap) : Prop :=
  StorageIdentity source expected projection.storage ∧
  ∃ id, projection.physical = .Storage id ∧ StorageIdentity source expected id

def digestOf (source : Source) (field : SourceField) : Option Digest :=
  source.digests.bind fun digests => digests.val.find? fun d => decide (d.field.val = field.name.val)

def LoweringSlot (source : Source) (field : SourceField) (slot : layout.Lowering) : Prop :=
  match digestOf source field, slot with
  | some digest, .Digest authored stored memory =>
    field.virtual_slot = true ∧ AuthoredIdentity source field authored ∧
      StorageIdentity source field stored ∧ memory = digest.state
  | none, .Virtual stored =>
    field.virtual_slot = true ∧ StorageIdentity source field stored
  | none, .Identity authored stored =>
    field.virtual_slot = false ∧ AuthoredIdentity source field authored ∧ StorageIdentity source field stored
  | _, _ => False

def AuthoredSlot (source : Source) (field : SourceField) (slot : layout.SourceSchemaField) : Prop :=
  AuthoredIdentity source field slot.id ∧
    match digestOf source field with
    | some digest => slot.ty.name = digest.authored_type ∧ slot.ty.dim = .Scalar ∧ slot.ty.actor_state = none
    | none => slot.ty = field.ty

def hasAuthoredSlot (source : Source) (field : SourceField) : Bool :=
  (digestOf source field).isSome || !field.virtual_slot

def AuthoredLayout (source : Source) (plan : layout.SourceLayout) : Prop :=
  ∃ mapping,
    (match plan.source_relation with
    | .Identity m => m = mapping ∧ source.digests = none ∧
        ∀ f ∈ source.fields.val, f.virtual_slot = false
    | .Expanded m => m = mapping ∧ source.digests.isSome = true
    | .Abstract m => m = mapping ∧ source.digests = none ∧
        ∃ f ∈ source.fields.val, f.virtual_slot = true) ∧
    mapping.val.length = source.fields.val.length ∧
    Covers source.fields.val mapping.val 0 (LoweringSlot source) ∧
    let authored := source.fields.val.filter (hasAuthoredSlot source)
    plan.source_fields.val.length = authored.length ∧
      Covers authored plan.source_fields.val 0 (AuthoredSlot source)

def LayoutVerified (source : Source) (headFields : List Generated) (plan : layout.SourceLayout) : Prop :=
  ActorIdentity plan.actor source.actor ∧ plan.state = source.state ∧
    plan.storage = source.storage ∧ plan.storage_binding = source.storage ∧
    (match plan.generated with
     | none => headFields = []
     | some ids => headFields ≠ [] ∧ ids.val.length = headFields.length ∧
         Covers headFields ids.val 0 (fun e => GeneratedIdentity source e.role)) ∧
    plan.storage_fields.val.length = source.fields.val.length ∧
    plan.storage_map.val.length = source.fields.val.length ∧
    Covers source.fields.val plan.storage_fields.val 0 (Stored source) ∧
    Covers source.fields.val plan.storage_map.val 0 (Projection source) ∧
    AuthoredLayout source plan

/-- The source-only routing recipe fixes a common ordered prefix. All
constructor and data-field positions are covered by the prefix and storage
suffix, whose total length is exact. -/
structure ContractVerified (source : Source) (headFields : List Generated)
    (physical : Slice PhysicalField) (contract : Contract) : Prop where
  key : contract.name = source.actor
  pragma : ∃ lang version, contract.pragma = some (lang, version) ∧
    lang.val = bytes "silverscript" ∧ version.val = bytes "^0.1.0"
  physicalCount : physical.val.length = headFields.length + source.fields.val.length
  parameterCount : contract.params.val.length = physical.val.length
  fieldCount : contract.fields.val.length = physical.val.length
  generated : ∀ i, i < headFields.length →
    ∃ e a, headFields[i]? = some e ∧ physical.val[i]? = some a ∧ GeneratedSlot source contract i e a
  storage : ∀ i, i < source.fields.val.length →
    ∃ e a, source.fields.val[i]? = some e ∧ physical.val[headFields.length + i]? = some a ∧
      StorageSlot source contract (headFields.length + i) e a

open Validator.check.shell.artifact

def Wire (ty : SourceType) (wire : Option WireType) : Prop :=
  ∃ w, wire = some w ∧ Lowered ty w.ty ∧
    (w.packed_bytes = true ↔ w.ty.builtin = true ∧ w.ty.base.val = bytes "byte" ∧ w.ty.inner ≠ .Scalar)

def SchemaSlot (source : SourceField) (actual : SchemaField) : Prop :=
  actual.field.name = source.name ∧ Wire source.resolved_ty actual.field.ty ∧
    actual.virtual_slot = source.virtual_slot ∧
    (if addressType source.resolved_ty ∨ handleType source.resolved_ty
     then actual.source_type = some source.resolved_ty else actual.source_type = none)

def RuntimeIdentity (source : Source) (role : Role) (actual : RuntimeRole) : Prop :=
  match role, actual with
  | .Template key, .Template a => a = key
  | .Digest id, .Digest a => a = id
  | .Table i, .Table table =>
    ∃ f, source.families.val[i.val]? = some f ∧ table = f.table
  | _, _ => False

/-- Expansion retains the nominal storage identity and the ordered digest pairs. -/
def ExpansionVerified (source : Source) (actual : Option Expansion) : Prop :=
  match source.digests, actual with
  | none, none => True
  | some digests, some expansion =>
    expansion.base = source.storage ∧ expansion.digests.val = digests.val.map (fun d => (d.field, d.state))
  | _, _ => False

def RuntimePlanVerified (source : Source) (headFields : List Generated)
    (plan : Option RuntimePlan) : Prop :=
  match plan with
  | none => headFields = []
  | some p => headFields ≠ [] ∧ p.source = source.state ∧
      p.fields.val.length = headFields.length ∧ Covers headFields p.fields.val 0
        (fun e a => a.name = e.name ∧ RuntimeIdentity source e.role a.role)

/-- At the same index, retained constructor and artifact runtime describe
the same field and give it the same Sil type. -/
def RuntimeFieldAgreement (contract : Contract) (i : Nat) (actual : ArtifactField) : Prop :=
  ∃ param member wire,
    contract.params.val[i]? = some param ∧ contract.fields.val[i]? = some member ∧
    actual.ty = some wire ∧ param.ty = some wire.ty ∧ member.declaration.ty = some wire.ty ∧
    member.declaration.name = actual.name

structure ArtifactVerified (source : Source) (headFields : List Generated)
    (artifact : Artifact) : Prop where
  state : artifact.state = source.state
  contract : artifact.contract = source.actor
  schemaCount : artifact.schema_fields.val.length = source.fields.val.length
  storageCount : artifact.storage_fields.val.length = source.fields.val.length
  schema : Covers source.fields.val artifact.schema_fields.val 0 SchemaSlot
  storage : Covers source.fields.val artifact.storage_fields.val 0 SchemaSlot
  expansion : ExpansionVerified source artifact.expansion
  runtimeSource : artifact.runtime_source.val = bytes "State"
  runtimeCount : artifact.runtime_fields.val.length = headFields.length + source.fields.val.length
  runtimeGenerated : Covers headFields artifact.runtime_fields.val 0 (fun e a =>
    a.name = e.name ∧ ∃ ty, byteField e.len ty ∧ Wire ty a.ty)
  runtimeStorage : Covers source.fields.val artifact.runtime_fields.val headFields.length (fun e a =>
    a.name = e.name ∧ Wire e.ty a.ty)
  runtimePlan : RuntimePlanVerified source headFields artifact.runtime_plan
  handleActor : artifact.handle.actor = source.actor
  handleContract : artifact.handle.contract = source.actor
  handleState : artifact.handle.state = source.storage
  handleFields : artifact.handle.context_fields.val = headFields.map Generated.name

end
end Shell
