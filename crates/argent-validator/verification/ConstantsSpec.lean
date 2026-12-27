import Validator

open Aeneas Aeneas.Std Validator Validator.check.constants

namespace ConstantsSpec

variable {Id : Type _}

/-!
The retained reader supplies the ordered declarations. The source reader
supplies resolved uses and names, including the linked template hash and
script key obtained during binding.
-/

abbrev Bytes := List U8

def byteName : Bytes := [98#u8, 121#u8, 116#u8, 101#u8]
def intName : Bytes := [105#u8, 110#u8, 116#u8]
def covIdName : Bytes := [99#u8, 111#u8, 118#u8, 95#u8, 105#u8, 100#u8]
def p2shName : Bytes := [112#u8, 50#u8, 115#u8, 104#u8]

structure TypeView where
  base : Bytes
  builtin : Bool
  dims : List Dim

def typeView (ty : Validator.check.constants.Type) : TypeView :=
  ⟨ty.base.val, ty.builtin, ty.dims.val⟩

/-- Nominal handles lower to 32 bytes, preserving outer dimensions. A
resolved state type takes precedence over the authored spelling. -/
def sharedType (source : Shared Id E) : TypeView :=
  match source.state with
  | some state => ⟨state.name.val, false, state.dim.toList⟩
  | none =>
    let ty := typeView source.authored_type
    if source.actor_handle = true ∨
        (ty.builtin = false ∧ (ty.base = covIdName ∨ ty.base = p2shName)) then
      ⟨byteName, true, .Fixed 32#usize :: ty.dims⟩
    else if source.actor_enum then
      ⟨intName, true, ty.dims⟩
    else ty

/-- The reader must observe a fixed byte array, with a byte literal at each
element position and the specified payload in order. -/
def ByteLiteral (sil : ast.Sil A S E) (a : A) (expr : E) (payload : Bytes) : Prop :=
  ∃ (size : Usize) (values : Slice E),
    sil.expr a expr = .ok (.Array (.FixedBytes size) values) ∧
    size.val = payload.length ∧ List.Forall₂
      (fun child byte => sil.expr a child = .ok (.Byte byte)) values.val payload

def ByteConstant (sil : ast.Sil A S E) (a : A) (actual : Constant E)
    (label payload : Bytes) : Prop :=
  actual.name.val = label ∧
  (∃ width : Usize, width.val = payload.length ∧
    typeView actual.ty = ⟨byteName, true, [.Fixed width]⟩) ∧
  ByteLiteral sil a actual.expr payload

open Validator.check.terms

def widthName : Bytes := byteName ++ [91#u8, 51#u8, 50#u8, 93#u8]
def castPrefix : Bytes := [95#u8, 95#u8, 97#u8, 115#u8, 95#u8, 99#u8, 97#u8, 115#u8, 116#u8, 95#u8]

def referenceName (reference : expression.Reference) (raw : Bytes) : Bytes :=
  match reference with
  | .Name label | .EnumType label => label.val
  | _ => raw

def isBuiltinReference : expression.Reference → Bool
  | .Builtin => true
  | _ => false

def castName (cast : expression.Cast) (raw : Bytes) : Bytes :=
  match cast with
  | .P2sh => widthName
  | .BoundType spelling => castPrefix ++ spelling.val
  | .Unchanged => raw

def ReferenceName (resolve : expression.Resolution R E Id) (r : R) (id : Id) (source : E)
    (raw target : Bytes) : Prop :=
  ∃ reference, resolve.reference r id source = .ok reference ∧ target = referenceName reference raw

def CallName (resolve : expression.Resolution R E Id) (r : R) (id : Id) (source : E)
    (head : Head) (target : Bytes) : Prop :=
  ∃ reference, resolve.reference r id source = .ok reference ∧
    if isBuiltinReference reference = true ∧ head.arity = 1#usize ∧
        (head.name.val = covIdName ∨ head.name.val = p2shName) then
      target = widthName
    else if head.name.val.take castPrefix.length = castPrefix then
      ∃ cast, resolve.cast r id source = .ok cast ∧ target = castName cast head.name.val
    else target = referenceName reference head.name.val

def ExpressionName (resolve : expression.Resolution R E Id) (r : R) (id : Id)
    (source : E) (head : Head) (target : Bytes) : Prop :=
  match head.kind with
  | .Struct => ∃ state, resolve.state_type r id source = .ok state ∧
      target = (state.map alloc.vec.Vec.val).getD head.name.val
  | .New => ∃ state, resolve.state_type r id source = .ok state ∧
      match state with
      | some label => target = label.val
      | none => ReferenceName resolve r id source head.name.val target
  | .Call => CallName resolve r id source head target
  | .Ident | .Field => ReferenceName resolve r id source head.name.val target
  | _ => target = head.name.val

def DimensionMatches (resolve : expression.Resolution R E Id) (r : R) (id : Id)
    (source : E) (i : Usize) (expected actual : Dim) : Prop :=
  match expected with
  | .Constant _ => ∃ bound, resolve.dimension r id source i = .ok bound ∧
      actual = (bound.map Dim.Constant).getD expected
  | _ => actual = expected

def ArrayStateBase (resolve : expression.Resolution R E Id) (r : R) (id : Id) (source : E)
    (authored retained : Validator.check.constants.Type) (extra : List Dim) : Prop :=
  ∃ state, resolve.state_type r id source = .ok state ∧ extra = [] ∧
    retained.builtin = (if state.isSome then false else authored.builtin) ∧
    retained.base.val = (state.map alloc.vec.Vec.val).getD authored.base.val

def ArrayBase (resolve : expression.Resolution R E Id) (r : R) (id : Id) (source : E)
    (authored retained : Validator.check.constants.Type) (extra : List Dim) : Prop :=
  if authored.builtin = false ∧ authored.base.val = p2shName then
    ∃ builtin, resolve.array_builtin r id source = .ok builtin ∧
      if builtin then retained.builtin = true ∧ retained.base.val = byteName ∧ extra = [.Fixed 32#usize]
      else ArrayStateBase resolve r id source authored retained extra
  else ArrayStateBase resolve r id source authored retained extra

def ArrayMatches (api : Syntax A C T S E) (resolve : expression.Resolution R E Id)
    (a : A) (r : R) (id : Id) (source target : E) : Prop :=
  ∃ sourceType targetType authored retained extra,
    api.termsTreeInst.array_type a source = .ok (some sourceType) ∧
    api.termsTreeInst.array_type a target = .ok (some targetType) ∧
    api.type_view a sourceType = .ok (some authored) ∧
    api.type_view a targetType = .ok (some retained) ∧
    ArrayBase resolve r id source authored retained extra ∧
    retained.dims.val.take extra.length = extra ∧
    retained.dims.val.length = extra.length + authored.dims.val.length ∧
    ∀ (i : Usize) (expected : Dim), authored.dims.val[i.val]? = some expected →
      ∃ actual, retained.dims.val[extra.length + i.val]? = some actual ∧
        DimensionMatches resolve r id source i expected actual

def IsEnumType (tree : Tree A T S E) (resolve : expression.Resolution R E Id)
    (a : A) (r : R) (id : Id) (indexed : E) : Prop :=
  ∃ head label, tree.head a indexed = .ok head ∧ head.kind = .Ident ∧
    resolve.reference r id indexed = .ok (.EnumType label)

def PreservedHead (tree : Tree A T S E) (resolve : expression.Resolution R E Id)
    (a : A) (r : R) (id : Id) (source : E) (head : Head) : Prop :=
  match head.kind with
  | .Index => ∃ indexed, tree.child a source 0#usize = .ok (some indexed) ∧
      ¬ IsEnumType tree resolve a r id indexed.2
  | .Ident => ∃ reference, resolve.reference r id source = .ok reference ∧
      ∀ ordinal, reference ≠ .EnumVariant ordinal
  | _ => True

mutual

/-- Resolve identifiers, enum ordinals and type spellings at their original
source sites, and compare the resulting node and every ordered child. -/
inductive ExpressionMatches (api : Syntax A C T S E) (resolve : expression.Resolution R E Id)
    (a : A) (r : R) (id : Id) : E → E → Prop where
  | node {source target sh th} :
      api.termsTreeInst.head a source = .ok sh → api.termsTreeInst.head a target = .ok th →
      PreservedHead api.termsTreeInst resolve a r id source sh →
      sh.kind = th.kind → sh.number = th.number → sh.arity = th.arity →
      ExpressionName resolve r id source sh th.name.val →
      (sh.kind = .Array → ArrayMatches api resolve a r id source target) →
      ChildrenMatch api resolve a r id source target sh.arity.val 0 →
      ExpressionMatches api resolve a r id source target
  | enumOrdinal {source target sh th ordinal} :
      api.termsTreeInst.head a source = .ok sh → sh.kind = .Ident →
      resolve.reference r id source = .ok (.EnumVariant ordinal) →
      api.termsTreeInst.head a target = .ok th →
      th.kind = .Int → th.arity = 0#usize → th.number = ordinal →
      ExpressionMatches api resolve a r id source target
  | enumIndex {source target sh indexed index} :
      api.termsTreeInst.head a source = .ok sh → sh.kind = .Index →
      api.termsTreeInst.child a source 0#usize = .ok (some indexed) →
      IsEnumType api.termsTreeInst resolve a r id indexed.2 →
      api.termsTreeInst.child a source 1#usize = .ok (some index) →
      ExpressionMatches api resolve a r id index.2 target →
      ExpressionMatches api resolve a r id source target

inductive ChildrenMatch (api : Syntax A C T S E) (resolve : expression.Resolution R E Id)
    (a : A) (r : R) (id : Id) : E → E → Nat → Nat → Prop where
  | done {source target stop position} :
      stop ≤ position → ChildrenMatch api resolve a r id source target stop position
  | child {source target stop sl sc tl tc bound} {i : Usize} :
      i.val < stop →
      api.termsTreeInst.child a source i = .ok (some (sl, sc)) →
      api.termsTreeInst.child a target i = .ok (some (tl, tc)) →
      resolve.field_label r id source i = .ok bound →
      tl.val = (bound.map alloc.vec.Vec.val).getD sl.val →
      ExpressionMatches api resolve a r id sc tc →
      ChildrenMatch api resolve a r id source target stop (i.val + 1) →
      ChildrenMatch api resolve a r id source target stop i.val

end

inductive Slot (Id E : Type _)
  | shared (declaration : Shared Id E)
  | imported (target : Target)
  | fixed (target : Target)
  | literal (label payload : Bytes)

/-- A local fixed slot contributes its identity here. Its type and value are
checked by the fixed-target gate against the validated in-app artifact. -/
def SlotMatches (syntaxApi : Syntax A C T S E)
    (resolve : expression.Resolution R E Id) (a : A) (r : R) (actual : Constant E) :
    Slot Id E → Prop
  | .shared source =>
    actual.name.val = source.name.val ∧ typeView actual.ty = sharedType source ∧
      ExpressionMatches syntaxApi resolve a r source.id source.expr actual.expr
  | .imported target =>
    ∃ label hash spk, target.kind = .Linked label hash spk ∧ hash.val.length = 32 ∧
      ByteConstant syntaxApi.termsTreeInst.astSilInst a actual label.val hash.val
  | .fixed target =>
    match target.kind with
    | .Local _ => actual.name.val = target.fixed_name.val
    | .Linked _ _ spk => ∃ key, spk = some key ∧
      ByteConstant syntaxApi.termsTreeInst.astSilInst a actual target.fixed_name.val key.val
  | .literal label payload =>
    ByteConstant syntaxApi.termsTreeInst.astSilInst a actual label payload

def At (api : Syntax A C T S E) (a : A) (contract : C)
    (fitsSlot : Constant E → Slot Id E → Prop) (position : Nat) (slot : Slot Id E) : Prop :=
  ∃ i : Usize, i.val = position ∧ ∃ actual,
    api.constant a contract i = .ok (some actual) ∧ fitsSlot actual slot

/-- Coverage starts at a specified position and consumes one declaration per
slot, with neither gaps nor reuse. -/
inductive Covers (atSlot : Nat → Slot Id E → Prop) : Nat → List (Slot Id E) → Prop
  | nil (position) : Covers atSlot position []
  | cons {position slot slots} :
    atSlot position slot → Covers atSlot (position + 1) slots →
    Covers atSlot position (slot :: slots)

def isLinked (target : Target) : Bool :=
  match target.kind with
  | .Linked .. => true
  | .Local _ => false

def isFixed (target : Target) : Bool :=
  match target.kind with
  | .Local fixed => fixed
  | .Linked .. => false

def linkedAt (table : List Target) (i : Usize) : Bool :=
  (table[i.val]?.map isLinked).getD false

def fixedAt (table : List Target) (i : Usize) : Bool :=
  (table[i.val]?.map isFixed).getD false

def inputImport (table : List Target) (input : InputUse) (i : Usize) : Prop :=
  input.target = i ∧ linkedAt table i = true

def inputFixed (table : List Target) (actor : Usize) (input : InputUse) (i : Usize) : Prop :=
  input.target = i ∧ i ≠ actor ∧ input.same_covenant = true ∧ fixedAt table i = true

def inputCurrent (table : List Target) (actor localCount : Usize) (input : InputUse) : Prop :=
  input.target = actor ∧ linkedAt table actor = false ∧ 1 < localCount.val

def entryImport (table : List Target) (entry : EntryUses) (i : Usize) : Prop :=
  (∃ input ∈ entry.inputs.val, inputImport table input i) ∨
  (i ∈ entry.foreign_outputs.val ∧ linkedAt table i = true)

def entryFixed (table : List Target) (actor : Usize) (entry : EntryUses) (i : Usize) : Prop :=
  (∃ input ∈ entry.inputs.val, inputFixed table actor input i) ∨
  (i ∈ entry.successors.val ∧ (i ≠ actor ∧ fixedAt table i = true)) ∨
  i ∈ entry.fixed_inputs.val

def entryCurrent (table : List Target) (actor localCount : Usize) (entry : EntryUses) : Prop :=
  ∃ input ∈ entry.inputs.val, inputCurrent table actor localCount input

/-- One requirement per target identity, regardless of how many source sites
use it. A self input in a multi-actor contract requires both layout sizes. -/
structure Requirements (source : Source Id E) (flags : Needs) : Prop where
  importLength : source.targets.val.length = flags.imports.val.length
  fixedLength : source.targets.val.length = flags.fixed.val.length
  imports : ∀ i : Usize, flags.imports.val[i.val]? = some true ↔
    i ∈ source.actor_values.val ∨ ∃ entry ∈ source.entries.val, entryImport source.targets.val entry i
  fixed : ∀ i : Usize, flags.fixed.val[i.val]? = some true ↔
    ∃ entry ∈ source.entries.val, entryFixed source.targets.val source.current_actor entry i
  current : flags.current = true ↔
    ∃ entry ∈ source.entries.val,
      entryCurrent source.targets.val source.current_actor source.local_count entry

def selected (slot : Target → Slot Id E) (targets : List Target) (flags : List Bool) :
    List (Slot Id E) :=
  (targets.zip flags).filterMap (fun (target, needed) => if needed then some (slot target) else none)

def littleEndianSize (n : Nat) : Bytes :=
  [0, 8, 16, 24].map (fun shift => U8.ofNat ((n >>> shift) % 256) (by have h := Nat.mod_lt (n >>> shift) (by decide : 0 < 256); scalar_tac))

def sizeSlots (source : Source Id E) (layout : Layout) : List (Slot Id E) :=
  [.literal source.prefix_name.val (littleEndianSize layout.state_offset.val),
   .literal source.suffix_name.val
     (littleEndianSize (layout.bytecode_len.val - (layout.state_offset.val + layout.state_len.val)))]

def LayoutFits (layout : Layout) : Prop :=
  layout.state_offset.val + layout.state_len.val ≤ layout.bytecode_len.val ∧
  layout.state_offset.val ≤ 2147483647 ∧
  layout.bytecode_len.val - (layout.state_offset.val + layout.state_len.val) ≤ 2147483647

def slots (source : Source Id E) (layout : Layout) (requirements : Needs) : List (Slot Id E) :=
  source.shared.val.map .shared ++
  selected .imported source.targets.val requirements.imports.val ++
  selected .fixed source.targets.val requirements.fixed.val ++
  (if requirements.current then sizeSlots source layout else [])

structure Verified (api : Syntax A C T S E)
    (resolve : expression.Resolution R E Id) (a : A) (r : R)
    (source : Source Id E) (contract : C) (layout : Layout) (requirements : Needs) : Prop where
  exactLength : ∃ len : Usize, api.constants_len a contract = .ok len ∧
    len.val = (slots source layout requirements).length
  ordered : Covers (At api a contract (SlotMatches api resolve a r)) 0
    (slots source layout requirements)
  layoutFits : requirements.current = true → LayoutFits layout

end ConstantsSpec
