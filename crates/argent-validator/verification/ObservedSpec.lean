import Validator

/-!
The observation prologue as facts about retained Sil. Positions are zero
based, and an ending cursor points to the next statement. The source groups
provide the resolved covenant names, actors, layouts, and witness names.
-/

open Aeneas Aeneas.Std Validator
open Validator.check.observe (Actor Field Group Input Layout Output Range Selection Side Slot Syntax Template)

namespace Observed

/-- One transition per list element. Each transition begins at the previous
transition's end, and the empty list leaves the cursor at its starting point. -/
inductive Walk {α : Type*} (step : Nat → α → Usize → Usize → Prop) :
    List α → Nat → Usize → Usize → Prop where
  | nil : Walk step [] index start start
  | cons : step index item start next →
      Walk step rest (index + 1) next stop →
      Walk step (item :: rest) index start stop

variable {A S E : Type*}

/-- Bytes of a generated Sil name, type spelling, or primitive. -/
def bytes (s : String) : List U8 :=
  s.toUTF8.data.toList.map fun b => U8.ofNat b.toNat (Nat.le_of_lt_succ (UInt8.toNat_lt b))

def memberName (group : Group) (handle : List U8) (suffix : String) : List U8 :=
  bytes "gen__" ++ (group.name.val ++ bytes "_" ++ handle) ++ bytes suffix

/-- An initialized local of the full Sil type, with no modifiers. -/
def Local (api : Syntax A S E) (a : A) (stmt : S) (ident : Slice U8)
    (ty : List U8) (value : E) : Prop :=
  ∃ shortTy fullTy,
    api.astSilInst.stmt a stmt = .ok (.Let ident shortTy (some value)) ∧
    api.declaration_type a stmt = .ok (some (fullTy, 0#usize)) ∧ fullTy.val = ty

/-- At the start of this group, the generated covenant local is initialized
from exactly the authored covenant source. -/
def CovenantRead (api : Syntax A S E) (a : A) (group : Group) (body : Slice S)
    (start : Usize) (covenant : Slice U8) : Prop :=
  covenant.val = bytes "gen__" ++ group.name.val ++ bytes "_cov_id" ∧
  ∃ stmt value, body.val[start.val]? = some stmt ∧
    Local api a stmt covenant (bytes "byte[32]") value ∧
    api.astSilInst.expr a value = .ok (.Ident (alloc.vec.Vec.deref group.covenant_source))

def countOp : Side → String
  | .Input => "OpCovInputCount"
  | .Output => "OpCovOutputCount"

def countSuffix : Side → String
  | .Input => "_count"
  | .Output => "_output_count"

/-- The count primitive has exactly one argument, the covenant local. -/
def CountExpr (sil : ast.Sil A S E) (a : A) (side : Side) (covenant : Slice U8)
    (expr : E) : Prop :=
  ∃ op args arg,
    sil.expr a expr = .ok (.Call op args) ∧ op.val = bytes (countOp side) ∧
    args.val = [arg] ∧ sil.expr a arg = .ok (.Ident covenant)

/-- The variable share of the count excludes the fixed handles. -/
def CountMinus (sil : ast.Sil A S E) (a : A) (side : Side) (covenant : Slice U8)
    (expr : E) (excluded : I64) : Prop :=
  if excluded = 0#i64 then CountExpr sil a side covenant expr else
    ∃ count amount, sil.expr a expr = .ok (.Binary .Sub count amount) ∧
      CountExpr sil a side covenant count ∧ sil.expr a amount = .ok (.Int excluded)

/-- A fixed side requires exactly its declared cardinality. -/
def FixedCountAt (sil : ast.Sil A S E) (a : A) (body : Slice S)
    (side : Side) (covenant : Slice U8) (total start stop : Usize) : Prop :=
  stop.val = start.val + 1 ∧
  ∃ stmt guard count amount, body.val[start.val]? = some stmt ∧
    sil.stmt a stmt = .ok (.Require guard) ∧ sil.expr a guard = .ok (.Binary .Eq count amount) ∧
    CountExpr sil a side covenant count ∧ sil.expr a amount = .ok (.Int (UScalar.hcast .I64 total))

def Bound (sil : ast.Sil A S E) (a : A) (stmt : S) (ident : Slice U8)
    (minimum : Bool) (limit : I64) : Prop :=
  ∃ guard lhs rhs, sil.stmt a stmt = .ok (.Require guard) ∧
    sil.expr a guard = .ok (.Binary (if minimum then .Ge else .Le) lhs rhs) ∧
    sil.expr a lhs = .ok (.Ident ident) ∧ sil.expr a rhs = .ok (.Int limit)

/-- A ranged side declares the variable count and immediately requires both
bounds taken from the same source range. -/
def RangeCountAt (api : Syntax A S E) (a : A) (body : Slice S)
    (side : Side) (covenant : Slice U8) (range : Range) (total start stop : Usize) : Prop :=
  stop.val = start.val + 3 ∧
  ∃ excluded : Usize, ∃ ident decl lower upper value,
    excluded.val = total.val - 1 ∧
    ident.val = bytes "gen__" ++ range.stem.val ++ bytes (countSuffix side) ∧
    body.val[start.val]? = some decl ∧ body.val[start.val + 1]? = some lower ∧
    body.val[start.val + 2]? = some upper ∧
    Local api a decl ident (bytes "int") value ∧
    CountMinus api.astSilInst a side covenant value (UScalar.hcast .I64 excluded) ∧
    Bound api.astSilInst a lower ident true range.minimum ∧
    Bound api.astSilInst a upper ident false range.maximum

/-- A side has at most one range, with nonnegative and ordered limits. Its
position is the length of the handle list when there is no range. -/
def RangeSelection (slot : α → Slot) (items : List α) (selected : Usize) : Prop :=
  selected.val ≤ items.length ∧
  ∀ j item, items[j]? = some item →
    match (slot item).range with
    | none => j ≠ selected.val
    | some range => j = selected.val ∧ 0 ≤ range.minimum.val ∧ range.minimum.val ≤ range.maximum.val

def rangeName (range : Range) (suffix : String) : List U8 :=
  bytes "gen__" ++ range.stem.val ++ bytes suffix

def fieldCacheName (range : Range) (field : List U8) : List U8 :=
  bytes "gen__" ++ (range.stem.val ++ bytes "_" ++ field) ++ bytes "_values"

def ArrayAt (api : Syntax A S E) (a : A) (body : Slice S)
    (expectedName : List U8) (elementType : Slice U8) (start stop : Usize) : Prop :=
  stop.val = start.val + 1 ∧
  ∃ stmt ident shortTy fullTy, body.val[start.val]? = some stmt ∧ ident.val = expectedName ∧
    api.astSilInst.stmt a stmt = .ok (.Let ident shortTy none) ∧
    api.declaration_type a stmt = .ok (some (fullTy, 0#usize)) ∧
    fullTy.val = elementType.val ++ bytes "[]"

def FieldCache (api : Syntax A S E) (a : A) (body : Slice S)
    (range : Range) (field : Field) (start stop : Usize) : Prop :=
  match field with
  | .Unavailable => stop = start
  | .Direct source _ ty => ArrayAt api a body (fieldCacheName range source.val)
      (alloc.vec.Vec.deref ty) start stop

def CompleteLayout (layout : Layout) : Prop :=
  layout.authored_type.isSome = true ∧ Field.Unavailable ∉ layout.fields.val

/-- A complete layout has a single authored-state cache. An expanded layout
declares one cache for each directly accessible field in layout order. -/
def Caches (api : Syntax A S E) (a : A) (body : Slice S)
    (layout : Layout) (range : Range) (start stop : Usize) : Prop :=
  (CompleteLayout layout ∧
    ∃ ty, layout.authored_type = some ty ∧
      ArrayAt api a body (rangeName range "_authored_states") (alloc.vec.Vec.deref ty) start stop) ∨
  (¬ CompleteLayout layout ∧
    Walk (fun _ => FieldCache api a body range) layout.fields.val 0 start stop)

def FixedInputCount (api : Syntax A S E) (a : A) (group : Group) (body : Slice S)
    (covenant : Slice U8) (inputRange start stop : Usize) : Prop :=
  let inputs := alloc.vec.Vec.len group.inputs
  if inputRange = inputs then FixedCountAt api.astSilInst a body .Input covenant inputs start stop
  else stop = start

def OutputCount (api : Syntax A S E) (a : A) (group : Group) (body : Slice S)
    (covenant : Slice U8) (outputRange start stop : Usize) : Prop :=
  let outputs := alloc.vec.Vec.len group.outputs
  if outputRange = outputs then FixedCountAt api.astSilInst a body .Output covenant outputs start stop
  else ∃ output range,
    group.outputs.val[outputRange.val]? = some output ∧ output.slot.range = some range ∧
    RangeCountAt api a body .Output covenant range outputs start stop

def RangedInputCount (api : Syntax A S E) (a : A) (group : Group) (body : Slice S)
    (covenant : Slice U8) (inputRange start stop : Usize) : Prop :=
  let inputs := alloc.vec.Vec.len group.inputs
  if inputRange < inputs then ∃ input range afterBounds,
    group.inputs.val[inputRange.val]? = some input ∧ input.slot.range = some range ∧
    RangeCountAt api a body .Input covenant range inputs start afterBounds ∧
    Caches api a body input.layout range afterBounds stop
  else stop = start

/-- A fixed input count comes before the output count. A ranged input count
and its cache declarations come after the output count. -/
def Cardinalities (api : Syntax A S E) (a : A) (group : Group) (body : Slice S)
    (covenant : Slice U8) (inputRange outputRange start stop : Usize) : Prop :=
  ∃ afterFixedIn afterOut,
    FixedInputCount api a group body covenant inputRange start afterFixedIn ∧
    OutputCount api a group body covenant outputRange afterFixedIn afterOut ∧
    RangedInputCount api a group body covenant inputRange afterOut stop

def indexOp : Side → String
  | .Input => "OpCovInputIdx"
  | .Output => "OpCovOutputIdx"

/-- The index local calls the side's lookup primitive with the covenant and
the selected position as its only arguments. -/
def Lookup (api : Syntax A S E) (a : A) (stmt : S) (ident : Slice U8)
    (side : Side) (covenant : Slice U8) (position : E) : Prop :=
  ∃ value op args covArg,
    Local api a stmt ident (bytes "int") value ∧ api.astSilInst.expr a value = .ok (.Call op args) ∧
    op.val = bytes (indexOp side) ∧ args.val.length = 2 ∧
    args.val[0]? = some covArg ∧ args.val[1]? = some position ∧
    api.astSilInst.expr a covArg = .ok (.Ident covenant)

def SingletonLookup (api : Syntax A S E) (a : A) (stmt : S) (ident : Slice U8)
    (selection : Selection) (index : Usize) : Prop :=
  ∃ position, Lookup api a stmt ident selection.side selection.covenant position ∧
    if index < selection.range then
      api.astSilInst.expr a position = .ok (.Int (UScalar.hcast .I64 index))
    else ∃ excluded : Usize,
      excluded.val = selection.total.val - index.val ∧
      CountMinus api.astSilInst a selection.side selection.covenant position
        (UScalar.hcast .I64 excluded)

def LengthArg (sil : ast.Sil A S E) (a : A) (expr : E)
    (ident : Slice U8) (isBytes : Bool) : Prop :=
  if isBytes then
    ∃ nameExpr, sil.expr a expr = .ok (.Length nameExpr) ∧ sil.expr a nameExpr = .ok (.Ident ident)
  else sil.expr a expr = .ok (.Ident ident)

def DirectRead (sil : ast.Sil A S E) (a : A) (op : Slice U8) (args : Slice E)
    (index : Slice U8) : Prop :=
  op.val = bytes "readInputState" ∧
  ∃ idxArg, args.val = [idxArg] ∧ sil.expr a idxArg = .ok (.Ident index)

def TemplateRead (sil : ast.Sil A S E) (a : A) (op : Slice U8) (args : Slice E)
    (index : Slice U8) (template : Template) : Prop :=
  op.val = bytes "readInputStateWithTemplate" ∧ args.val.length = 4 ∧
  ∃ idxArg prefixArg suffix hash,
    args.val[0]? = some idxArg ∧ args.val[1]? = some prefixArg ∧
    args.val[2]? = some suffix ∧ args.val[3]? = some hash ∧
    sil.expr a idxArg = .ok (.Ident index) ∧
    LengthArg sil a prefixArg (alloc.vec.Vec.deref template.prefix) template.lengths_are_bytes ∧
    LengthArg sil a suffix (alloc.vec.Vec.deref template.suffix) template.lengths_are_bytes ∧
    sil.expr a hash = .ok (.Ident (alloc.vec.Vec.deref template.hash))

/-- Read the physical state of the selected input. Only a current actor in a
singleton application can use the primitive without a template. -/
def Authenticates (api : Syntax A S E) (a : A) (stmt : S) (input : Input)
    (index state : Slice U8) (singletonApp : Bool) : Prop :=
  ∃ value op args, Local api a stmt state input.layout.physical_type.val value ∧
    api.astSilInst.expr a value = .ok (.Call op args) ∧
    match input.actor with
    | .Current template =>
      if singletonApp then DirectRead api.astSilInst a op args index else
        ∃ t, template = some t ∧ TemplateRead api.astSilInst a op args index t
    | .Static t | .Value t | .Inferred _ _ t | .Witness t =>
      TemplateRead api.astSilInst a op args index t

def LoopPosition (sil : ast.Sil A S E) (a : A) (expr : E) (offset : I64)
    (counter : Slice U8) : Prop :=
  if offset = 0#i64 then sil.expr a expr = .ok (.Ident counter) else
    ∃ base iter, sil.expr a expr = .ok (.Binary .Add base iter) ∧
      sil.expr a base = .ok (.Int offset) ∧ sil.expr a iter = .ok (.Ident counter)

/-- The assignment appends exactly one expression to the same cache local. -/
def Appends (api : Syntax A S E) (a : A) (stmt : S) (cache : Slice U8)
    (element : E) : Prop :=
  ∃ assignment array items,
    api.assignment a stmt = .ok (some (cache, assignment)) ∧
    api.append a assignment = .ok (some (array, items)) ∧
    api.astSilInst.expr a array = .ok (.Ident cache) ∧ items.val = [element]

def Projection (sil : ast.Sil A S E) (a : A) (expr : E) (state physical : Slice U8) : Prop :=
  ∃ object, sil.expr a expr = .ok (.Field object physical) ∧
    sil.expr a object = .ok (.Ident state)

def RecordField (api : Syntax A S E) (a : A) (expr : E) (state : Slice U8)
    (index : Usize) (field : Field) : Prop :=
  match field with
  | .Unavailable => False
  | .Direct source physical _ =>
    ∃ value, api.record_field a expr index = .ok (some (alloc.vec.Vec.deref source, value)) ∧
      Projection api.astSilInst a value state (alloc.vec.Vec.deref physical)

/-- An identity layout may append the authenticated state directly. Otherwise
the authored record has exactly the projected fields in layout order. -/
def RecordProjection (api : Syntax A S E) (a : A) (expr : E)
    (state : Slice U8) (layout : Layout) (authored : Slice U8) : Prop :=
  if layout.identity = true ∧ alloc.vec.Vec.deref layout.physical_type = authored then
    api.astSilInst.expr a expr = .ok (.Ident state)
  else ∃ fieldCount,
    api.record a expr = .ok (some (authored, fieldCount)) ∧ fieldCount.val = layout.fields.val.length ∧
    ∀ (i : Usize) field, layout.fields.val[i.val]? = some field → RecordField api a expr state i field

def FieldWrite (api : Syntax A S E) (a : A) (body : Slice S) (range : Range)
    (state : Slice U8) (field : Field) (start stop : Usize) : Prop :=
  match field with
  | .Unavailable => stop = start
  | .Direct source physical _ =>
    ∃ stmt cache value, body.val[start.val]? = some stmt ∧
      cache.val = fieldCacheName range source.val ∧ Appends api a stmt cache value ∧
      Projection api.astSilInst a value state (alloc.vec.Vec.deref physical) ∧
      stop.val = start.val + 1

/-- All statements after authentication are cache writes. A complete layout
appends one authored state. An expanded layout appends each available
projection in layout order, consuming the entire loop tail. -/
def CacheWrites (api : Syntax A S E) (a : A) (tail : Slice S) (layout : Layout)
    (range : Range) (state : Slice U8) : Prop :=
  (CompleteLayout layout ∧
    ∃ ty stmt cache value, layout.authored_type = some ty ∧ tail.val = [stmt] ∧
      cache.val = rangeName range "_authored_states" ∧ Appends api a stmt cache value ∧
      RecordProjection api a value state layout (alloc.vec.Vec.deref ty)) ∨
  (¬ CompleteLayout layout ∧
    Walk (fun _ => FieldWrite api a tail range state) layout.fields.val 0 0#usize tail.len)

/-- The loop traverses the declared count from zero, authenticating the
input at the range offset plus the loop position before writing its caches. -/
def RangeRead (api : Syntax A S E) (a : A) (stmt : S) (input : Input)
    (range : Range) (covenant : Slice U8) (offset : I64) (singletonApp : Bool) : Prop :=
  ∃ counter count lower upper max loopBody idxName stateName lookup auth position writes,
    api.astSilInst.stmt a stmt = .ok (.For counter lower upper max loopBody) ∧
    counter.val = rangeName range "_position" ∧ count.val = rangeName range "_count" ∧
    idxName.val = rangeName range "_input_idx" ∧ stateName.val = rangeName range "_state" ∧
    api.astSilInst.expr a lower = .ok (.Int 0#i64) ∧
    api.astSilInst.expr a upper = .ok (.Ident count) ∧
    api.astSilInst.expr a max = .ok (.Int range.maximum) ∧
    loopBody.val[0]? = some lookup ∧ loopBody.val[1]? = some auth ∧
    Lookup api a lookup idxName .Input covenant position ∧
    LoopPosition api.astSilInst a position offset counter ∧
    Authenticates api a auth input idxName stateName singletonApp ∧
    writes.val = loopBody.val.drop 2 ∧
    CacheWrites api a writes input.layout range stateName

/-- The search selects the first matching item at or after its starting
position, or reports that the entire suffix has no match. -/
def FirstMatch (items : List α) (qualifies : α → Prop) (startIndex : Nat) (found : Option Usize) : Prop :=
  match found with
  | none => ∀ i item, startIndex ≤ i → items[i]? = some item → ¬ qualifies item
  | some index =>
    startIndex ≤ index.val ∧ (∃ item, items[index.val]? = some item ∧ qualifies item) ∧
    ∀ i item, startIndex ≤ i → i < index.val → items[i]? = some item → ¬ qualifies item

/-- Only an inferred input of the same actor can supply the witness, and a
ranged input must guarantee at least one member. -/
def Provides (binding : Usize) (input : Input) : Prop :=
  match input.actor with
  | .Inferred id _ _ =>
    id = binding ∧ match input.slot.range with
    | none => True
    | some range => 0 < range.minimum.val
  | _ => False

def HasProvider (group : Group) (input : Input) (index : Usize) : Prop :=
  match input.actor with
  | .Inferred binding _ _ =>
    FirstMatch group.inputs.val (Provides binding) 0 (some index) ∧
    ∃ (j : Nat) (output : Output), group.outputs.val[j]? = some output ∧ output.binding = some binding
  | _ => True

/-- A singleton input reads its selected index and authenticates the state at
the next statement. A ranged input checks the complete bounded read loop. -/
def InputRead (api : Syntax A S E) (a : A) (group : Group) (body : Slice S)
    (selection : Selection) (singletonApp : Bool) (ordinal : Nat) (input : Input)
    (start stop : Usize) : Prop :=
  ∃ index stmt, index.val = ordinal ∧ body.val[start.val]? = some stmt ∧
    HasProvider group input index ∧
    match input.slot.range with
    | none =>
      ∃ idxName stateName auth,
        idxName.val = memberName group input.slot.name.val "_input_idx" ∧
        stateName.val = memberName group input.slot.name.val "_state" ∧
        SingletonLookup api a stmt idxName selection index ∧
        body.val[start.val + 1]? = some auth ∧
        Authenticates api a auth input idxName stateName singletonApp ∧
        stop.val = start.val + 2
    | some range =>
      RangeRead api a stmt input range selection.covenant
        (UScalar.hcast .I64 index) singletonApp ∧ stop.val = start.val + 1

/-- The ranged output is covered by the output count guard. Every other
output has its own index lookup. -/
def OutputRead (api : Syntax A S E) (a : A) (group : Group) (body : Slice S)
    (selection : Selection) (ordinal : Nat) (output : Output) (start stop : Usize) : Prop :=
  if ordinal = selection.range.val then stop = start else
    ∃ index stmt idxName,
      index.val = ordinal ∧ body.val[start.val]? = some stmt ∧
      idxName.val = memberName group output.slot.name.val "_output_idx" ∧
      SingletonLookup api a stmt idxName selection index ∧
      stop.val = start.val + 1

/-- If an output is the first use of an inferred actor supplied by an input,
the next local binds that actor's template hash to the authored witness. -/
def BindingRead (api : Syntax A S E) (a : A) (group : Group) (body : Slice S)
    (ordinal : Nat) (output : Output) (start stop : Usize) : Prop :=
  match output.binding with
  | none => stop = start
  | some binding =>
    ∃ first : Usize, first.val ≤ group.outputs.val.length ∧
      FirstMatch group.outputs.val (fun output => output.binding = some binding) 0
        (if first.val < group.outputs.val.length then some first else none) ∧
      if first.val = ordinal then
        ∃ provider, FirstMatch group.inputs.val (Provides binding) 0 provider ∧
          match provider with
          | none => stop = start
          | some index =>
            ∃ input id witness template stmt value,
              group.inputs.val[index.val]? = some input ∧
              input.actor = .Inferred id witness template ∧
              body.val[start.val]? = some stmt ∧
              Local api a stmt (alloc.vec.Vec.deref template.hash) (bytes "byte[32]") value ∧
              api.astSilInst.expr a value = .ok (.Ident (alloc.vec.Vec.deref witness)) ∧
              stop.val = start.val + 1
      else stop = start

/-- A group's contiguous statement span starts with its covenant declaration.
The count guards and caches precede inferred hash aliases, input reads, and
output index lookups. Each phase starts where its predecessor ends. -/
def GroupRead (api : Syntax A S E) (a : A) (body : Slice S) (singletonApp : Bool)
    (group : Group) (start stop : Usize) : Prop :=
  ∃ covenant inputRange outputRange afterCov afterCounts afterHashes afterInputs,
    CovenantRead api a group body start covenant ∧
    afterCov.val = start.val + 1 ∧
    group.inputs.val.length ≤ I64.max.toNat ∧ group.outputs.val.length ≤ I64.max.toNat ∧
    RangeSelection Input.slot group.inputs.val inputRange ∧
    RangeSelection Output.slot group.outputs.val outputRange ∧
    Cardinalities api a group body covenant inputRange outputRange afterCov afterCounts ∧
    Walk (BindingRead api a group body) group.outputs.val 0 afterCounts afterHashes ∧
    Walk (InputRead api a group body ⟨covenant, .Input, inputRange, alloc.vec.Vec.len group.inputs⟩
      singletonApp) group.inputs.val 0 afterHashes afterInputs ∧
    Walk (OutputRead api a group body ⟨covenant, .Output, outputRange, alloc.vec.Vec.len group.outputs⟩)
      group.outputs.val 0 afterInputs stop

/-- The checked observation section starts at the supplied body boundary and
covers the complete requested group list in order. -/
def Reads (api : Syntax A S E) (a : A) (groups : Slice Group) (body : Slice S)
    (singletonApp : Bool) (start stop : Usize) : Prop :=
  start.val ≤ stop.val ∧ stop.val ≤ body.val.length ∧
  Walk (fun _ => GroupRead api a body singletonApp) groups.val 0 start stop

end Observed
