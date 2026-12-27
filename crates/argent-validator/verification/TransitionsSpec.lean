import Validator

/-!
The retained statements for one output transition. Positions are zero-based
and the returned position is exclusive. The syntax reader supplies node views
and names. Primitive execution and the source facts in the route are premises
of this layer.
-/

open Aeneas Aeneas.Std Validator Validator.check
open check.transition

namespace TransitionsSpec

variable {A T S E : Type*}
variable (api : Syntax A T S E) (a : A)

abbrev expr := api.termsTreeInst.astSilInst.expr a
abbrev stmt := api.termsTreeInst.astSilInst.stmt a
abbrev head := api.termsTreeInst.head a
abbrev child := api.termsTreeInst.child a

abbrev bytes (ident : alloc.vec.Vec U8) : Slice U8 := alloc.vec.Vec.deref ident

def At (items : Slice α) (i : Nat) (item : α) : Prop :=
  items.val[i]? = some item

def Statement (target : Slice S) (i : Nat) (view : ast.Stmt S E) : Prop :=
  ∃ node, At target i node ∧ stmt api a node = .ok view

def Local (target : Slice S) (i : Nat) (ident : Slice U8) (ty : LocalType) (value : E) : Prop :=
  ∃ node declared, At target i node ∧
    stmt api a node = .ok (.Let ident declared (some value)) ∧
    api.local_type a node = .ok ty

def ArrayItem (value : E) (array position : Slice U8) : Prop :=
  ∃ view left right label₀ label₁,
    head api a value = .ok view ∧ view.kind = .Index ∧ view.arity.val = 2 ∧
    child api a value 0#usize = .ok (some (label₀, left)) ∧
    child api a value 1#usize = .ok (some (label₁, right)) ∧
    expr api a left = .ok (.Ident array) ∧ expr api a right = .ok (.Ident position)

def Position (value : E) (range : Range) : Prop :=
  if range.start = 0#i64 then expr api a value = .ok (.Ident (bytes range.position))
  else ∃ offset position, expr api a value = .ok (.Binary .Add offset position) ∧
    expr api a offset = .ok (.Int range.start) ∧
    expr api a position = .ok (.Ident (bytes range.position))

def IndexedCall (value : E) (ident : Slice U8) (base pos : E → Prop) : Prop :=
  ∃ args first second, expr api a value = .ok (.Call ident args) ∧ args.val.length = 2 ∧
    At args 0 first ∧ At args 1 second ∧ base first ∧ pos second

/-- The exact output operand, including the covenant and any range offset. -/
def OutputIndex (value : E) (location : Location) : Prop :=
  match location with
  | .Single ident => expr api a value = .ok (.Ident (bytes ident))
  | .Range range =>
    match range.index with
    | .Current => IndexedCall api a value AUTH_OUTPUT_INDEX
        (fun e => expr api a e = .ok .ActiveInputIndex) (fun e => Position api a e range)
    | .Observed ident => IndexedCall api a value COV_OUTPUT_INDEX
        (fun e => expr api a e = .ok (.Ident (bytes ident))) (fun e => Position api a e range)
    | .Spawned ident => ArrayItem api a value (bytes ident) (bytes range.position)

def InputIndex (value : E) (index : transition.InputIndex) : Prop :=
  match index with
  | .Single ident => expr api a value = .ok (.Ident (bytes ident))
  | .Range ident position => IndexedCall api a value COV_INPUT_INDEX
      (fun e => expr api a e = .ok (.Ident (bytes ident)))
      (fun e => expr api a e = .ok (.Int position))

def Record (value : E) (ident : Slice U8) (fields : Nat) : Prop :=
  ∃ view, head api a value = .ok view ∧ view.kind = .Struct ∧
    view.«name» = ident ∧ view.arity.val = fields

def TemplateValue (value : E) (template : Template) : Prop :=
  match template with
  | .Binding ident => expr api a value = .ok (.Ident (bytes ident))
  | .Expanded ty fields =>
      Record api a value (bytes ty) fields.val.length ∧
      ∀ (i : Usize) field, fields.val[i.val]? = some field →
        ∃ item, child api a value i = .ok (some (bytes field.1, item)) ∧
          expr api a item = .ok (.Ident (bytes field.2))

/-- The call kind, its arity, and the provenance of the template operands.
Input guarantees and template authentication enter as facts from the route plan. -/
def Validation (kind : Proof) (ident : Slice U8) (args : Slice E) : Prop :=
  match kind with
  | .Current => ident = CURRENT_PROOF ∧ args.val.length = 2
  | .Input index guaranteed authenticated prefixName suffix template =>
    guaranteed = true ∧ authenticated = true ∧ ident = INPUT_PROOF ∧ args.val.length = 6 ∧
      ∃ input p s value, At args 2 input ∧ At args 3 p ∧ At args 4 s ∧ At args 5 value ∧
        InputIndex api a input index ∧ expr api a p = .ok (.Ident (bytes prefixName)) ∧
        expr api a s = .ok (.Ident (bytes suffix)) ∧ TemplateValue api a value template
  | .Witness prefixName suffix template =>
    ident = WITNESS_PROOF ∧ args.val.length = 5 ∧
      ∃ p s value, At args 2 p ∧ At args 3 s ∧ At args 4 value ∧
        expr api a p = .ok (.Ident (bytes prefixName)) ∧
        expr api a s = .ok (.Ident (bytes suffix)) ∧ TemplateValue api a value template

/-- The template operand position and identifier when the plan uses a local. -/
def TemplateBinding : Proof → Option (Nat × Slice U8)
  | .Input _ _ _ _ _ (.Binding ident) => some (5, bytes ident)
  | .Witness _ _ (.Binding ident) => some (4, bytes ident)
  | _ => none

def ValidationPrimitive (ident : Slice U8) : Prop :=
  ident = CURRENT_PROOF ∨ ident = INPUT_PROOF ∨ ident = WITNESS_PROOF

/-- The trusted interpreter contract for successful validation calls.
The effect observes the state of the output denoted by the first argument
and the state value denoted by the second. -/
def ValidationEffects (passes : Slice U8 → Slice E → Prop) (outputState : E → E → Prop) :
    Prop :=
  ∀ ident args index value, ValidationPrimitive ident → passes ident args →
    At args 0 index → At args 1 value → outputState index value

def CheckedOperand (route : Route) (facts : Materialized) (wrapped : Bool)
    (value : E) (source result : Option E) : Prop :=
  if wrapped then expr api a value = .ok (.Ident (bytes facts.layout.binding)) ∧ result = source
  else match route.state with
    | .Absent => Record api a value (bytes facts.source_type) 0 ∧ result = source
    | .Inline => (∃ ident, expr api a value = .ok (.Ident ident)) ∧ result = some value
    | .Scalar | .Array =>
        expr api a value = .ok (.Ident (bytes facts.source_binding)) ∧ result = source
    | .ArrayLiteral _ => False

/-- The terminal validation consumes the output operand and the state operand
from this call at this statement position. -/
def Invocation (route : Route) (facts : Materialized) (target : Slice S) (i : Nat)
    (wrapped : Bool) (source : Option E) (result : Matched E) : Prop :=
  result.next.val = i + 1 ∧
    ∃ ident args index value, Statement api a target i (.Call ident args) ∧
      At args 0 index ∧ At args 1 value ∧ OutputIndex api a index route.location ∧
      CheckedOperand api a route facts wrapped value source result.source ∧
      Validation api a facts.proof ident args

def Bound (target : Slice S) (i : Nat) (index : Slice U8) (op : expression.Op) (limit : I64) :
    Prop :=
  ∃ condition value literal, Statement api a target i (.Require condition) ∧
    expr api a condition = .ok (.Binary op value literal) ∧
    expr api a value = .ok (.Ident index) ∧ expr api a literal = .ok (.Int limit)

def Offset (value : E) (index : Slice U8) : Prop :=
  ∃ ordinal stride, expr api a value = .ok (.Binary .Mul ordinal stride) ∧
    expr api a ordinal = .ok (.Ident index) ∧ expr api a stride = .ok (.Int 32#i64)

/-- Read exactly the selected 32-byte slot from the named template table. -/
def TemplateSlot (s : Selector) (value : E) : Prop :=
  ∃ args slice table start stop offset width,
    expr api a value = .ok (.Call TEMPLATE_CAST args) ∧ args.val.length = 1 ∧
    At args 0 slice ∧ expr api a slice = .ok (.Slice table start stop) ∧
    expr api a table = .ok (.Ident (bytes s.table)) ∧
    Offset api a start (bytes s.index) ∧ expr api a stop = .ok (.Binary .Add offset width) ∧
    Offset api a offset (bytes s.index) ∧ expr api a width = .ok (.Int 32#i64)

def OrdinalValue (ordinal : Ordinal) (value : E) : Prop :=
  match ordinal with
  | .Fixed n => expr api a value = .ok (.Int n)
  | .Binding ident => expr api a value = .ok (.Ident (bytes ident))

def Selects (s : Selector) (target : Slice S) (i : Nat) : Prop :=
  (∃ value, Local api a target i (bytes s.index) .Int value ∧ OrdinalValue api a s.value value) ∧
  Bound api a target (i + 1) (bytes s.index) .Ge 0#i64 ∧
  Bound api a target (i + 2) (bytes s.index) .Lt s.variants ∧
  ∃ value, Local api a target (i + 3) (bytes s.template) .Bytes32 value ∧ TemplateSlot api a s value

/-!
A small execution projection for the selector. Integer values here describe
arithmetic on a successful Sil run over a stable set of local bindings. The table lookup reads the named binding
in that run, and the fixed-width cast preserves the bytes of the selected slot.
-/

inductive IntegerValue (locals : Slice U8 → Int) : E → Int → Prop
  | literal : expr api a value = .ok (.Int n) → IntegerValue locals value n.val
  | localValue : expr api a value = .ok (.Ident ident) → IntegerValue locals value (locals ident)
  | add : expr api a value = .ok (.Binary .Add left right) →
      IntegerValue locals left l → IntegerValue locals right r → IntegerValue locals value (l + r)
  | mul : expr api a value = .ok (.Binary .Mul left right) →
      IntegerValue locals left l → IntegerValue locals right r → IntegerValue locals value (l * r)

def OrderHolds (op : expression.Op) (left right : Int) : Prop :=
  match op with
  | .Ge => right ≤ left
  | .Lt => left < right
  | _ => False

def ComparisonPasses (locals : Slice U8 → Int) (target : Slice S) (i : Nat) : Prop :=
  ∃ condition op left right l r, Statement api a target i (.Require condition) ∧
    expr api a condition = .ok (.Binary op left right) ∧
    IntegerValue api a locals left l ∧ IntegerValue api a locals right r ∧ OrderHolds op l r

def ByteSliceValue (locals : Slice U8 → Int) (tables : Slice U8 → List U8)
    (value : E) (result : List U8) : Prop :=
  ∃ args sliced table start stop ident lo hi,
    expr api a value = .ok (.Call TEMPLATE_CAST args) ∧ args.val.length = 1 ∧ At args 0 sliced ∧
    expr api a sliced = .ok (.Slice table start stop) ∧ expr api a table = .ok (.Ident ident) ∧
    IntegerValue api a locals start lo ∧ IntegerValue api a locals stop hi ∧
    0 ≤ lo ∧ hi = lo + 32 ∧ hi.toNat ≤ (tables ident).length ∧
    result = ((tables ident).drop lo.toNat).take 32

def SelectionEffect (s : Selector) (ordinal : Int) (table chosen : List U8) : Prop :=
  0 ≤ ordinal ∧ ordinal < s.variants.val ∧
    (ordinal * 32 + 32).toNat ≤ table.length ∧
    chosen = (table.drop (ordinal * 32).toNat).take 32

/-- The caller uses `inScope` when an earlier selector binding dominates
this transition. A fresh selector consumes four retained statements. -/
def SelectorPrefix (selector : Option Selector) (inScope : Bool) (target : Slice S)
    (i j : Nat) : Prop :=
  match selector, inScope with
  | some s, false => j = i + 4 ∧ Selects api a s target i
  | _, _ => j = i

def Authored (route : Route) (facts : Materialized) (target : Slice S) (i : Nat)
    (array : Option E) (j : Nat) (source : Option E) : Prop :=
  match route.state with
  | .Absent | .Inline => j = i ∧ source = none
  | .Scalar => j = i + 1 ∧ ∃ value, source = some value ∧
      Local api a target i (bytes facts.source_binding) (.Custom (bytes facts.source_type)) value
  | .Array =>
      j = i + 1 ∧ source = none ∧
      ∃ range values arrayName item, route.location = .Range range ∧ array = some values ∧
        expr api a values = .ok (.Ident arrayName) ∧
        Local api a target i (bytes facts.source_binding) (.Custom (bytes facts.source_type)) item ∧
        ArrayItem api a item arrayName (bytes range.position)
  | .ArrayLiteral _ => False

def IdentityLayout (facts : Materialized) : Prop :=
  facts.layout.source_storage_identity = true ∧ facts.layout.storage_physical_identity = true ∧
    bytes facts.layout.ty = bytes facts.source_type

def SourceBinding (state : State) (facts : Materialized) : Option (Slice U8) :=
  match state with
  | .Scalar | .Array => some (bytes facts.source_binding)
  | _ => none

def Unary (value : E) (ident : Slice U8) (arg : E) : Prop :=
  ∃ args, expr api a value = .ok (.Call ident args) ∧ args.val.length = 1 ∧ At args 0 arg

def Primitive (value : E) (spelling : String) (arg : E) : Prop :=
  ∃ ident, ident.val.map UScalar.val = spelling.toList.map Char.toNat ∧ Unary api a value ident arg

def DigestBytes (value payload : E) : Prop :=
  ∃ cast, Primitive api a value "blake3" cast ∧ Primitive api a cast "byte[]" payload

def ZeroBytes (value : E) (width : Usize) : Prop :=
  ∃ items, expr api a value = .ok (.Array (.FixedBytes width) items) ∧
    items.val.length = width.val ∧
    ∀ i item, At items i item → expr api a item = .ok (.Byte 0#u8)

inductive TemplateBytes : List (alloc.vec.Vec U8) → E → Prop
  | empty : ZeroBytes api a value 0#usize → TemplateBytes [] value
  | one : expr api a value = .ok (.Ident (bytes ident)) → TemplateBytes [ident] value
  | append : prefixItems ≠ [] → TemplateBytes prefixItems left →
      expr api a right = .ok (.Ident (bytes ident)) →
      expr api a value = .ok (.Binary .Add left right) →
      TemplateBytes (prefixItems ++ [ident]) value

/-- These projection paths end at the same named local and visit the same
fields in the same order. Expression nodes can come from different sites. -/
inductive SameProjection : E → E → Prop
  | ident : expr api a left = .ok (.Ident ident) → expr api a right = .ok (.Ident ident) →
      SameProjection left right
  | field : expr api a left = .ok (.Field l ident) → expr api a right = .ok (.Field r ident) →
      SameProjection l r → SameProjection left right

def Unpacks (encoding : Encoding) (value raw : E) : Prop :=
  match encoding with
  | .Bytes => Primitive api a value "byte[]" raw
  | .Int => Primitive api a value "__as_cast_byte[8]" raw
  | .Temporal => ∃ cast, Primitive api a value "__as_cast_byte[8]" cast ∧
      Primitive api a cast "int" raw
  | .Bool => ∃ cast, Primitive api a value "__as_cast_byte[1]" cast ∧
      Primitive api a cast "__as_cast_int" raw

def ParentProjection (label : Slice U8) (observed base : Option E) : Prop :=
  match observed with
  | none => base = none
  | some field => ∃ record, base = some record ∧ expr api a field = .ok (.Field record label)

/-- Every nonempty projection in a packed concatenation agrees with the
first such projection. The optional result carries that representative. -/
def MergeProjection (left right base : Option E) : Prop :=
  base = left.or right ∧
    match left, right with
    | some l, some r => SameProjection api a l r
    | _, _ => True

mutual
  inductive PackedDigest : List PackedField → E → Option E → Prop
    | empty : DigestBytes api a value payload → ZeroBytes api a payload 0#usize →
        PackedDigest [] value none
    | fields : DigestBytes api a value payload → PackedConcat fields payload base →
        PackedDigest fields value base

  inductive PackedConcat : List PackedField → E → Option E → Prop
    | one : PackedValue field value base → PackedConcat [field] value base
    | append : PackedConcat prior left l → PackedValue final right r →
        expr api a value = .ok (.Binary .Add left right) → MergeProjection api a l r base →
        PackedConcat (prior ++ [final]) value base

  inductive PackedValue : PackedField → E → Option E → Prop
    | leaf : field.expanded = none → Unpacks api a field.encoding value raw →
        ParentProjection api a (bytes field.name) (some raw) base →
        PackedValue field value base
    | nested : field.expanded = some fields → Unpacks api a field.encoding value raw →
        PackedDigest fields.val raw observed →
        ParentProjection api a (bytes field.name) observed base →
        PackedValue field value base
end

def FieldValueMatches (state : State) (plan : FieldValue) (value : E) (base : Option E) : Prop :=
  match plan with
  | .Copy label => state ≠ .Absent ∧ ∃ record, base = some record ∧
      expr api a value = .ok (.Field record (bytes label))
  | .Digest label fields => state ≠ .Absent ∧ ∃ observed,
      PackedDigest api a fields.val value observed ∧ ParentProjection api a (bytes label) observed base
  | .ZeroTemplate => base = none ∧ ZeroBytes api a value 32#usize
  | .Generated ident => base = none ∧ expr api a value = .ok (.Ident (bytes ident))
  | .TemplateTable ty templates => base = none ∧ ∃ concat,
      Unary api a value (bytes ty) concat ∧ TemplateBytes api a templates.val concat
  | .DigestTable table => base = none ∧ ∃ payload,
      DigestBytes api a value payload ∧ expr api a payload = .ok (.Ident (bytes table))
  | .DigestTemplates templates => base = none ∧ ∃ payload,
      DigestBytes api a value payload ∧ TemplateBytes api a templates.val payload

def FieldSource (binding : Option (Slice U8)) (previous base next : Option E) : Prop :=
  match base with
  | none => next = previous
  | some record =>
      next = some record ∧ ∃ ident, expr api a record = .ok (.Ident ident) ∧
        match binding, previous with
        | some expected, _ => ident = expected
        | none, some earlier => expr api a earlier = .ok (.Ident ident)
        | none, none => True

/-- The record fields follow the physical layout in order. A field that reads
authored state uses the planned source binding or the same inline identifier
as the other fields that read it. -/
inductive PhysicalFields (record : E) (state : State) (binding : Option (Slice U8)) :
    Nat → List Field → Option E → Option E → Prop
  | done : PhysicalFields record state binding i [] source source
  | field {i : Usize} :
      child api a record i = .ok (some (bytes field.name, value)) →
      FieldValueMatches api a state field.value value base →
      FieldSource api a binding previous base next →
      PhysicalFields record state binding (i.val + 1) rest next final →
      PhysicalFields record state binding i.val (field :: rest) previous final

def PhysicalState (route : Route) (facts : Materialized) (value : E) (source : Option E) : Prop :=
  Record api a value (bytes facts.layout.ty) facts.layout.fields.val.length ∧
    PhysicalFields api a value route.state (SourceBinding route.state facts)
      0 facts.layout.fields.val none source

def LayoutPrefix (route : Route) (facts : Materialized) (target : Slice S)
    (i j : Nat) (source actual : Option E) (wrapped : Bool) : Prop :=
  if wrapped then
    ¬ IdentityLayout facts ∧ j = i + 1 ∧
      ∃ value inline,
        Local api a target i (bytes facts.layout.binding) (.Custom (bytes facts.layout.ty)) value ∧
        PhysicalState api a route facts value inline ∧
        actual = source.or inline
  else IdentityLayout facts ∧ j = i ∧ actual = source

def Materializes (route : Route) (facts : Materialized) (target : Slice S) (i : Nat)
    (array : Option E) (inScope : Bool) (result : Matched E) : Prop :=
  (route.state = .Absent → facts.layout.storage_fields.val = 0) ∧
    ∃ j k l source actual wrapped,
      Authored api a route facts target i array j source ∧
      LayoutPrefix api a route facts target j k source actual wrapped ∧
      SelectorPrefix api a facts.selector inScope target k l ∧
      Invocation api a route facts target l wrapped actual result

def ExpectedScript (value : E) (fixed : Option (Slice U8)) : Prop :=
  match fixed with
  | none => ∃ active, expr api a value = .ok (.Indexed .InputScriptPubKey active) ∧
      expr api a active = .ok .ActiveInputIndex
  | some ident => ∃ args item, expr api a value = .ok (.Call BYTE_CAST args) ∧
      args.val.length = 1 ∧ At args 0 item ∧ expr api a item = .ok (.Ident ident)

def ScriptGuard (location : Location) (target : Slice S) (i : Nat)
    (fixed : Option (Slice U8)) (result : Matched E) : Prop :=
  result.next.val = i + 1 ∧ result.source = none ∧
    ∃ condition actual expected index,
      Statement api a target i (.Require condition) ∧
      expr api a condition = .ok (.Binary .Eq actual expected) ∧
      expr api a actual = .ok (.Indexed .OutputScriptPubKey index) ∧
      OutputIndex api a index location ∧ ExpectedScript api a expected fixed

/-- The interpreter evaluates both sides of the retained script equality
to the same byte sequence on a successful run. -/
def ScriptComparisonPasses (evaluate : E → List U8 → Prop) (target : Slice S) (i : Nat) : Prop :=
  ∃ condition left right script, Statement api a target i (.Require condition) ∧
    expr api a condition = .ok (.Binary .Eq left right) ∧
    evaluate left script ∧ evaluate right script

def Ranged : Location → Bool
  | .Single _ => false
  | .Range _ => true

def HasState : State → Bool
  | .Absent => false
  | _ => true

def Strategy (route : Route) (actor : CurrentActor) : Option Script :=
  if actor.empty_self && (!Ranged route.location || !HasState route.state) then some .ActiveInput
  else if actor.fixed.isSome then some .Fixed
  else none

def Body (route : Route) (target : Slice S) (i : Nat) (array : Option E)
    (inScope : Bool) (result : Matched E) : Prop :=
  match route.output with
  | .ExactSelf => ScriptGuard api a route.location target i none result
  | .Foreign facts => Materializes api a route facts target i array inScope result
  | .Current actor =>
    match Strategy route actor with
    | some .ActiveInput => ScriptGuard api a route.location target i none result
    | some .Fixed => ∃ ident, actor.fixed = some ident ∧
        ScriptGuard api a route.location target i (some (bytes ident)) result
    | none => ∃ facts, actor.materialized = some facts ∧
        Materializes api a route facts target i array inScope result

def CountGuard (range : Range) (target : Slice S) (i : Nat) (operand : E → Prop) : Prop :=
  ∃ condition actual count, Statement api a target i (.Require condition) ∧
    expr api a condition = .ok (.Binary .Eq actual count) ∧
    expr api a count = .ok (.Ident (bytes range.count)) ∧ operand actual

def RangeCount (range : Range) (state : State) (target : Slice S) (i j : Nat)
    (source : Option E) : Prop :=
  match state with
  | .Absent => j = i ∧ source = none
  | .Array => j = i + 1 ∧ ∃ values, source = some values ∧
      CountGuard api a range target i (fun value => expr api a value = .ok (.Length values))
  | .ArrayLiteral n => j = i + 1 ∧ source = none ∧
      CountGuard api a range target i (fun value => expr api a value = .ok (.Int n))
  | .Inline | .Scalar => False

def Loop (range : Range) (target : Slice S) (i : Nat) (body : Slice S) : Prop :=
  ∃ start stop max, Statement api a target i (.For (bytes range.position) start stop max body) ∧
    expr api a start = .ok (.Int 0#i64) ∧
    expr api a stop = .ok (.Ident (bytes range.count)) ∧
    expr api a max = .ok (.Int range.maximum)

/-- One contiguous transition. A range accounts for its full loop body and
returns the source operand from the count guard in the enclosing block. -/
def Matches (route : Route) (target : Slice S) (i : Nat) (inScope : Bool)
    (result : Matched E) : Prop :=
  match route.location with
  | .Single _ => Body api a route target i none inScope result
  | .Range range =>
    ∃ j body step,
      RangeCount api a range route.state target i j result.source ∧
      Loop api a range target j body ∧
      Body api a route body 0 result.source inScope step ∧
      step.next.val = body.val.length ∧ result.next.val = j + 1

end TransitionsSpec
