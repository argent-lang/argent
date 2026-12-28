import Validator

open Aeneas Aeneas.Std Validator
open Validator.check.access hiding field
open Validator.check.terms (Kind Tree)

namespace DigestSpec

/-! ## Observations of individual Sil nodes -/

variable {A T S E F : Type}

abbrev Name := List Nat

def spelling (s : String) : Name := s.toUTF8.data.toList.map UInt8.toNat

def bytes (s : Slice U8) : Name := s.val.map UScalar.val

def Shape (tree : Tree A T S E) (a : A) (e : E) (kind : Kind) (arity : Usize) : Prop :=
  ∃ h, tree.head a e = .ok h ∧ h.kind = kind ∧ h.arity = arity

def Named (tree : Tree A T S E) (a : A) (e : E) (kind : Kind) (arity : Usize)
    (label : Name) : Prop :=
  ∃ h, tree.head a e = .ok h ∧ h.kind = kind ∧ h.arity = arity ∧ bytes h.name = label

def Child (tree : Tree A T S E) (a : A) (parent : E) (i : Usize) (child : E) : Prop :=
  ∃ label, tree.child a parent i = .ok (some (label, child)) ∧ label.val = []

section
variable (tree : Tree A T S E) (a : A)

def Unary (e arg : E) (label : Name) : Prop :=
  Named tree a e .Call 1#usize label ∧ Child tree a e 0#usize arg

def Field (e receiver : E) (label : Name) : Prop :=
  Named tree a e .Field 1#usize label ∧ Child tree a e 0#usize receiver

def Hash (e payload : E) : Prop :=
  ∃ cast, Unary tree a e cast (spelling "blake3") ∧
    Unary tree a cast payload (spelling "byte[]")

def Empty (e : E) : Prop :=
  ∃ elements, tree.astSilInst.expr a e = .ok (.Array (.FixedBytes 0#usize) elements) ∧
    elements.val = []

def Concat (e left right : E) : Prop :=
  Shape tree a e .Add 2#usize ∧ Child tree a e 0#usize left ∧ Child tree a e 1#usize right

/-- Field encodings, including the signed integer conversion for booleans
and conversion of temporal values to integers. -/
def Encoding (e value : E) : Packing → Prop
  | .Int => Unary tree a e value (spelling "__as_cast_byte[8]")
  | .Temporal => ∃ int, Unary tree a e int (spelling "__as_cast_byte[8]") ∧
      Unary tree a int value (spelling "int")
  | .Bool => ∃ int, Unary tree a e int (spelling "__as_cast_byte[1]") ∧
      Unary tree a int value (spelling "__as_cast_int")
  | .Bytes => Unary tree a e value (spelling "byte[]")
  | .Unsupported => False

end

/-! ## Source bindings and state packing -/

def FirstSite (rows : Slice ((Usize × Usize) × V)) (site : Usize × Usize) (value : V) : Prop :=
  ∃ row : Nat, rows.val[row]? = some (site, value) ∧
    ∀ j < row, (rows.val[j]?).map Prod.fst ≠ some site

def Resolves (api : Syntax A T S E) (a : A) (env : Environment) (handle : E) (input : Input) : Prop :=
  (∃ h, api.termsTreeInst.head a handle = .ok h ∧ (h.kind = .Ident ∨ h.kind = .Field)) ∧
  ∃ site id, api.site a handle = .ok site ∧ FirstSite env.input_sites.deref site id ∧
    env.inputs.val[id.val]? = some input

def SelectsField (input : Input) (label : Slice U8) (slot : InputField) : Prop :=
  ∃ row : Nat, input.fields.val[row]? = some slot ∧ slot.name.deref = label ∧
    ∀ j < row, ∀ earlier, input.fields.val[j]? = some earlier → earlier.name.deref ≠ label

def ComponentAt (tree : Tree A T S E) (a : A)
    (components : alloc.vec.Vec (alloc.vec.Vec U8 × alloc.vec.Vec U8)) (target : E)
    (i : Usize) : Prop :=
  ∃ label binding child,
    components.val[i.val]? = some (label, binding) ∧
    tree.child a target i = .ok (some (label.deref, child)) ∧
    Named tree a child .Ident 0#usize (bytes binding.deref)

/-- A direct field uses the resolved physical binding, or reassembles the
opened value from its recorded component bindings in order. -/
def Projection (tree : Tree A T S E) (a : A) (env : Environment)
    (input : Input) (field : InputField) (target : E) : Prop :=
  match field.access with
  | .Unavailable => False
  | .Physical label =>
    match input.origin with
    | .Active => Named tree a target .Ident 0#usize (bytes label.deref)
    | .External _ binding readsState _ =>
      readsState = true ∧
      ∃ receiver, Field tree a target receiver (bytes label.deref) ∧
        Named tree a receiver .Ident 0#usize (bytes binding.deref)
  | .Opened id components =>
    ∃ state, env.states.val[id.val]? = some state ∧
      Named tree a target .Struct components.len (bytes state.sil_name.deref) ∧
      ∀ i : Usize, i.val < components.val.length → ComponentAt tree a components target i

/-- Every segment is present once, in state declaration order. Concatenation
extends the earlier on the right. -/
inductive Ordered (tree : Tree A T S E) (a : A) (part : StateField → E → Prop) :
    List StateField → E → Prop where
  | empty : Empty tree a payload → Ordered tree a part [] payload
  | one : part field payload → Ordered tree a part [field] payload
  | snoc : earlier ≠ [] → Concat tree a payload left right →
      Ordered tree a part earlier left → part field right → Ordered tree a part (earlier ++ [field]) payload

def InputPart (tree : Tree A T S E) (a : A) (env : Environment) (input : Input)
    (field : StateField) (part : E) : Prop :=
  ∃ slot retained, SelectsField input field.name.deref slot ∧ Encoding tree a part retained field.packing ∧
    match field.slot with
    | .Direct => Projection tree a env input slot retained
    | .Expanded _ => (∃ id components, slot.access = .Opened id components) ∧
        Named tree a retained .Ident 0#usize (bytes field.name.deref)
    | .Virtual => False

abbrev Path := List (Usize × Usize)

/-- Follow exactly the named fields on the path, beginning at the common
root identifier. Each path step is tied to a specific declaration. -/
inductive FieldPath (tree : Tree A T S E) (a : A) (env : Environment) (rootLabel : Option Name) :
    Path → E → Prop where
  | root : rootLabel = some label → Named tree a e .Ident 0#usize label → FieldPath tree a env rootLabel [] e
  | field {id index : Usize} {state : State} {field : StateField} : env.states.val[id.val]? = some state → state.fields.val[index.val]? = some field →
      FieldPath tree a env rootLabel path receiver → Field tree a e receiver (bytes field.name.deref) →
      FieldPath tree a env rootLabel (path ++ [(id, index)]) e

mutual

/-- Hash the ordered representation of this state. An expanded field
contributes its own nested digest, using the extended path from the same
root. A direct leaf contributes its encoded projection. -/
inductive AuthoredHash (tree : Tree A T S E) (a : A) (env : Environment) (label : Option Name) :
    Usize → Path → E → Prop where
  | hash {id : Usize} {state : State} : env.states.val[id.val]? = some state → Hash tree a e payload →
      AuthoredParts tree a env label id path state.fields.val payload →
      AuthoredHash tree a env label id path e

inductive AuthoredParts (tree : Tree A T S E) (a : A) (env : Environment) (label : Option Name) :
    Usize → Path → List StateField → E → Prop where
  | empty {id : Usize} : Empty tree a payload → AuthoredParts tree a env label id path [] payload
  | one {id : Usize} : AuthoredPart tree a env label id path 0 field payload →
      AuthoredParts tree a env label id path [field] payload
  | snoc {id : Usize} : earlier ≠ [] → Concat tree a payload left right →
      AuthoredParts tree a env label id path earlier left →
      AuthoredPart tree a env label id path earlier.length field right →
      AuthoredParts tree a env label id path (earlier ++ [field]) payload

inductive AuthoredPart (tree : Tree A T S E) (a : A) (env : Environment) (label : Option Name) :
    Usize → Path → Nat → StateField → E → Prop where
  | direct {id : Usize} {field : StateField} : field.slot = .Direct → Encoding tree a e value field.packing →
      FieldPath tree a env label path receiver → Field tree a value receiver (bytes field.name.deref) →
      AuthoredPart tree a env label id path index field e
  | expanded {slot id : Usize} {state : State} {field : StateField} :
      field.slot = .Expanded nested → slot.val = index →
      env.states.val[id.val]? = some state → state.fields.val[slot.val]? = some field →
      Encoding tree a e value field.packing →
      AuthoredHash tree a env label nested (path ++ [(id, slot)]) value →
      AuthoredPart tree a env label id path index field e

end

/-- The schema has a finite packing tree with supported encodings at all
fields. Virtual fields cannot enter that tree. -/
inductive Packable (env : Environment) : Usize → Prop where
  | state {id : Usize} {state : State} : env.states.val[id.val]? = some state →
      (∀ field ∈ state.fields.val, field.packing ≠ .Unsupported ∧ field.slot ≠ .Virtual) →
      (∀ field ∈ state.fields.val, ∀ nested, field.slot = .Expanded nested → Packable env nested) →
      Packable env id

/-! ## Access and helper certificates -/

def SiteState (api : Syntax A T S E) (a : A) (env : Environment) (value : E) (id : Usize) : Prop :=
  ∃ site, api.site a value = .ok site ∧ FirstSite env.digest_sites.deref site id

def RangedState (api : Syntax A T S E) (a : A) (env : Environment) (value : E) (id : Usize) : Prop :=
  let tree := api.termsTreeInst
  ∃ handle array index input range, Unary tree a value handle (spelling "state") ∧
    Shape tree a handle .Index 2#usize ∧ Child tree a handle 0#usize array ∧
    Child tree a handle 1#usize index ∧ Resolves api a env array input ∧
    input.range = some range ∧ input.state = id

/-- Inline packing can reuse a source identifier or a resolved physical
field of the active input. These reads can be shared across all projections. -/
def InlineSource (api : Syntax A T S E) (a : A) (env : Environment) (value : E) : Prop :=
  Shape api.termsTreeInst a value .Ident 0#usize ∨
    ∃ site label input slot physical, api.site a value = .ok site ∧
      FirstSite env.active_fields.deref site label ∧ env.inputs.val[0]? = some input ∧
      SelectsField input label.deref slot ∧ slot.access = .Physical physical

/-- All leaves share the identifier represented by the returned comparison
operand. When there is no representative, the packing is independent of
the root label and has no identifier projections. -/
def FromRoot (tree : Tree A T S E) (a : A) (root : Option E) (packing : Option Name → Prop) : Prop :=
  match root with
  | none => ∀ label, packing label
  | some representative => ∃ label, Named tree a representative .Ident 0#usize label ∧ packing (some label)

/-- Only the operand comparison and the selected digest helper can remain
as obligations. The parent compares operands. Helper bodies require a separate proof. -/
def Obligations (hit : Matched E) (pair : Option (E × E)) (helper : Option Usize) : Prop :=
  hit.pair = pair ∧ hit.child_pairs.val = [] ∧ hit.checked_index_helper = false ∧ hit.digest_helper = helper

inductive Lowering (api : Syntax A T S E) (a : A) (env : Environment)
    (source target : E) (hit : Matched E) : Prop where
  | input {input : Input} {state : State} : (∃ h, api.termsTreeInst.head a source = .ok h ∧ h.arity = 1#usize) →
      Child api.termsTreeInst a source 0#usize value →
      Unary api.termsTreeInst a value handle (spelling "state") →
      Resolves api a env handle input → input.authored = true → input.range = none →
      env.states.val[input.state.val]? = some state →
      Hash api.termsTreeInst a target payload →
      Ordered api.termsTreeInst a (InputPart api.termsTreeInst a env input) state.fields.val payload →
      Obligations hit none none → Lowering api a env source target hit
  | inline {id : Usize} : (∃ h, api.termsTreeInst.head a source = .ok h ∧ h.arity = 1#usize) →
      Child api.termsTreeInst a source 0#usize value → SiteState api a env value id →
      InlineSource api a env value →
      FromRoot api.termsTreeInst a root (fun label => AuthoredHash api.termsTreeInst a env label id [] target) →
      Obligations hit (root.map (fun e => (value, e))) none → Lowering api a env source target hit
  | helper {id : Usize} {state : State} : (∃ h, api.termsTreeInst.head a source = .ok h ∧ h.arity = 1#usize) →
      Child api.termsTreeInst a source 0#usize value →
      (SiteState api a env value id ∨ RangedState api a env value id) →
      env.states.val[id.val]? = some state → Packable env id →
      Unary api.termsTreeInst a target arg (bytes state.digest_helper.deref) →
      Obligations hit (some (value, arg)) (some id) → Lowering api a env source target hit

def Sound : Prop :=
  ∀ {A T S E : Type} (api : Syntax A T S E) (a : A) env source target hit,
    check.access.digest.digest api a env source target = .ok (some hit) →
    Lowering api a env source target hit

namespace Execution

abbrev Bytes := List U8

/-- The runtime interpretation of values and the existing Sil primitives.
The same encoding and hash operations are used for the source state digest. -/
structure Primitives (V : Type) where
  array : Bytes → V
  field : V → Name → V
  encode : Packing → V → Bytes
  blake3 : Bytes → Bytes

/-- Closure of the local interpretation under the packing operations.
For backward validation we use "every successful result equals this value".
No evaluation of an unused identifier is required. -/
structure Evaluation (tree : Tree A T S E) (a : A) (ops : Primitives V)
    (eval : E → V → Prop) : Prop where
  field : ∀ {e receiver label value}, Field tree a e receiver label →
    eval receiver value → eval e (ops.field value label)
  empty : ∀ {e}, Empty tree a e → eval e (ops.array [])
  concat : ∀ {e left right xs ys}, Concat tree a e left right →
    eval left (ops.array xs) → eval right (ops.array ys) → eval e (ops.array (xs ++ ys))
  encode : ∀ {e operand packing value}, Encoding tree a e operand packing →
    eval operand value → eval e (ops.array (ops.encode packing value))
  hash : ∀ {e payload xs}, Hash tree a e payload → eval payload (ops.array xs) →
    eval e (ops.array (ops.blake3 xs))

mutual
/-- For authored state, the source payload is determined by the declaration
and runtime record. An expanded slot contributes the encoding of its
child's digest. No retained expression occurs in this relation. -/
inductive StateBytes (ops : Primitives V) (env : Environment) : V → Usize → Bytes → Prop where
  | state {id : Usize} {decl : State} : env.states.val[id.val]? = some decl →
      FieldsBytes ops env record decl.fields.val payload → StateBytes ops env record id payload

inductive FieldsBytes (ops : Primitives V) (env : Environment) : V → List StateField → Bytes → Prop where
  | empty : FieldsBytes ops env record [] []
  | cons : LeafBytes ops env record field xs → FieldsBytes ops env record rest ys →
      FieldsBytes ops env record (field :: rest) (xs ++ ys)

inductive LeafBytes (ops : Primitives V) (env : Environment) : V → StateField → Bytes → Prop where
  | direct {field : StateField} : field.slot = .Direct → field.packing ≠ .Unsupported →
      LeafBytes ops env record field (ops.encode field.packing (ops.field record (bytes field.name.deref)))
  | expanded {field : StateField} : field.slot = .Expanded nested → field.packing ≠ .Unsupported →
      StateBytes ops env (ops.field record (bytes field.name.deref)) nested payload →
      LeafBytes ops env record field (ops.encode field.packing (ops.array (ops.blake3 payload)))
end

/-- Singleton input slots provide the already opened digest or the value
of a direct field. The retained bindings must agree with those slot values. -/
structure InputBindings (tree : Tree A T S E) (a : A) (env : Environment) (input : Input)
    (fields : List StateField) (eval : E → V → Prop) (slotValue : InputField → V) : Prop where
  direct : ∀ {field : StateField} {slot e}, field ∈ fields → SelectsField input field.name.deref slot →
    field.slot = .Direct → Projection tree a env input slot e → eval e (slotValue slot)
  expanded : ∀ {field : StateField} {slot nested id components e}, field ∈ fields →
    SelectsField input field.name.deref slot → field.slot = .Expanded nested →
    slot.access = .Opened id components →
    Named tree a e .Ident 0#usize (bytes field.name.deref) → eval e (slotValue slot)

def InputBytes (ops : Primitives V) (input : Input) (slotValue : InputField → V)
    (fields : List StateField) (payload : Bytes) : Prop :=
  ∃ chunks, List.Forall₂ (fun field chunk => ∃ slot, SelectsField input field.name.deref slot ∧
    chunk = ops.encode field.packing (slotValue slot)) fields chunks ∧ payload = chunks.flatten

end Execution

end DigestSpec
