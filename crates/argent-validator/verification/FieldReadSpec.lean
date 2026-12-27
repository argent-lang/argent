import Validator

/-!
Field reads select declarations from the resolved environment and describe the
retained Sil expression using one-node observations. The parent compares any
returned index pair recursively. The range helper body is a separate obligation.
-/

open Aeneas Aeneas.Std Validator
open check.access (Environment Syntax Input InputField InputRange Output Matched Range)
open check.terms (Tree Kind)

namespace FieldReadSpec

variable {A T S E : Type}

/-- Bytes of an identifier, including the names of Sil primitives and helpers. -/
abbrev Name := List Nat

def spelling (label : String) : Name :=
  label.toUTF8.data.toList.map UInt8.toNat

def bytes (label : Slice U8) : Name :=
  label.val.map UScalar.val

/-- These observations come directly from the one-node AST readers. -/
def Shape (tree : Tree A T S E) (a : A) (e : E) (kind : Kind) (arity : Usize) : Prop :=
  ∃ head, tree.head a e = .ok head ∧ head.kind = kind ∧ head.arity = arity

def Named (tree : Tree A T S E) (a : A) (e : E) (kind : Kind) (arity : Usize)
    (label : Name) : Prop :=
  ∃ head, tree.head a e = .ok head ∧ head.kind = kind ∧ head.arity = arity ∧
    bytes head.name = label

def Literal (tree : Tree A T S E) (a : A) (e : E) (n : Int) : Prop :=
  ∃ head, tree.head a e = .ok head ∧ head.kind = .Int ∧ head.arity = 0#usize ∧
    head.number.val = n

def Child (tree : Tree A T S E) (a : A) (parent : E) (i : Usize) (child : E) : Prop :=
  ∃ label, tree.child a parent i = .ok (some (label, child)) ∧ label.val = []

/-- The handle resolves by its source span to the first matching row in the
resolution table. The row's ID indexes the input declaration. -/
def Resolves (api : check.access.Syntax A T S E) (a : A) (env : Environment)
    (handle : E) (input : Input) : Prop :=
  (∃ head, api.termsTreeInst.head a handle = .ok head ∧
    (head.kind = .Ident ∨ head.kind = .Field)) ∧
  ∃ (site : Usize × Usize) (row : Nat) (id : Usize), api.site a handle = .ok site ∧
    env.input_sites.val[row]? = some (site, id) ∧
    (∀ j < row, (env.input_sites.val[j]?).map Prod.fst ≠ some site) ∧
    env.inputs.val[id.val]? = some input

/-- The ordinal has a leading slot reserved for the active leader only in a
current-covenant range. The offset is outside the relative-index guard. -/
def firstSlot (range : InputRange) : Int :=
  range.position.start.val + if range.current then 1 else 0

def Offset (tree : Tree A T S E) (a : A) (ordinal relative : E) (start : Int) : Prop :=
  if start = 0 then ordinal = relative else
    ∃ base, Shape tree a ordinal .Add 2#usize ∧
      Child tree a ordinal 0#usize base ∧ Literal tree a base start ∧
      Child tree a ordinal 1#usize relative

/-- A literal is in bounds for every count that meets the range minimum. -/
def Guaranteed (tree : Tree A T S E) (a : A) (range : Range)
    (source : E) (n : Int) : Prop :=
  ∃ head, tree.head a source = .ok head ∧ head.kind = .Int ∧
    head.number.val = n ∧ 0 ≤ n ∧ n < range.minimum.val

/-- A literal can bypass the helper only inside the declared minimum. The
dynamic guard must receive the declared count and expose precisely its first
operand for the caller's recursive comparison of index expressions. -/
def CheckedIndex (tree : Tree A T S E) (a : A) (range : Range)
    (source relative : E) (hit : Matched E) : Prop :=
  (∃ n, Guaranteed tree a range source n ∧ Literal tree a relative n ∧
    hit.pair = some (source, relative) ∧ hit.checked_index_helper = false) ∨
  (∃ retained count, (¬ ∃ n, Guaranteed tree a range source n) ∧
    Named tree a relative .Call 2#usize (FieldReadSpec.spelling "gen__checked_range_index") ∧
    Child tree a relative 0#usize retained ∧ Child tree a relative 1#usize count ∧
    Named tree a count .Ident 0#usize (bytes range.count.slice) ∧
    hit.pair = some (source, retained) ∧ hit.checked_index_helper = true)

/-- The covenant primitive reads the binding from this range declaration.
The ordinal applies the range offset to the checked relative index. -/
def RangedSlot (tree : Tree A T S E) (a : A) (range : InputRange)
    (index target : E) (hit : Matched E) : Prop :=
  ∃ covenant ordinal relative,
    Named tree a target .Call 2#usize (FieldReadSpec.spelling "OpCovInputIdx") ∧
    Child tree a target 0#usize covenant ∧
    Named tree a covenant .Ident 0#usize (bytes range.covenant.slice) ∧
    Child tree a target 1#usize ordinal ∧ Offset tree a ordinal relative (firstSlot range) ∧
    CheckedIndex tree a range.position index relative hit ∧
    hit.child_pairs.val = [] ∧ hit.digest_helper = none

def Atom (hit : Matched E) : Prop :=
  hit.pair = none ∧ hit.child_pairs.val = [] ∧
    hit.checked_index_helper = false ∧ hit.digest_helper = none

def InputIndex (tree : Tree A T S E) (a : A) (input : Input) (index : E) : Prop :=
  match input.origin with
  | .Active => Shape tree a index .ActiveInputIndex 0#usize
  | .External indexName _ _ _ =>
      Named tree a index .Ident 0#usize (bytes indexName.deref)

/-- A row is selected by the first occurrence of its key. -/
def FirstSite (rows : Slice ((Usize × Usize) × V)) (site : Usize × Usize) (value : V) : Prop :=
  ∃ row : Nat, rows.val[row]? = some (site, value) ∧
    ∀ j < row, (rows.val[j]?).map Prod.fst ≠ some site

def OutputPath (output : Output) (localId : Usize) (member : Option (Slice U8)) : Prop :=
  output.local = localId ∧ output.member.map alloc.vec.Vec.deref = member

/-- A direct handle names an output local. A grouped handle reads
`local.outputs.member`. The first output declaration with the resolved path
supplies its location. -/
def ResolvesOutput (api : Syntax A T S E) (a : A) (env : Environment)
    (handle : E) (output : Output) : Prop :=
  let tree := api.termsTreeInst
  ∃ (root : E) (member : Option (Slice U8)) (site : Usize × Usize) (localId : Usize) (row : Nat),
    Shape tree a root .Ident 0#usize ∧
    ((root = handle ∧ member = none) ∨
      ∃ sectionNode h sh,
        tree.head a handle = .ok h ∧ h.kind = .Field ∧ member = some h.name ∧
        Child tree a handle 0#usize sectionNode ∧
        tree.head a sectionNode = .ok sh ∧ sh.kind = .Field ∧
        bytes sh.name = FieldReadSpec.spelling "outputs" ∧
        Child tree a sectionNode 0#usize root) ∧
    api.site a root = .ok site ∧ FirstSite env.locals.deref site localId ∧
    env.outputs.val[row]? = some output ∧ OutputPath output localId member ∧
    ∀ j < row, ∀ earlier, env.outputs.val[j]? = some earlier → ¬ OutputPath earlier localId member

/-- The first input field with the resolved source spelling. -/
def SelectsField (input : Input) (spelling : Slice U8) (slot : InputField) : Prop :=
  ∃ row : Nat, input.fields.val[row]? = some slot ∧ slot.name.deref = spelling ∧
    ∀ j < row, ∀ earlier, input.fields.val[j]? = some earlier → earlier.name.deref ≠ spelling

def ComponentAt (tree : Tree A T S E) (a : A)
    (components : alloc.vec.Vec (alloc.vec.Vec U8 × alloc.vec.Vec U8)) (target : E)
    (i : Usize) : Prop :=
  ∃ label binding child,
    components.val[i.val]? = some (label, binding) ∧
    tree.child a target i = .ok (some (label.deref, child)) ∧
    Named tree a child .Ident 0#usize (bytes binding.deref)

/-- A physical projection selects its bound identifier or a field of the
external state binding. An opened state is reassembled in declaration order
from the recorded component bindings. -/
def Projection (tree : Tree A T S E) (a : A)
    (env : Environment) (input : Input) (field : InputField) (target : E) : Prop :=
  match field.access with
  | .Unavailable => False
  | .Physical label =>
    match input.origin with
    | .Active => Named tree a target .Ident 0#usize (bytes label.deref)
    | .External _ binding readsState _ =>
      readsState = true ∧
      Named tree a target .Field 1#usize (bytes label.deref) ∧
      ∃ receiver, Child tree a target 0#usize receiver ∧
        Named tree a receiver .Ident 0#usize (bytes binding.deref)
  | .Opened id components =>
    ∃ state, env.states.val[id.val]? = some state ∧
      Named tree a target .Struct components.len (bytes state.sil_name.deref) ∧
      ∀ i : Usize, i.val < components.val.length → ComponentAt tree a components target i

def ComponentBinding (components : alloc.vec.Vec (alloc.vec.Vec U8 × alloc.vec.Vec U8))
    (spelling : Slice U8) (binding : alloc.vec.Vec U8) : Prop :=
  ∃ (row : Nat) (label : alloc.vec.Vec U8),
    components.val[row]? = some (label, binding) ∧ label.deref = spelling ∧
    ∀ j < row, ∀ earlier, components.val[j]? = some earlier → earlier.1.deref ≠ spelling

def OpenedMember (api : Syntax A T S E) (a : A) (env : Environment)
    (handle : E) (spelling : Slice U8) (binding : alloc.vec.Vec U8) : Prop :=
  ∃ site opened input slot id components,
    api.site a handle = .ok site ∧ FirstSite env.active_fields.deref site opened ∧
    env.inputs.val[0]? = some input ∧ SelectsField input opened.deref slot ∧
    slot.access = .Opened id components ∧ ComponentBinding components spelling binding

def IndexedRead (tree : Tree A T S E) (a : A) (target : E)
    (operation : ast.Read) (index : Slice U8) : Prop :=
  ∃ operand, tree.astSilInst.expr a target = .ok (.Indexed operation operand) ∧
    Named tree a operand .Ident 0#usize (bytes index)

inductive SingletonOutput (tree : Tree A T S E) (a : A)
    (out : Output) (spelling : Slice U8) (target : E) (hit : Matched E) : Prop where
  | value {index} : (out.location = .Single index ∨ out.location = .Dynamic index) →
      bytes spelling = FieldReadSpec.spelling "value" →
      IndexedRead tree a target .OutputValue index.deref → Atom hit →
      SingletonOutput tree a out spelling target hit
  | script {index} : out.location = .Dynamic index →
      bytes spelling = FieldReadSpec.spelling "scriptPubKey" →
      IndexedRead tree a target .OutputScriptPubKey index.deref → Atom hit →
      SingletonOutput tree a out spelling target hit

/-- Singleton input access either projects a declared state field or reads
value or covenant ID at the resolved input index. -/
inductive SingletonInput (tree : Tree A T S E) (a : A) (env : Environment)
    (input : Input) (spelling : Slice U8) (target : E) (hit : Matched E) : Prop where
  | projection {slot} : SelectsField input spelling slot →
      Projection tree a env input slot target → Atom hit →
      SingletonInput tree a env input spelling target hit
  | value {index} : bytes spelling = FieldReadSpec.spelling "value" →
      Shape tree a target .InputValue 1#usize →
      Child tree a target 0#usize index → InputIndex tree a input index → Atom hit →
      SingletonInput tree a env input spelling target hit
  | covenant {index} : bytes spelling = FieldReadSpec.spelling "cov_id" →
      Named tree a target .Call 1#usize (FieldReadSpec.spelling "OpInputCovenantId") →
      Child tree a target 0#usize index → InputIndex tree a input index → Atom hit →
      SingletonInput tree a env input spelling target hit

/-- The indexed collection is the named binding, and the subscript is the
relative index. This is shared by input field caches and spawned output slots. -/
def CacheIndex (tree : Tree A T S E) (a : A) (target : E)
    (cache : Slice U8) (relative : E) : Prop :=
  ∃ binding, Shape tree a target .Index 2#usize ∧
    Child tree a target 0#usize binding ∧ Named tree a binding .Ident 0#usize (bytes cache) ∧
    Child tree a target 1#usize relative

/-- An authored state cache is usable only when the external state has been
read and every field has an available projection. -/
def Complete (input : Input) : Prop :=
  input.authored = true ∧
  (∃ index binding direct, input.origin = .External index binding true direct) ∧
  ∀ field ∈ input.fields.val, field.access ≠ .Unavailable

/-- Field and metadata reads on a resolved input range. State reads use the
authored cache when complete and the field's own cache otherwise. -/
inductive RangedInput (tree : Tree A T S E) (a : A) (input : Input)
    (range : InputRange) (label : Slice U8) (index target : E) (hit : Matched E) : Prop where
  | value {slot} : bytes label = FieldReadSpec.spelling "value" →
      Shape tree a target .InputValue 1#usize → Child tree a target 0#usize slot →
      RangedSlot tree a range index slot hit → RangedInput tree a input range label index target hit
  | covenant {slot} : bytes label = FieldReadSpec.spelling "cov_id" →
      Named tree a target .Call 1#usize (FieldReadSpec.spelling "OpInputCovenantId") →
      Child tree a target 0#usize slot → RangedSlot tree a range index slot hit →
      RangedInput tree a input range label index target hit
  | field {slot relative} : SelectsField input label slot → slot.access ≠ .Unavailable →
      bytes label ≠ spelling "value" → bytes label ≠ spelling "cov_id" →
      ((Complete input ∧ Named tree a target .Field 1#usize (bytes label) ∧
        ∃ access, Child tree a target 0#usize access ∧ CacheIndex tree a access range.authored_cache.deref relative) ∨
       (¬ Complete input ∧ CacheIndex tree a target slot.cache.deref relative)) →
      CheckedIndex tree a range.position index relative hit →
      hit.child_pairs.val = [] → hit.digest_helper = none →
      RangedInput tree a input range label index target hit

/-- The ordinal for an authorized range uses the active input. The ordinal
for an observed range uses the resolved covenant. A spawned range takes its
absolute slot directly from the prelude's index cache. -/
inductive OutputSlot (tree : Tree A T S E) (a : A) (location : E) :
    check.access.OutputLocation → Range → E → Prop where
  | authorized {range relative binding ordinal} :
      Named tree a location .Call 2#usize (FieldReadSpec.spelling "OpAuthOutputIdx") →
      Child tree a location 0#usize binding → Shape tree a binding .ActiveInputIndex 0#usize →
      Child tree a location 1#usize ordinal → Offset tree a ordinal relative range.start.val →
      OutputSlot tree a location (.Authorized range) range relative
  | observed {range covenant relative binding ordinal} :
      Named tree a location .Call 2#usize (FieldReadSpec.spelling "OpCovOutputIdx") →
      Child tree a location 0#usize binding →
      Named tree a binding .Ident 0#usize (bytes covenant.deref) →
      Child tree a location 1#usize ordinal → Offset tree a ordinal relative range.start.val →
      OutputSlot tree a location (.Observed range covenant) range relative
  | spawned {range indices relative} : CacheIndex tree a location indices.deref relative →
      OutputSlot tree a location (.Spawned range indices) range relative

def RangedOutput (tree : Tree A T S E) (a : A) (output : Output)
    (index target : E) (hit : Matched E) : Prop :=
  ∃ location range relative, Shape tree a target .OutputValue 1#usize ∧
    Child tree a target 0#usize location ∧ OutputSlot tree a location output.location range relative ∧
    CheckedIndex tree a range index relative hit ∧ hit.child_pairs.val = [] ∧ hit.digest_helper = none

inductive RangedField (api : Syntax A T S E) (a : A) (env : Environment)
    (label : Slice U8) (array index target : E) (hit : Matched E) : Prop where
  | input {input range} : Resolves api a env array input → input.range = some range →
      RangedInput api.termsTreeInst a input range label index target hit →
      RangedField api a env label array index target hit
  | output {output} : ResolvesOutput api a env array output → bytes label = FieldReadSpec.spelling "value" →
      RangedOutput api.termsTreeInst a output index target hit →
      RangedField api a env label array index target hit

inductive QualifiedField (api : Syntax A T S E) (a : A) (env : Environment)
    (handle : E) (label : Slice U8) (target : E) (hit : Matched E) : Prop where
  | opened {binding} : OpenedMember api a env handle label binding →
      Named api.termsTreeInst a target .Ident 0#usize (bytes binding.deref) →
      Atom hit → QualifiedField api a env handle label target hit
  | singletonOutput {output} : ResolvesOutput api a env handle output →
      SingletonOutput api.termsTreeInst a output label target hit →
      QualifiedField api a env handle label target hit
  | singletonInput {input} : Resolves api a env handle input → input.range = none →
      SingletonInput api.termsTreeInst a env input label target hit →
      QualifiedField api a env handle label target hit
  | ranged {array index} : Shape api.termsTreeInst a handle .Index 2#usize →
      Child api.termsTreeInst a handle 0#usize array →
      Child api.termsTreeInst a handle 1#usize index →
      RangedField api a env label array index target hit → QualifiedField api a env handle label target hit

/-- The qualified field branch of the expression checker. -/
def Field (api : Syntax A T S E) (a : A) (env : Environment)
    (source target : E) (hit : Matched E) : Prop :=
  ∃ head handle, api.termsTreeInst.head a source = .ok head ∧ head.kind = .Field ∧
    Child api.termsTreeInst a source 0#usize handle ∧ QualifiedField api a env handle head.name target hit

/-- Success of the top-level checker at a source field establishes its full
read relation. The source head premise selects this branch of the checker. -/
def Sound : Prop :=
  ∀ {A T S E : Type} (api : Syntax A T S E) (a : A) (env : Environment)
    {source target : E} {head : check.terms.Head} {hit : Matched E},
    api.termsTreeInst.head a source = .ok head → head.kind = .Field →
    check.access.check api a env source target = .ok (.Ok (some hit)) →
    Field api a env source target hit

end FieldReadSpec
