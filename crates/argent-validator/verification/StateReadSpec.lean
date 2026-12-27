import Validator

/-!
State access at the AST-reader boundary. The input declarations record the
bindings supplied by the validated prelude, including authored state caches.
The relations below specify which of those values the retained expression
uses and which operands still need recursive validation.
-/

open Aeneas Aeneas.Std Validator
open Validator.check.access (Dimension Environment Input InputField Matched Range StateField)
open Validator.check.terms (Kind Tree)

namespace StateReadSpec

variable {A T S E : Type}

def Shape (tree : Tree A T S E) (a : A) (e : E) (kind : Kind) (arity : Usize) : Prop :=
  ∃ h, tree.head a e = .ok h ∧ h.kind = kind ∧ h.arity = arity

def Named (tree : Tree A T S E) (a : A) (e : E) (kind : Kind) (arity : Usize)
    (spelling : Slice U8) : Prop :=
  ∃ h, tree.head a e = .ok h ∧ h.kind = kind ∧ h.arity = arity ∧ h.name = spelling

def Positional (tree : Tree A T S E) (a : A) (e : E) (i : Usize) (value : E) : Prop :=
  ∃ label, tree.child a e i = .ok (some (label, value)) ∧ label.val = []

def FirstRow (rows : List (K × V)) (key : K) (value : V) : Prop :=
  ∃ row : Nat, rows[row]? = some (key, value) ∧
    ∀ j < row, rows[j]?.map Prod.fst ≠ some key

def Resolves (api : check.access.Syntax A T S E) (a : A) (env : Environment)
    (handle : E) (input : Input) : Prop :=
  (∃ h, api.termsTreeInst.head a handle = .ok h ∧ (h.kind = .Ident ∨ h.kind = .Field)) ∧
  ∃ site id, api.site a handle = .ok site ∧ FirstRow env.input_sites.val site id ∧
    env.inputs.val[id.val]? = some input

def NoHelpers (hit : Matched E) : Prop :=
  hit.pair = none ∧ hit.checked_index_helper = false ∧ hit.digest_helper = none

def Atom (hit : Matched E) : Prop :=
  NoHelpers hit ∧ hit.child_pairs.val = []

/-- An opened field is a nominal struct whose children are exactly the
ordered component bindings in the prelude, including their field labels. -/
def Projection (tree : Tree A T S E) (a : A) (env : Environment)
    (input : Input) (field : InputField) (target : E) : Prop :=
  match field.access with
  | .Unavailable => False
  | .Physical spelling =>
    match input.origin with
    | .Active => Named tree a target .Ident 0#usize spelling.deref
    | .External _ binding readsState _ =>
      readsState = true ∧ Named tree a target .Field 1#usize spelling.deref ∧
      ∃ receiver, Positional tree a target 0#usize receiver ∧
        Named tree a receiver .Ident 0#usize binding.deref
  | .Opened id components =>
    ∃ state, env.states.val[id.val]? = some state ∧
      Named tree a target .Struct components.len state.sil_name.deref ∧
      ∀ i : Usize, i.val < components.val.length →
        ∃ spelling binding value, components.val[i.val]? = some (spelling, binding) ∧
          tree.child a target i = .ok (some (spelling.deref, value)) ∧
          Named tree a value .Ident 0#usize binding.deref

/-- A direct read uses the whole bound state. A reconstructed read gives
every field in input order its exact projection from the same input. -/
inductive Materialized (tree : Tree A T S E) (a : A) (env : Environment)
    (input : Input) (target : E) : Prop where
  | binding {index spelling} :
      input.origin = .External index spelling true true →
      Named tree a target .Ident 0#usize spelling.deref → Materialized tree a env input target
  | fields {state} :
      (∀ index binding, input.origin ≠ .External index binding true true) →
      env.states.val[input.state.val]? = some state →
      Named tree a target .Struct input.fields.len state.sil_name.deref →
      (∀ i : Usize, i.val < input.fields.val.length →
        ∃ field value, input.fields.val[i.val]? = some field ∧
          tree.child a target i = .ok (some (field.name.deref, value)) ∧
          Projection tree a env input field value) →
      Materialized tree a env input target

def CompleteRange (input : Input) : Prop :=
  input.authored = true ∧ (∃ index binding direct, input.origin = .External index binding true direct) ∧
    ∀ i : Usize, i.val < input.fields.val.length →
      ∃ field, input.fields.val[i.val]? = some field ∧ field.access ≠ .Unavailable

def Guaranteed (tree : Tree A T S E) (a : A) (r : Range) (index : E) (n : Int) : Prop :=
  ∃ h, tree.head a index = .ok h ∧ h.kind = .Int ∧ h.number.val = n ∧ 0 ≤ n ∧ n < r.minimum.val

def Literal (tree : Tree A T S E) (a : A) (e : E) (n : Int) : Prop :=
  ∃ h, tree.head a e = .ok h ∧ h.kind = .Int ∧ h.arity = 0#usize ∧ h.number.val = n

def checkedName : List Nat := "gen__checked_range_index".toUTF8.data.toList.map UInt8.toNat

/-- A safe literal is preserved. A dynamic index is delegated to the
recursive comparison, with the actual range count supplied to its guard. -/
inductive CheckedIndex (tree : Tree A T S E) (a : A) (r : Range)
    (source relative : E) (hit : Matched E) : Prop where
  | literal {n} : Guaranteed tree a r source n → Literal tree a relative n →
      hit.pair = some (source, relative) → hit.checked_index_helper = false →
      CheckedIndex tree a r source relative hit
  | guarded {retained count spelling} : (¬ ∃ n, Guaranteed tree a r source n) →
      Named tree a relative .Call 2#usize spelling → spelling.val.map UScalar.val = checkedName →
      Positional tree a relative 0#usize retained → Positional tree a relative 1#usize count →
      Named tree a count .Ident 0#usize r.count.deref →
      hit.pair = some (source, retained) → hit.checked_index_helper = true →
      CheckedIndex tree a r source relative hit

/-- The caller selects the source builtin. This relation identifies the
resolved operand and its exact retained state read. -/
inductive StateRead (api : check.access.Syntax A T S E) (a : A) (env : Environment)
    (source target : E) (hit : Matched E) : Prop where
  | singleton {h handle input} :
      api.termsTreeInst.head a source = .ok h → h.arity = 1#usize →
      Positional api.termsTreeInst a source 0#usize handle →
      Resolves api a env handle input → input.authored = true → input.range = none →
      Materialized api.termsTreeInst a env input target → Atom hit →
      StateRead api a env source target hit
  | ranged {h handle array index input range cache relative} :
      api.termsTreeInst.head a source = .ok h → h.arity = 1#usize →
      Positional api.termsTreeInst a source 0#usize handle →
      Shape api.termsTreeInst a handle .Index 2#usize →
      Positional api.termsTreeInst a handle 0#usize array →
      Positional api.termsTreeInst a handle 1#usize index →
      Resolves api a env array input → input.range = some range → CompleteRange input →
      Shape api.termsTreeInst a target .Index 2#usize →
      Positional api.termsTreeInst a target 0#usize cache →
      Named api.termsTreeInst a cache .Ident 0#usize range.authored_cache.deref →
      Positional api.termsTreeInst a target 1#usize relative →
      CheckedIndex api.termsTreeInst a range.position index relative hit →
      hit.child_pairs.val = [] → hit.digest_helper = none →
      StateRead api a env source target hit

/-- Constant dimensions follow the first resolved spelling, falling back to
the source spelling when the resolution table has no row. -/
def DimensionsAgree (env : Environment) (site i : Usize) : Dimension → Dimension → Prop
  | .Dynamic, .Dynamic | .Inferred, .Inferred => True
  | .Fixed n, .Fixed m => n = m
  | .Constant left, .Constant right =>
      (∃ spelling, FirstRow env.dimensions.val (site, i) spelling ∧ right = spelling.deref) ∨
        ((∀ row ∈ env.dimensions.val, row.1 ≠ (site, i)) ∧ right = left)
  | _, _ => False

def ArrayType (api : check.access.Syntax A T S E) (a : A) (env : Environment)
    (spelling : Slice U8) (source target : E) : Prop :=
  ∃ sourceName rank site,
    api.array_nominal a source = .ok (some (sourceName, rank)) ∧
    api.array_nominal a target = .ok (some (spelling, rank)) ∧
    api.type_site a source = .ok (some site) ∧
    ∀ i : Usize, i.val < rank.val → ∃ left right,
      api.array_dimension a source i = .ok (some left) ∧
      api.array_dimension a target i = .ok (some right) ∧ DimensionsAgree env site i left right

def SourceField (tree : Tree A T S E) (a : A) (source : E)
    (spelling : Slice U8) (start arity i : Usize) : Prop :=
  start.val ≤ i.val ∧ i.val < arity.val ∧
  (∃ value, tree.child a source i = .ok (some (spelling, value))) ∧
  ∀ j : Usize, start.val ≤ j.val → j.val < i.val →
    ∃ label value, tree.child a source j = .ok (some (label, value)) ∧ label ≠ spelling

def ExplicitComponent (tree : Tree A T S E) (a : A) (source : E) (i : Usize) : Prop :=
  ∃ label value h, tree.child a source i = .ok (some (label, value)) ∧
    tree.head a value = .ok h ∧ (h.kind = .Struct → h.name.val ≠ [])

/-- Every positional argument contributes its identity pair in order. -/
inductive Positions (tree : Tree A T S E) (a : A) (source target : E) :
    Nat → Nat → List (Usize × Usize) → Prop where
  | done {n} : Positions tree a source target n n []
  | next {i n pairs left right} :
      i.val < n → Positional tree a source i left → Positional tree a target i right →
      Positions tree a source target (i.val + 1) n pairs →
      Positions tree a source target i.val n ((i, i) :: pairs)

/-- The list follows the declaration order. Each supplied field contributes
one pair to the next target position. Supplied expanded fields exclude
anonymous struct literals, and virtual fields cannot be supplied. -/
inductive Fields (tree : Tree A T S E) (a : A) (source target : E) (arity : Usize) :
    List StateField → Nat → List (Usize × Usize) → Prop where
  | done : Fields tree a source target arity [] arity.val []
  | omitted {field rest n pairs} :
      (¬ ∃ i, SourceField tree a source field.name.deref 0#usize arity i) →
      Fields tree a source target arity rest n pairs →
      Fields tree a source target arity (field :: rest) n pairs
  | supplied {field rest i j pairs value} :
      SourceField tree a source field.name.deref 0#usize arity i →
      field.slot ≠ .Virtual →
      (∀ id, field.slot = .Expanded id → ExplicitComponent tree a source i) →
      tree.child a target j = .ok (some (field.name.deref, value)) →
      Fields tree a source target arity rest (j.val + 1) pairs →
      Fields tree a source target arity (field :: rest) j.val ((i, j) :: pairs)

/-- The source type is the declaration at the first row for its resolved
    type site. The constructor relation takes this declaration's ID. -/
def StateTypeAt (api : check.access.Syntax A T S E) (a : A) (env : Environment)
    (source : E) (id : Usize) : Prop :=
  ∃ site, api.type_site a source = .ok (some site) ∧ FirstRow env.type_sites.val site id

inductive Constructor (api : check.access.Syntax A T S E) (a : A) (env : Environment)
    (id : Usize) (source target : E) (hit : Matched E) : Prop where
  | positional {state arity} :
      env.states.val[id.val]? = some state → Shape api.termsTreeInst a source .New arity →
      Named api.termsTreeInst a target .New arity state.sil_name.deref →
      Positions api.termsTreeInst a source target 0 arity.val hit.child_pairs.val →
      NoHelpers hit → Constructor api a env id source target hit
  | array {state arity} :
      env.states.val[id.val]? = some state → Shape api.termsTreeInst a source .Array arity →
      Shape api.termsTreeInst a target .Array arity →
      ArrayType api a env state.sil_name.deref source target →
      Positions api.termsTreeInst a source target 0 arity.val hit.child_pairs.val →
      NoHelpers hit → Constructor api a env id source target hit
  | named {state arity} :
      env.states.val[id.val]? = some state → Shape api.termsTreeInst a source .Struct arity →
      Named api.termsTreeInst a target .Struct arity state.sil_name.deref →
      Fields api.termsTreeInst a source target arity state.fields.val 0 hit.child_pairs.val →
      NoHelpers hit → Constructor api a env id source target hit

/-- Both state leaves are proved independently of the other access rules. -/
structure Sound (api : check.access.Syntax A T S E) (a : A) : Prop where
  state : ∀ env source target hit,
    check.access.state.state api a env source target = .ok (some hit) →
    StateRead api a env source target hit
  constructor : ∀ env id source target hit,
    check.access.state.constructor api a env id source target = .ok (some hit) →
    Constructor api a env id source target hit

end StateReadSpec
