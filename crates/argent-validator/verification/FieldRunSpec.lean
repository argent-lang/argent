import StateRunSpec

open Aeneas Aeneas.Std Validator TermRun AccessSpec FieldReadSpec
open Validator.check.access (Environment Input InputField InputRange Output Range Syntax)
open Validator.check.terms (Tree)
open Validator.check.values (Terms)

namespace FieldRun

/-- The transaction and the source bindings for one entry. Output lists
are ordered by the authorizing input or the observed covenant. Spawned
outputs have their own list of absolute transaction indices. -/
structure World (V : Type) where
  inputs : SlotRun.Bindings V
  records : StateRun.Records V
  read : ast.Read → Nat → Option V
  covenant : Nat → Option V
  single : Output → Nat
  group : Output → V
  active : Nat
  authorized : Nat → List Nat
  observed : V → List Nat
  spawned : Output → List Nat

variable {A Ty S E V : Type}

/-- Output range positions use no leader offset. A spawned range starts
at position zero in its private list. -/
def outputSlots (w : World V) (out : Output) : List Nat :=
  match out.location with
  | .Authorized r => (w.authorized w.active).drop r.start.val.toNat
  | .Observed r _ => (w.observed (w.group out)).drop r.start.val.toNat
  | .Spawned _ _ => w.spawned out
  | _ => []

structure Aligned (env : Environment) (domain : Domain V) (w : World V)
    (pre : SlotRun.Prelude V) : Prop where
  active : pre.active = w.active
  first : ∀ {input : Input}, env.inputs.val[0]? = some input → input.range = none
  cache : ∀ {input : Input} {r : InputRange} {f : InputField} {q},
    input ∈ env.inputs.val → input.range = some r → ¬ Complete input →
    f ∈ input.fields.val → f.access ≠ .Unavailable →
    0 ≤ q → q < w.inputs.count r.position →
    ∃ slot array, SlotRun.Selected domain w.inputs r q slot ∧
      pre.lookup (bytes f.cache.deref) = some array ∧
      w.records.index array q = some (w.records.field (w.records.state slot) (bytes f.name.deref))
  single : ∀ {out : Output} {label}, out ∈ env.outputs.val →
    (out.location = .Single label ∨ out.location = .Dynamic label) →
    pre.lookup (bytes label.deref) = some (domain.num (w.single out))
  start : ∀ {out : Output} {r : Range}, out ∈ env.outputs.val → ValuesSpec.OutputRange out r →
    0 ≤ r.start.val
  observed : ∀ {out : Output} {r label}, out ∈ env.outputs.val → out.location = .Observed r label →
    pre.lookup (bytes label.deref) = some (w.group out)
  spawned : ∀ {out : Output} {r : Range} {label q}, out ∈ env.outputs.val →
    out.location = .Spawned r label → 0 ≤ q → q < w.inputs.count r →
    ∃ array slot, pre.lookup (bytes label.deref) = some array ∧
      w.records.index array q = some (domain.num (slot : Nat)) ∧ (w.spawned out)[q.toNat]? = some slot

/-- Two views of transaction reads occur in the Sil reader. -/
inductive Read (tree : Tree A Ty S E) (a : A) (e operand : E) : ast.Read → Prop where
  | value : tree.astSilInst.expr a e = .ok (.Indexed .OutputValue operand) →
      Read tree a e operand .OutputValue
  | script : tree.astSilInst.expr a e = .ok (.Indexed .OutputScriptPubKey operand) →
      Read tree a e operand .OutputScriptPubKey
  | input : Shape tree a e .InputValue 1#usize → Child tree a e 0#usize operand →
      Read tree a e operand .InputValue
  | output : Shape tree a e .OutputValue 1#usize → Child tree a e 0#usize operand →
      Read tree a e operand .OutputValue

structure Target (tree : Tree A Ty S E) (a : A) (domain : Domain V) (w : World V)
    (dst : Eval E V) : Prop where
  read : ∀ {e operand op value}, Read tree a e operand op → dst e value →
    ∃ slot : Nat, dst operand (domain.num slot) ∧ w.read op slot = some value
  covenant : ∀ {e operand value}, Named tree a e .Call 1#usize (spelling "OpInputCovenantId") →
    Child tree a e 0#usize operand → dst e value →
    ∃ slot : Nat, dst operand (domain.num slot) ∧ w.covenant slot = some value
  authorized : ∀ {e base ordinal value}, Named tree a e .Call 2#usize (spelling "OpAuthOutputIdx") →
    Child tree a e 0#usize base → Child tree a e 1#usize ordinal → dst e value →
    ∃ active i slot : Nat, dst base (domain.num active) ∧ dst ordinal (domain.num i) ∧
      (w.authorized active)[i]? = some slot ∧ value = domain.num slot
  observed : ∀ {e base ordinal value}, Named tree a e .Call 2#usize (spelling "OpCovOutputIdx") →
    Child tree a e 0#usize base → Child tree a e 1#usize ordinal → dst e value →
    ∃ id, ∃ i slot : Nat, dst base id ∧ dst ordinal (domain.num i) ∧
      (w.observed id)[i]? = some slot ∧ value = domain.num slot

variable (api : Syntax A Ty S E) (a : A) (env : Environment) (domain : Domain V)
    (w : World V) (src : Eval E V)

/-- The source reads the slot of the resolved handle, with a relative
subscript only for a ranged declaration. -/
inductive InputAt (handle : E) (input : Input) : Nat → Prop where
  | single : Resolves api a env handle input → input.range = none →
      InputAt handle input (w.inputs.single input)
  | ranged {array index r q slot} :
      Shape api.termsTreeInst a handle .Index 2#usize →
      Child api.termsTreeInst a handle 0#usize array → Child api.termsTreeInst a handle 1#usize index →
      Resolves api a env array input → input.range = some r → src index (domain.num q) →
      SlotRun.Selected domain w.inputs r q slot → InputAt handle input slot

inductive OutputAt (handle : E) (out : Output) : Nat → Prop where
  | single {label} : ResolvesOutput api a env handle out →
      (out.location = .Single label ∨ out.location = .Dynamic label) →
      OutputAt handle out (w.single out)
  | ranged {array index r q slot} :
      Shape api.termsTreeInst a handle .Index 2#usize →
      Child api.termsTreeInst a handle 0#usize array → Child api.termsTreeInst a handle 1#usize index →
      ResolvesOutput api a env array out → ValuesSpec.OutputRange out r →
      src index (domain.num q) → 0 ≤ q → q < w.inputs.count r →
      (outputSlots w out)[q.toNat]? = some slot → OutputAt handle out slot

def At (e handle : E) (label : Slice U8) : Prop :=
  ∃ h, api.termsTreeInst.head a e = .ok h ∧ h.kind = .Field ∧
    Child api.termsTreeInst a e 0#usize handle ∧ h.name = label

/-- Source field rules use the resolved declaration and the corresponding
transaction data. Only the dynamic singleton exposes a script. -/
structure Source : Prop where
  opened : ∀ {e handle label site opened input f}, At api a e handle label →
    api.site a handle = .ok site → FirstSite env.active_fields.deref site opened →
    env.inputs.val[0]? = some input → SelectsField input opened.deref f →
    (∃ id components key binding, f.access = .Opened id components ∧
      (key, binding) ∈ components.val ∧ key.deref = label) →
    src e (w.records.field (StateRun.slotValue w.inputs w.records input f) (bytes label))
  projection : ∀ {e handle label input slot f}, At api a e handle label →
    InputAt api a env domain w src handle input slot → ProjectionAllowed input label →
    SelectsField input label f → f.access ≠ .Unavailable →
    src e (w.records.field (w.records.state slot) (bytes label))
  metadata : ∀ {e handle label input slot value}, At api a e handle label →
    InputAt api a env domain w src handle input slot →
    (input.range = none → MetadataAllowed input label) →
    ((bytes label = spelling "value" ∧ w.read .InputValue slot = some value) ∨
     (bytes label = spelling "cov_id" ∧ w.covenant slot = some value)) → src e value
  output : ∀ {e handle label out slot value}, At api a e handle label →
    OutputAt api a env domain w src handle out slot →
    ((bytes label = spelling "value" ∧ w.read .OutputValue slot = some value) ∨
     (bytes label = spelling "scriptPubKey" ∧ (∃ index, out.location = .Dynamic index) ∧
       w.read .OutputScriptPubKey slot = some value)) → src e value

structure Context (pre : SlotRun.Prelude V) (dst : Eval E V) : Prop where
  aligned : Aligned env domain w pre
  inputs : SlotRun.Aligned env domain w.inputs pre
  records : StateRun.Aligned env domain w.inputs pre w.records
  slots : SlotRun.Target api.termsTreeInst a domain pre dst
  states : StateRun.Target api.termsTreeInst a domain w.records dst
  bounds : SlotRun.Bounds api.termsTreeInst a env domain src dst w.inputs
  outputs : ∀ {out : Output} {r}, out ∈ env.outputs.val → ValuesSpec.OutputRange out r →
    IndexRun.Bounded api.termsTreeInst a domain src dst r (w.inputs.count r)
  source : Source api a env domain w src
  target : Target api.termsTreeInst a domain w dst

def Laws (terms : Terms A Ty S E) (a : A) (env : Environment) (domain : Domain V)
    (src dst : Eval E V) : Prop :=
  ∃ w pre, Context terms.accessSyntaxInst a env domain w src pre dst

end FieldRun
