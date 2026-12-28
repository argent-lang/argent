import SlotRunSpec

open Aeneas Aeneas.Std Validator AccessSpec TermRun
open Validator.check.access (Environment Input InputField InputRange Matched)
open Validator.check.terms (Tree Head)
open Validator.check.values (Terms)

namespace StateRun

/-- State at each transaction input, with ordinary field and array reads.
Values of one nominal record type are determined by its declared fields. -/
structure Records (V : Type) where
  state : Nat → V
  typed : V → Name → Prop
  labels : Name → List Name
  field : V → Name → V
  index : V → Int → Option V
  ext : ∀ {x y ty}, typed x ty → typed y ty →
    (∀ label ∈ labels ty, field x label = field y label) → x = y

variable {A Ty S E V : Type}

def slotValue (bindings : SlotRun.Bindings V) (records : Records V)
    (input : Input) (field : InputField) : V :=
  records.field (records.state (bindings.single input)) (bytes field.name.deref)

/-- Prelude and layout facts at this program point. An opened slot has a
nominal type and one binding per component. No expression occurs here. -/
structure Aligned (env : Environment) (domain : Domain V) (bindings : SlotRun.Bindings V)
    (pre : SlotRun.Prelude V) (records : Records V) : Prop where
  direct : ∀ {input : Input} {i label}, input ∈ env.inputs.val → input.range = none →
    input.authored = true → input.origin = .External i label true true →
    pre.lookup (bytes label.deref) = some (records.state (bindings.single input))
  layout : ∀ {input : Input} {decl}, input ∈ env.inputs.val → input.range = none →
    input.authored = true → env.states.val[input.state.val]? = some decl →
    records.typed (records.state (bindings.single input)) (bytes decl.sil_name.deref) ∧
    records.labels (bytes decl.sil_name.deref) = input.fields.val.map (fun f => bytes f.name.deref)
  active : ∀ {input : Input} {f : InputField} {label}, input ∈ env.inputs.val →
    input.range = none → f ∈ input.fields.val → f.access = .Physical label →
    input.origin = .Active → pre.lookup (bytes label.deref) = some (slotValue bindings records input f)
  external : ∀ {input : Input} {f : InputField} {label i binding direct}, input ∈ env.inputs.val →
    input.range = none → f ∈ input.fields.val → f.access = .Physical label →
    input.origin = .External i binding true direct →
    ∃ raw, pre.lookup (bytes binding.deref) = some raw ∧
      records.field raw (bytes label.deref) = slotValue bindings records input f
  opened : ∀ {input : Input} {f : InputField} {id components decl}, input ∈ env.inputs.val →
    input.range = none → f ∈ input.fields.val → f.access = .Opened id components →
    env.states.val[id.val]? = some decl →
    records.typed (slotValue bindings records input f) (bytes decl.sil_name.deref) ∧
    records.labels (bytes decl.sil_name.deref) = components.val.map (fun c => bytes c.1.deref)
  component : ∀ {input : Input} {f : InputField} {id components label binding},
    input ∈ env.inputs.val → input.range = none → f ∈ input.fields.val →
    f.access = .Opened id components → (label, binding) ∈ components.val →
    pre.lookup (bytes binding.deref) =
      some (records.field (slotValue bindings records input f) (bytes label.deref))
  cache : ∀ {input : Input} {range : InputRange} {q}, input ∈ env.inputs.val →
    input.range = some range → StateReadSpec.CompleteRange input →
    0 ≤ q → q < bindings.count range.position →
    ∃ slot array, SlotRun.Selected domain bindings range q slot ∧
      pre.lookup (bytes range.authored_cache.deref) = some array ∧
      records.index array q = some (records.state slot)

variable (tree : Tree A Ty S E) (a : A) (domain : Domain V) (records : Records V)

/-- Inversion at one Sil node. A successful struct literal has the value
of each supplied child at the child's field label. -/
structure Target (dst : Eval E V) : Prop where
  field : ∀ {e receiver label value}, Named tree a e .Field 1#usize label →
    Child tree a e 0#usize receiver → dst e value →
    ∃ raw, dst receiver raw ∧ value = records.field raw label
  record : ∀ {e arity ty value}, Named tree a e .Struct arity ty → dst e value →
    records.typed value ty ∧
    ∀ {i : Usize} {label child}, i.val < arity.val →
      tree.child a e i = .ok (some (label, child)) → dst child (records.field value (bytes label))
  index : ∀ {e array index value}, Shape tree a e .Index 2#usize →
    Child tree a e 0#usize array → Child tree a e 1#usize index → dst e value →
    ∃ values q, dst array values ∧ dst index (domain.num q) ∧ records.index values q = some value

/-- A source state read takes the selected input slot as its argument. -/
def Source (src : Eval E V) : Prop :=
  ∀ {e handle slot}, Named tree a e .Call 1#usize (spelling "state") →
    Child tree a e 0#usize handle → src handle (domain.num (slot : Nat)) → src e (records.state slot)

def Laws (terms : Terms A Ty S E) (a : A) (env : Environment) (domain : Domain V)
    (src dst : Eval E V) : Prop :=
  let t := terms.accessSyntaxInst.termsTreeInst
  ∃ bindings pre records, Aligned env domain bindings pre records ∧
    SlotRun.Source terms a env domain bindings src ∧ SlotRun.Target t a domain pre dst ∧
    SlotRun.Bounds t a env domain src dst bindings ∧
    Source t a domain records src ∧ Target t a domain records dst

end StateRun
