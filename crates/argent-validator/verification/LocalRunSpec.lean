import StateRunSpec

open Aeneas Aeneas.Std Validator AccessSpec TermRun
open Validator.check.access (Environment Matched)
open Validator.check.values (Terms)

namespace LocalRun

variable {A Ty S E V : Type}

/-- The first declaration is the active singleton. Input counts are
covered by SlotRun.Aligned. The same convention applies to the count
of each authorized, observed or spawned output range. -/
structure Aligned (env : Environment) (domain : Domain V)
    (bindings : SlotRun.Bindings V) (pre : SlotRun.Prelude V) : Prop where
  first : ∀ {input}, env.inputs.val[0]? = some input → input.origin = .Active ∧ input.range = none
  output : ∀ {output range}, output ∈ env.outputs.val → ValuesSpec.OutputRange output range →
    pre.lookup (bytes range.count.deref) = some (domain.num (bindings.count range))

/-- An unqualified identifier reads the active state under its resolved
field name. Length reads the count of the resolved declaration. -/
structure Source (api : check.access.Syntax A Ty S E) (a : A) (env : Environment)
    (domain : Domain V) (bindings : SlotRun.Bindings V) (active : Nat)
    (records : StateRun.Records V) (src : Eval E V) : Prop where
  field : ∀ {e h site label}, api.termsTreeInst.head a e = .ok h → h.kind = .Ident →
    api.site a e = .ok site → ValuesSpec.FirstSite env.active_fields.deref site label →
    src e (records.field (records.state active) (bytes label.deref))
  input : ∀ {e h handle input range}, api.termsTreeInst.head a e = .ok h → h.kind = .Length →
    Child api.termsTreeInst a e 0#usize handle → Resolves api a env handle input →
    input.range = some range → src e (domain.num (bindings.count range.position))
  output : ∀ {e h handle output range}, api.termsTreeInst.head a e = .ok h → h.kind = .Length →
    Child api.termsTreeInst a e 0#usize handle → ValuesSpec.ResolvesOutput api a env handle output →
    ValuesSpec.OutputRange output range → src e (domain.num (bindings.count range))

def Laws (terms : Terms A Ty S E) (a : A) (env : Environment) (domain : Domain V)
    (src dst : Eval E V) : Prop :=
  let tree := terms.accessSyntaxInst.termsTreeInst
  ∃ bindings pre records,
    Aligned env domain bindings pre ∧ SlotRun.Aligned env domain bindings pre ∧
    StateRun.Aligned env domain bindings pre records ∧
    Source terms.accessSyntaxInst a env domain bindings pre.active records src ∧
    SlotRun.Target tree a domain pre dst ∧ StateRun.Target tree a domain records dst

end LocalRun
