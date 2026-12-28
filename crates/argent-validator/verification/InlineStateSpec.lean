import RouteBindingSpec

open Aeneas Aeneas.Std Validator TransitionsSpec
open check.transition (Route Materialized Matched)
open FrameRun (State)
open RouteStep (Invocation)
open EntryRun (Site)

namespace InlineState

/-- A singleton in the current frame whose validation call takes
the authored state without a layout wrapper. The compiler may use the
operand directly or store it once in a generated scalar local. -/
structure Shape (recipe : Route) (facts : Materialized) : Prop where
  single : ∃ label, recipe.location = .Single label
  state : recipe.state = .Inline ∨ recipe.state = .Scalar
  identity : IdentityLayout facts
  current : facts.proof = .Current
  plain : facts.selector = none

/-- The source expression determines the value, even when its storage
fields do not participate in the lineage invariant. -/
def claim {V : Type} (source : V → Prop) : RouteDemand.Check V :=
  .materialize fun ident value tail =>
    ident = check.transition.CURRENT_PROOF ∧ tail = [] ∧ source value

variable {a : Invocation} (c : Site a) (scope : check.values.Scope)
    (l : State Usize a.V) (r : State Statements.Bytes a.V) (x : a.E)

/-- The ordinary expression laws at the incoming source and target stores. -/
def Evaluation : Prop :=
  ∀ {s}, c.call.runtime.valid s r →
    EntryValue.Point c.values.TermsInst c.namesApi c.readers.values c.names c.key scope
      c.call.domain (a.effects.eval l) (c.call.runtime.dst s r) x

/-- The matched source operand and the two-argument validation call
suffice to derive the state demanded by the current-frame successor. -/
def Sound : Prop :=
  ∀ {a : Invocation} {c : Site a} {scope l r x} {recipe : Route} {actor facts}
    {ys i visible} {result : Matched a.E} {demand : RouteDemand.Demand a.V},
    recipe.output = .Current actor → Strategy recipe actor = none →
    actor.materialized = some facts → Shape recipe facts →
    RouteBody.Context c.transitions c.readers.transitions c.view c.call.runtime c.call.domain
      a.effects.world a.effects.validation →
    (∀ actual, result.source = some actual →
      Values.Fidelity c.values.TermsInst c.namesApi c.readers.values c.names c.key scope
        (ValuesSpec.Access c.values.TermsInst.accessSyntaxInst c.readers.values) x actual) →
    Evaluation c scope l r x →
    (∀ j, demand.expect j = claim (a.effects.eval l x)) →
    RouteCover.Items c.transitions c.readers.transitions c.call.runtime c.call.domain
      a.effects.world a.effects.scratch recipe r visible demand ys i result

end InlineState
