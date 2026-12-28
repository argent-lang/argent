import EntryRunSpec

open Aeneas Aeneas.Std Validator
open RouteStep (Invocation)
open EntryRun (Site)

namespace RouteBinding

variable {a : Invocation} (c : Site a)

/-- A route policy may be replaced when it supplies the obligations for
the same source node, recipe, store, matched span and demanded items. Preserve
the related frames and the operand check from the authored walk. -/
def Supplies (p q : AuthRun.Binding a.R a.V) : Prop :=
  RouteBody.Context c.transitions c.readers.transitions c.view c.call.runtime c.call.domain
    a.effects.world a.effects.validation →
  ∀ {s r}, c.call.runtime.valid s r →
    ∀ {external x l plan visible ys i} {result : check.transition.Matched a.E},
      a.api.route c.readers.source x = .ok (some plan) →
      ∀ {scope}, FrameRun.Related scope l r →
      AuthRun.StateOperand c.values c.namesApi c.readers c.names c.key scope plan.state result.source →
      let items := RouteCover.Items c.transitions c.readers.transitions c.call.runtime
        c.call.domain a.effects.world a.effects.scratch plan.facts r visible
        (a.effects.demand external x l) ys i result
      p external x l r plan.facts items → q external x l r plan.facts items

abbrev Walk := AuthRun.ReadyWith c.functions c.values c.transitions c.bindings
  c.codec c.namesApi a.api c.readers c.names c.key c.call c.scripts a.effects

/-- Replacing the source of route evidence preserves the other obligations
through the complete authored walk, including nested branches. -/
def Sound : Prop :=
  ∀ {a : Invocation} {c : Site a} {p q : AuthRun.Binding a.R a.V},
    Supplies c p q → ∀ {depth xs ys ep start},
      Walk c p depth xs ys ep start → Walk c q depth xs ys ep start

end RouteBinding
