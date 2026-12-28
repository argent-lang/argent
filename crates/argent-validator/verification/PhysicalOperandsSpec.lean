import PhysicalSpanSpec
import RouteStepSpec

open Aeneas Aeneas.Std Validator
open Lineage (Hashes Plan Actor Env Output)
open RouteStep (Invocation)

namespace PhysicalOperands

abbrev Layouts := Actor → List PhysicalSpan.Field

/-- A materialized route supplies the tag and evaluated template
arguments and the individual pushes of its state operand. This law
never requests the size or decoded representation of the whole state. -/
def Local {V : Type} (layouts : Layouts) (codec : RouteCoin.Codec V)
    (h : Hashes) (owner : Actor) (env : Env) : RouteDemand.Check V → Output → Prop
  | .exact, .exact => True
  | .fixed lock, .fixed _ constant => lock = constant
  | .materialize accept, .materialized target recipes =>
      ∀ ident state tail, accept ident state tail →
        (∀ bytes, codec.encode state bytes → ∀ actor, target.Chooses owner actor →
          ∃ payloads, PhysicalSpan.Packed (layouts actor) payloads bytes ∧
            PhysicalSpan.Readbacks h env recipes (layouts actor) payloads) ∧
        ∃ expected, RouteCoin.Arguments codec ident tail expected ∧
          RouteCoin.Expected h env target expected
  | _, _ => False

abbrev AtUses (layouts : Layouts) (h : Hashes) (p : Plan) (bindings : Nat → Assign.Bindings)
    (a : Invocation) :=
  RouteStep.Observations h p bindings a (Local layouts a.codec h a.entry.caller.val a.env)

/-- For each reached route and iteration the transport checker supplies
membership of the chosen destination. Only admitted actors need a
decoder model. The physical spans give layout agreement at that site. -/
def Sound : Prop :=
  ∀ {layouts : Layouts} {h p entries bindings} {a : Invocation},
    RouteOutput.Covers h p entries bindings →
    (∀ actor ∈ p.actors, PhysicalSpan.Models p actor (layouts actor)) →
    entries.val[a.e]? = some a.entry → TracePaths.Readers a.api a.q a.read →
    Paths.Coverage a.read a.project (.block a.nodes) a.entry.routes.val →
    AtUses layouts h p bindings a → RouteStep.Operands h p bindings a

end PhysicalOperands
