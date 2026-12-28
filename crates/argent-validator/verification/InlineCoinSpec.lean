import InlineStateSpec
import StorageSpanSpec
import PhysicalOperandsSpec

open Aeneas Aeneas.Std Validator
open Validator.check
open Lineage (Actor Hashes Plan Presented Env)

namespace InlineCoin

/-- Both readers name the same static route. Its retained call uses
the current frame and takes an unwrapped state expression. -/
def Uses (route : transport.Route) (facts : transition.Materialized) : Prop :=
  (∃ id, route.destinations = .Static id) ∧
  (∃ actor, route.recipe.output = .Current actor ∧
    Transport.ScriptKind route.recipe actor = none ∧ actor.materialized = some facts) ∧
  InlineState.Shape route.recipe facts

/-- The adapter aligns storage fields with the physical shell. The
codec supplies its pushes for the source value. Neither premise mentions
a validation call, an output coin or the result of decoding its state. -/
def Storage {V : Type} (codec : RouteCoin.Codec V) (fields : List PhysicalSpan.Field)
    (facts : transition.Materialized) (source : V → Prop) : Prop :=
  (∃ snapshot physical contract, Shell.ContractVerified snapshot [] physical contract ∧
    physical.val = fields) ∧ StorageSpan.Aligned facts fields ∧
  ∀ state, source state → ∀ bytes, codec.encode state bytes →
    ∃ payloads, PhysicalSpan.Packed fields payloads bytes

/-- Retain the state witness separately from the routing invariant.
The latter intentionally forgets storage bytes. -/
structure Sound : Prop where
  operands {V : Type} {codec : RouteCoin.Codec V} {fields : PhysicalOperands.Layouts}
      {h : Hashes} {env : Env} {owner : Actor} {route facts source}
      {bindings : Assign.Bindings} {values code} :
    Uses route facts → Storage codec (fields owner) facts source →
    RouteOutput.project bindings values route = some code →
    PhysicalOperands.Local fields codec h owner env (InlineState.claim source) code
  lock {V : Type} {codec : RouteCoin.Codec V} {h : Hashes} {p : Plan}
      {seen : Presented} {owner : Actor} {ops w coin source} :
    RouteCoin.Primitive codec h p seen owner ops →
    RouteDemand.Passes w ops coin (InlineState.claim source) →
    ∃ value bytes, source value ∧ codec.encode value bytes ∧
      coin.lockingScript = h.lock ((p.frame owner).redeem bytes)

end InlineCoin
