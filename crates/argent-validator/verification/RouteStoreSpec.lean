import RouteExecSpec

open Aeneas Aeneas.Std Validator TransitionsSpec
open check.transition (Route Materialized)
open Statements (Bytes)
open RoutePart (StoreAt)

namespace RouteStore

/-- Only declarations that a materialized route can emit need private
names. A binding read by the route does not enter this condition. -/
def MaterializedScratch (scratch : Bytes → Prop) (route : Route) (facts : Materialized) : Prop :=
  (∀ label, SourceBinding route.state facts = some label → scratch label) ∧
  (¬ IdentityLayout facts → scratch (bytes facts.layout.binding)) ∧
  (∀ selector, facts.selector = some selector →
    scratch (bytes selector.index) ∧ scratch (bytes selector.template))

def Scratch (scratch : Bytes → Prop) (route : Route) : Prop :=
  match route.output with
  | .ExactSelf => True
  | .Foreign facts => MaterializedScratch scratch route facts
  | .Current actor => ∀ facts, actor.materialized = some facts → MaterializedScratch scratch route facts

/-- Route execution keeps the local stack and all globals outside its
private declarations. -/
structure Kept {V : Type} (scratch : Bytes → Prop) (st post : StoreAt V) : Prop where
  keys : post.keys = st.keys
  slots : post.frame.slots = st.frame.slots
  globals : ∀ label, ¬ scratch label → post.frame.globals label = st.frame.globals label

end RouteStore
