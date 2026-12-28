import AssignSpec
import TransportSpec

open Aeneas Aeneas.Std Validator
open Validator.check

namespace RouteOutput

/-- The lineage plan uses app actor ordinals and physical field positions.
Every family member names the actor at that position in the family row. -/
structure AppLayout (app : transport.App) (p : Lineage.Plan)
    (familyId : List U8 → List U8 → Lineage.Family) : Prop where
  actorNames : (app.actors.val.map fun row => row.name.val).Nodup
  familyNames : (app.families.val.map fun row => row.id.val).Nodup
  actor : ∀ {id row}, app.actors.val[id]? = some row → id ∈ p.actors
  role : ∀ {id row}, app.actors.val[id]? = some row → ∀ i,
    p.role id i = (row.fields.val[i]?).bind fun field => Assign.lineageRole familyId field.role
  /-- The decoder for an empty physical layout takes the empty byte span. -/
  empty : ∀ {id row}, app.actors.val[id]? = some row → row.fields.val = [] →
    p.width id = 0 ∧ p.decode id [] = some (fun _ => none)
  slots : ∀ {family : Assign.Family}, family ∈ app.families.val →
    List.Forall₂ (fun key id => ∃ row, app.actors.val[id]? = some row ∧ row.name.val = key.val)
      family.slots.val (p.members (familyId app.name.val family.id.val))

/-- The values of the integer operands and generated script locals read by
the retained output statements in this execution. -/
structure Operands where
  ordinal : List U8 → Int
  script : List U8 → Lineage.Bytes

def Operands.select (values : Operands) : transition.Ordinal → Int
  | .Fixed literal => literal.val
  | .Binding key => values.ordinal key.val

/-- Position `i` writes the expression in recipe field `i`. The transport
check relates that same position to the destination's physical field. -/
def recipes (bindings : Assign.Bindings) (facts : transition.Materialized) : Lineage.Recipes :=
  fun i => (facts.layout.fields.val[i]?).bind fun field => bindings.recipe field.value

def staticTarget (bindings : Assign.Bindings) (id : Usize) :
    transition.Proof → Option Lineage.Target
  | .Current => some .current
  | .Input _ _ _ _ _ (.Binding key) | .Witness _ _ (.Binding key) =>
    (bindings.template key.val).map (.named id.val)
  | .Input _ _ _ _ _ (.Expanded _ _) | .Witness _ _ (.Expanded _ _) => none

def selectorTarget (bindings : Assign.Bindings) (values : Operands)
    (variants : List Usize) (selector : transition.Selector) : Option Lineage.Target :=
  (bindings.table selector.table.val).map fun read =>
    .selected (variants.map UScalar.val) read (values.select selector.value)

/-- Project the output operation from the matched route's exact operands.
Both a literal selector and a bound selector read the selected table slot. -/
def project (bindings : Assign.Bindings) (values : Operands)
    (route : transport.Route) : Option Lineage.Output :=
  match route.destinations, route.recipe.output with
  | .Static _, .ExactSelf => some .exact
  | .Static id, .Current current =>
    match Transport.ScriptKind route.recipe current with
    | some .ActiveInput => some .exact
    | some .Fixed => current.fixed.map fun key => .fixed id.val (values.script key.val)
    | none => do
      let facts ← current.materialized
      let target ← staticTarget bindings id facts.proof
      some (.materialized target (recipes bindings facts))
  | .Selector variants _, .Current current => do
    let facts ← current.materialized
    let selector ← facts.selector
    let target ← selectorTarget bindings values variants.val selector
    some (.materialized target (recipes bindings facts))
  | _, _ => none

/-- The fixed-script check and interpretation of the artifact's P2SH
primitive identify the lock read from the actual generated local. -/
def FixedOperands (h : Lineage.Hashes) (p : Lineage.Plan) (values : Operands)
    (route : transport.Route) : Prop :=
  ∀ id current key, route.destinations = .Static id → route.recipe.output = .Current current →
    Transport.ScriptKind route.recipe current = some .Fixed → current.fixed = some key →
    values.script key.val = h.lock ((p.frame id.val).redeem [])

/-- Each entry and typed route position supplied to transport has a checked
projection for every execution's operands, including each iteration of a
ranged output. The ordered retained-body check identifies the matched recipe
for a particular execution. -/
def Covers (h : Lineage.Hashes) (p : Lineage.Plan) (entries : Slice transport.Entry)
    (bindings : Nat → Assign.Bindings) : Prop :=
  ∀ e entry, entries.val[e]? = some entry →
    ∀ (r : Nat) route, entry.routes.val[r]? = some route →
      ∀ values, FixedOperands h p values route →
        ∃ output, project (bindings e) values route = some output ∧
          output.Checked h p entry.caller.val

def Sound : Prop :=
  ∀ (app : transport.App) (entries : Slice transport.Entry)
    (h : Lineage.Hashes) (p : Lineage.Plan)
    (familyId : List U8 → List U8 → Lineage.Family) (bindings : Nat → Assign.Bindings),
    AppLayout app p familyId →
    (∀ e entry input, entries.val[e]? = some entry → app.actors.val[entry.caller.val]? = some input →
      Assign.CheckedBindings app entry input p entry.caller.val familyId (bindings e)) →
    check.transport.check app entries = .ok (.Ok ()) →
    Covers h p entries bindings

end RouteOutput
