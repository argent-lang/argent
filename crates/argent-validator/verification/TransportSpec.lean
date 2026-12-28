import Validator

/-!
# Obligations on current-covenant routes

The route's recipe supplies the same assignments for every output of a ranged
route. The obligations refer to each destination's physical layout. The
assignment and provider checks are the leaves used by their respective
soundness proofs.
-/

open Aeneas Aeneas.Std Validator

namespace Transport

open Validator.check

def Wrapped (facts : transition.Materialized) : Prop :=
  facts.layout.source_storage_identity = false ∨
  facts.layout.storage_physical_identity = false ∨
  facts.layout.ty.val ≠ facts.source_type.val

/-- The assignment at this position names the physical field. A routing field
must be initialized in a wrapper by an assignment checked for its role. -/
def FieldObligation (app : transport.App) (entry : transport.Entry) (input : transport.Actor)
    (facts : transition.Materialized) (field : transport.PhysicalField)
    (assignment : transition.Field) : Prop :=
  field.name.val = assignment.name.val ∧
  (field.role ≠ .Storage →
    Wrapped facts ∧ transport.assigned app entry input field assignment.value = .ok true)

def LayoutObligations (app : transport.App) (entry : transport.Entry)
    (input target : transport.Actor) (facts : transition.Materialized) : Prop :=
  target.fields.val.length = facts.layout.fields.val.length ∧
  ∀ (i : Nat) field, target.fields.val[i]? = some field →
    ∃ assignment, facts.layout.fields.val[i]? = some assignment ∧
      FieldObligation app entry input facts field assignment

def MaterializesAt (app : transport.App) (entry : transport.Entry) (input : transport.Actor)
    (id : Usize) (facts : transition.Materialized) : Prop :=
  ∃ target, app.actors.val[id.val]? = some target ∧ LayoutObligations app entry input target facts

/-- The empty-self script can be reused for a single output or a
stateless range. Otherwise the recipe uses a fixed script if supplied and
materializes the destination if no such script is supplied. -/
def ScriptKind (route : transition.Route) (current : transition.CurrentActor) :
    Option transition.Script :=
  let ranged := match route.location with | .Single _ => false | .Range _ => true
  let stateless := match route.state with | .Absent => true | _ => false
  if current.empty_self && (!ranged || stateless) then some .ActiveInput
  else if current.fixed.isSome then some .Fixed
  else none

def StaticTemplate (app : transport.App) (entry : transport.Entry) (input : transport.Actor)
    (id : Usize) (proof : transition.Proof) : Prop :=
  match proof with
  | .Current => id = entry.caller
  | .Input _ _ _ _ _ (.Binding binding) | .Witness _ _ (.Binding binding) =>
    transport.providers.template app entry input id binding.slice = .ok true
  | .Input _ _ _ _ _ (.Expanded _ _) | .Witness _ _ (.Expanded _ _) => False

def StaticObligations (app : transport.App) (entry : transport.Entry) (input : transport.Actor)
    (id : Usize) (route : transition.Route) : Prop :=
  ∃ target, app.actors.val[id.val]? = some target ∧
    match route.output with
    | .ExactSelf => id = entry.caller
    | .Current current =>
      match ScriptKind route current with
      | some .ActiveInput => id = entry.caller ∧ target.fields.val = []
      | some .Fixed => target.fields.val = []
      | none => ∃ facts, current.materialized = some facts ∧ facts.selector = none ∧
          StaticTemplate app entry input id facts.proof ∧
          LayoutObligations app entry input target facts
    | .Foreign _ => False

/-- A binding admits every in-bounds ordinal, while a literal selects its
own position. The bound is supplied by the destination obligation. -/
def Selects (value : transition.Ordinal) (ordinal : Nat) : Prop :=
  match value with
  | .Fixed n => n.val = (ordinal : Int)
  | .Binding _ => True

def OrdinalAgreement (variants : List Usize) (fixed : Option Usize)
    (value : transition.Ordinal) : Prop :=
  match fixed, value with
  | none, .Binding _ => True
  | some i, .Fixed n => n.val = (i.val : Int) ∧ i.val < variants.length
  | _, _ => False

/-- The proof uses the selected template from an available table. Every
ordinal admitted by the recipe leads to an actor whose layout it establishes. -/
structure SelectorObligations (app : transport.App) (entry : transport.Entry)
    (input : transport.Actor) (variants : Slice Usize) (fixed : Option Usize)
    (facts : transition.Materialized) (selector : transition.Selector) : Prop where
  witnessTemplate : ∃ pre suf binding, facts.proof = .Witness pre suf (.Binding binding) ∧
    binding.val = selector.template.val
  variantCount : selector.variants.val = (variants.val.length : Int)
  atLeastTwo : 2 ≤ variants.val.length
  table : ∃ family,
    transport.providers.available_table app entry input selector.table.slice = .ok (some family) ∧
    transport.providers.slot_prefix app variants family = .ok true
  ordinalAgreement : OrdinalAgreement variants.val fixed selector.value
  destinations : ∀ ordinal, ordinal < variants.val.length → Selects selector.value ordinal →
    ∃ id, variants.val[ordinal]? = some id ∧ MaterializesAt app entry input id facts

/-- A checked route resolves its caller and establishes the appropriate
obligation for the static or selector dispatch it describes. -/
def RouteEdge (app : transport.App) (entry : transport.Entry) (route : transport.Route) : Prop :=
  ∃ input, app.actors.val[entry.caller.val]? = some input ∧
    match route.destinations with
    | .Static id => StaticObligations app entry input id route.recipe
    | .Selector variants fixed =>
      ∃ current facts selector, route.recipe.output = .Current current ∧
        ScriptKind route.recipe current = none ∧ current.materialized = some facts ∧
        facts.selector = some selector ∧
        SelectorObligations app entry input variants.slice fixed facts selector

/-- Coverage of every route position of every entry position supplied to the
transport check. -/
def Covers (app : transport.App) (entries : Slice transport.Entry) : Prop :=
  ∀ (e : Nat) entry, entries.val[e]? = some entry →
    ∀ (r : Nat) route, entry.routes.val[r]? = some route → RouteEdge app entry route

end Transport
