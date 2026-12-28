import PathRunSpec
import PhysicalOperandsSpec

open Aeneas Aeneas.Std Validator
open Lineage (Hashes Plan)
open Selection (Build)

namespace DirectDemand

variable {b : Build} {V : Type} (h : Hashes) (p : Plan)

/-- A static self successor must repeat the active script. For a fixed
destination the source specifies the actor, never a script supplied by
the interpreter. Materialized successors keep their own field checks. -/
def direct (route : check.transport.Route) : Option (RouteDemand.Check V) :=
  match route.destinations, route.recipe.output with
  | .Static _, .ExactSelf => some .exact
  | .Static id, .Current actor =>
    match Transport.ScriptKind route.recipe actor with
    | some .ActiveInput => some .exact
    | some .Fixed => some (.fixed (h.lock ((p.frame id.val).redeem [])))
    | none => none
  | _, _ => none

/-- Specialize only the demanded values of local direct routes. Preserve
the transaction, target machine, stores, indices and foreign demands. -/
def context (d : PathRun.Context b) : PathRun.Context b :=
  { d with effects := { d.effects with demand := fun external x st =>
      let original := d.effects.demand external x st
      match external, (b.projection.route (b.projector d.ordinal) x).match with
      | false, .ok (.Ok route) =>
        match direct h p route with
        | some claim => { original with expect := fun _ => claim }
        | none => original
      | _, _ => original } }

/-- Only routes without a direct check still need physical observations.
No fixed-operand equality or script observation is requested. -/
def Remaining (layouts : PhysicalOperands.Layouts) (bindings : Nat → Assign.Bindings)
    (a : RouteStep.Invocation) : Prop :=
  ∀ {post reached hits}, AuthTrace.Sequence a.api a.q a.view a.sil a.flag a.effects a.serve
      a.nodes a.st (.next post) reached hits →
    ∀ hit ∈ hits, ∀ route, a.project hit.1 = .ok (.Ok route) →
      direct (V := a.V) h p route = none →
      ∀ j : Nat, j < (a.effects.demand false hit.1 hit.2).indices.length →
        ∃ values, ∀ code, RouteOutput.project (bindings a.e) values route = some code →
          PhysicalOperands.Local layouts a.codec h a.entry.caller.val a.env
            ((a.effects.demand false hit.1 hit.2).expect j) code

/-- Transport and execution use the same projected recipe at every
reached source store. Guard execution is a separate obligation. -/
def Sound : Prop :=
  ∀ {b : Build} {k : EntryPath.Cut b} {d : PathRun.Context b} {h p tx layouts bindings},
    let a := PathRun.invocation k (context h p d) tx
    Remaining h p layouts bindings a → PhysicalOperands.AtUses layouts h p bindings a

end DirectDemand
