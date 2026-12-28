import DirectDemandSpec

open Aeneas Aeneas.Std Validator
open Lineage (Hashes Plan)
open Selection (Build)

namespace DirectDemand

variable {h : Hashes} {p : Plan} {b : Build} {V : Type}

/-- Canonical slot assignment changes only the index list. -/
theorem expected {k : EntryPath.Cut b} {d : PathRun.Context b} {tx : Lineage.Tx}
    {x route claim} (read : b.projection.route (b.projector d.ordinal) x = .ok (.Ok route))
    (kind : direct (V := d.V) h p route = some claim)
    (st : FrameRun.State Usize d.V) (j : Nat) :
    ((PathRun.invocation k (context h p d) tx).effects.demand false x st).expect j = claim := by
  simp [PathRun.invocation, PathRun.actions, PathRun.slots, SourceSlots.canonical, context, read, kind]
  split <;> rfl

private theorem fixed {r : check.transport.Route} {id : Usize}
    (dest : r.destinations = .Static id) :
    RouteOutput.FixedOperands h p ⟨fun _ => 0, fun _ => h.lock ((p.frame id.val).redeem [])⟩ r := by
  intro other _ _ same _ _ _
  rw [dest] at same
  cases same
  rfl

private theorem agrees {r : check.transport.Route} {claim : RouteDemand.Check V}
    (kind : direct h p r = some claim) (layouts : PhysicalOperands.Layouts)
    (codec : RouteCoin.Codec V) (owner : Lineage.Actor) (env : Lineage.Env)
    (bindings : Assign.Bindings) :
    ∃ values, RouteOutput.FixedOperands h p values r ∧
      ∀ code, RouteOutput.project bindings values r = some code →
        PhysicalOperands.Local layouts codec h owner env claim code := by
  cases dest : r.destinations with
  | Selector => simp [direct, dest] at kind
  | Static id =>
    refine ⟨_, fixed dest, ?_⟩
    intro code mapped
    cases out : r.recipe.output with
    | Foreign => simp [direct, dest, out] at kind
    | ExactSelf =>
      simp [direct, dest, out] at kind
      simp [RouteOutput.project, dest, out] at mapped
      subst code claim
      trivial
    | Current actor =>
      cases choice : Transport.ScriptKind r.recipe actor with
      | none => simp [direct, dest, out, choice] at kind
      | some mode =>
        cases mode with
        | ActiveInput =>
          simp [direct, dest, out, choice] at kind
          simp [RouteOutput.project, dest, out, choice] at mapped
          subst code claim
          trivial
        | Fixed =>
          simp [direct, dest, out, choice] at kind
          cases key : actor.fixed <;> simp [RouteOutput.project, dest, out, choice, key] at mapped
          subst code claim
          rfl

theorem sound : Sound := by
  intro b k d h p tx layouts bindings a remaining post reached hits trace hit found r read j inside
  cases kind : direct (V := d.V) h p r with
  | none =>
    obtain ⟨values, data⟩ := remaining trace hit found r read kind j inside
    refine ⟨values, ?_, data⟩
    intro id actor _ dest out script _
    simp [direct, dest, out, script] at kind
  | some claim =>
    have eq := expected (k := k) (d := d) (tx := tx) read kind hit.2 j
    change (a.effects.demand false hit.1 hit.2).expect j = claim at eq
    rw [eq]
    exact agrees kind layouts a.codec a.entry.caller.val a.env (bindings a.e)

end DirectDemand
