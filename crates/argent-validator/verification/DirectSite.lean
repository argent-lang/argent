import DirectSiteSpec
import DirectDemand
import InlineState
import ArtifactLock
import RouteBinding

open Aeneas Aeneas.Std Validator
open Lineage (Hashes Plan)
open Selection (Build)
open DirectDemand (context)

namespace DirectSite

private theorem strategy (recipe : check.transition.Route) (actor : check.transition.CurrentActor) :
    Transport.ScriptKind recipe actor = TransitionsSpec.Strategy recipe actor := by
  unfold Transport.ScriptKind TransitionsSpec.Strategy
  cases recipe.location <;> cases recipe.state <;> rfl

/-- The order of the local declarations can differ from app order.
Filtering the actual set of uses finds the required binding. -/
private theorem locate {b : Build} {k : EntryPath.Cut b} {z p id actor}
    (names : Names z p k id actor) :
    ∃ j : Nat, ∃ script, (FixedEnv.scripts k.prefixFacts.current.locals.actors.val)[j]? = some script ∧
      actor.fixed = some script.name ∧ ArtifactLock.Identifies b z p script.constant.deref id := by
  obtain ⟨use, member, other, fixed, routed, key, identity⟩ := names
  have needed : Current.ScriptNeeded use = true := by
    simp [Current.ScriptNeeded, fixed, other, routed]
  have found : use.script ∈ FixedEnv.scripts k.prefixFacts.current.locals.actors.val :=
    List.mem_filterMap.mpr ⟨use, member, by simp [needed]⟩
  obtain ⟨j, atScript⟩ := List.mem_iff_getElem?.mp found
  exact ⟨j, use.script, atScript, key, identity⟩

theorem sound : Sound := by
  intro b x z h p t entries resolved k d tx selection checked backend compiled views fixed
    chosen origin readers mode runtime body
  have supplies : RouteBinding.Supplies (site h p t k d tx) (policy z h p t k d tx resolved)
      (indices h p t k d tx resolved) := by
    intro guards head r _ external node l plan visible ys i result source scope aligned compared items old
    cases external with
    | true => exact old
    | false =>
      obtain ⟨bound, dest, read, localLaw⟩ := old
      refine ⟨bound, ?_⟩
      unfold localItems at localLaw
      cases tag : plan.facts.output <;> simp only [tag] at localLaw
      case ExactSelf =>
        obtain ⟨id, rfl⟩ := localLaw
        intro j first body offset array step _ _ _ _
        have claim := DirectDemand.expected (k := k) (d := d) (tx := tx) (h := h) (p := p)
          (claim := .exact) read (by simp [DirectDemand.direct, tag]) l j
        simp only [RouteCover.Item, tag]
        exact claim
      case Current actor =>
        cases kind : TransitionsSpec.Strategy plan.facts actor <;> rw [kind] at localLaw
        case none =>
          by_cases eligible : ∃ facts, InlineCoin.Uses ⟨dest, plan.facts⟩ facts
          · obtain ⟨facts, use⟩ := eligible
            obtain ⟨term, state, point⟩ := runtime.operand source use aligned
            obtain ⟨other, target, material⟩ := use.2.1
            change plan.facts.output = .Current other at target
            rw [tag] at target
            cases target
            apply InlineState.sound (c := site h p t k d tx) tag kind material.2 use.2.2 guards _ point
            · exact DirectDemand.inlineExpected (k := k) (d := d) (tx := tx) (h := h) (p := p)
                read use source state l
            · intro actual found
              simp only [AuthRun.StateOperand, found] at compared
              obtain ⟨_, input, paired⟩ := compared
              cases Option.some.inj (state.symm.trans input)
              exact paired
          · exact localLaw eligible
        case some kindName =>
          cases kindName with
          | ActiveInput =>
            obtain ⟨id, rfl⟩ := localLaw
            intro j first body offset array step _ _ _ _
            have claim := DirectDemand.expected (k := k) (d := d) (tx := tx) (h := h) (p := p)
              (claim := .exact) read (by simp [DirectDemand.direct, tag, strategy, kind]) l j
            simp only [RouteCover.Item, tag, kind]
            exact claim
          | Fixed =>
            obtain ⟨id, rfl, names⟩ := localLaw
            obtain ⟨slot, script, atScript, key, identity⟩ := locate names
            have lock := (ArtifactLock.sound (d := d) (tx := tx) selection checked backend compiled
              views fixed chosen origin readers mode atScript identity runtime.initial
              (runtime.lookup script)).1
            intro j first body offset array step _ _ _ _
            simp only [RouteCover.Item, tag, kind]
            intro label same s live
            cases Option.some.inj (key.symm.trans same)
            have claim := DirectDemand.expected (k := k) (d := d) (tx := tx) (h := h) (p := p)
              (claim := .fixed (h.lock ((p.frame id.val).redeem []))) read
              (by simp [DirectDemand.direct, tag, strategy, kind]) l j
            exact ⟨_, claim, lock s first live⟩
  intro ys ids suffix initial
  obtain ⟨depth, walk⟩ := body suffix initial
  exact ⟨depth, RouteBinding.sound supplies walk⟩

end DirectSite
