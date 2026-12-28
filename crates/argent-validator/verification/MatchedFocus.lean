import MatchedFocusSpec
import EntryFocus
import TypedSite
import ExitKind
import ServiceBus

open Aeneas Aeneas.Std Validator
open Selection (Build)
open DelegatePair (Input)

namespace MatchedFocus

theorem sameEval {b : Build} {h p tx i} {e : Input b} {k : EntryPath.Cut b} :
    (effects h p tx i e k).eval = e.d.effects.eval := by
  unfold effects
  cases ExitReplay.listed k <;> rfl

theorem sound : Sound := by
  intro b x r vm z layouts h p seen live tx i e runs coin entries resolved k n node
    accepted fixed laws ledger exec matched read
  have spend := exec.inputs.valid.spend
  have bus : ServiceBus.Ready k (vm.ledger tx) i e :=
    ServiceBus.sound laws.selection spend matched.origin matched.run
      (exec.service matched.origin)
  have localSite := exec.body matched.origin bus
  let d := ServiceBus.context k (vm.ledger tx) i e.d
  have plain (mode : ExitReplay.listed k = none) :
      EntryFocus.Reached (site h p (vm.ledger tx) i e k) n node := by
    unfold site effects
    rw [mode]
    have start := PathRun.start (d := d) (eff := d.effects) matched.origin.checked
      spend.ops.entry spend.empty localSite.setup matched.run
    exact EntryFocus.sound.position start (localSite.plain mode) (by
      intro _ s st valid external route l plan visible ys j result source _ _ _ items prepared
      exact prepared) read
  cases ExitKind.sound matched.group.1 with
  | delegate kind _ => exact plain (by simp [ExitReplay.listed, kind])
  | none kind absent _ => exact plain (by simp [ExitReplay.listed, kind, absent])
  | handoff kind declared _ => exact plain (by simp [ExitReplay.listed, kind, declared])
  | @typed handles kind emitted =>
    have mode : ExitReplay.listed k = some handles := by simp [ExitReplay.listed, kind, emitted]
    have event := spend.event
    have recorded : GroupRules.Spend x vm layouts h seen tx i e.t d e.script e.covenant :=
      ⟨⟨event.selected, event.active, event.reads, event.presented, event.executed⟩,
        spend.empty, spend.view, spend.ops, spend.inputs, spend.members⟩
    have active : Lineage.Active h p seen d.effects.world.input e.t.actor.val d.env := by
      rw [show d.effects.world.input = coin from matched.input]
      exact matched.active
    have typed := TypedSite.sound accepted laws.toAssumptions fixed laws.fixed ledger
      recorded matched.origin matched.run active kind emitted localSite.setup (localSite.typed mode)
    obtain ⟨_, _, _, _, supplies, _⟩ := EntryOutputs.sound typed.start typed.checked typed.body
    unfold site effects
    rw [mode]
    exact EntryFocus.sound.position typed.start typed.body supplies read

end MatchedFocus
