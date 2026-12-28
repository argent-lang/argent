import InputSiteSpec
import FixedRead

open Aeneas Aeneas.Std Validator

namespace InputSite

theorem sound : Sound := by
  intro b x vm z layouts h p seen tx i e selection checked backend compiled views fixed laws
  have spend := laws.valid.spend
  have supplies : ∀ {entries resolved k ordinal peer target a optional slot},
      Invoked.Origin e.t entries resolved k →
      InputHandle.Check e.t k ordinal e.d e.world i peer target a optional →
      needs z layouts h p e k a slot → DelegatePair.operands h p layouts e k a slot := by
    intro entries resolved k ordinal peer target a optional slot origin guard needed
    unfold needs at needed
    cases tag : a.identity <;> simp only [tag] at needed
    case Fixed key =>
      obtain ⟨use, member, other, isFixed, consumed, rfl, identity⟩ := needed
      have selected : Current.ScriptNeeded use = true := by
        simp [Current.ScriptNeeded, other, isFixed, consumed]
      have found : use.script ∈ FixedEnv.scripts k.prefixFacts.current.locals.actors.val :=
        List.mem_filterMap.mpr ⟨use, member, by simp [selected]⟩
      obtain ⟨_, atScript⟩ := List.mem_iff_getElem?.mp found
      have ops := spend.ops
      rw [spend.view origin] at ops
      have runtime := laws.runtime origin
      simp only [DelegatePair.operands, DelegateTarget.Live, tag]
      intro raw bytes read cast
      have actual := FixedRead.sound (d := e.d) selection checked backend compiled views fixed
        spend.event.selected origin ops.readers ops.entry atScript identity runtime.initial
        (runtime.lookup use.script) (runtime.fresh use.script found) guard.reached read
      rw [actual] at cast
      exact runtime.cast _ _ cast
    all_goals exact needed
  constructor
  · refine ⟨spend, laws.valid.unequal, laws.valid.ops, laws.valid.reads, ?_⟩
    intro entries resolved k peer target a slot label origin kind access actor member
    exact supplies origin access.toCheck (laws.valid.live origin kind access actor member)
  · intro entries resolved k xs origin handles coordinated
    have uses := laws.consumes origin handles coordinated
    refine ⟨?_, uses.schedule, uses.add, ?_⟩
    · intro ordinal input peer target a slot label found names guard actor member
      exact supplies origin guard (uses.single found names guard actor member)
    · intro ordinal input peer target a optional slot label found names guard actor member
      exact supplies origin guard (uses.range found names guard actor member)

end InputSite
