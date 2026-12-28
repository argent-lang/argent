import ScriptRunSpec
import NoWriteRun
import EmbeddedInput
import LedgerProjection
import EmptyGuard
import DelegateCount
import GuardPrimitives

open Aeneas Aeneas.Std Validator

namespace ScriptRun

/-- The same frame check justifies both the lineage opening and the
retained run. Neither argument depends on what the entry authorizes. -/
theorem interpret {b : Selection.Build} {x : BackendRoot.Products b} {vm : VM b}
    {layouts h p seen tx i t d script}
    (readers : Selection.Readers b) (accepted : Selection.Accepted b)
    (views : BackendRoot.Readers x p) (checks : BackendRoot.Accepted x)
    (faithful : Faithful x vm)
    (models : ∀ a ∈ p.actors, PhysicalSpan.Models p a (layouts a))
    (event : Event x vm layouts h seen tx i t d script) :
    InputOpening.Read h p seen d.effects.world.input t.actor.val d.env script ∧
    ∀ {entries resolved k}, Invoked.Origin t entries resolved k →
      vm.view t.owner t.position = PathRun.view k → PathRun.Runs k d := by
  obtain ⟨app, _, _, read, inside, _, _, funcs, atPos, flag⟩ := event.selected
  have known := (views.localActors app read t.actor.val).2 ⟨t.actor, rfl, inside⟩
  obtain ⟨actual, _, compile, frame⟩ :=
    EmbeddedInput.sound readers accepted views checks event.selected (models _ known) event.presented
  refine ⟨actual, ?_⟩
  intro entries resolved k origin view
  obtain ⟨syntaxRead, out, run, result⟩ :=
    faithful compile funcs atPos flag origin.checked.retained frame.length
      frame.pre frame.post event.executed
  obtain ⟨st, normal⟩ := NoWriteRun.entry (m := d.call.runtime)
    syntaxRead origin.checked.fallthrough run
  rw [view, normal, result st normal] at run
  exact run

theorem sound : Sound := by
  intro b x vm layouts r h p seen readers accepted views checks faithful models
  refine ⟨(BackendRoot.sound readers accepted views checks).1, ?_⟩
  intro live tx valid spends
  obtain ⟨substrate, indexed⟩ := LedgerProjection.sound valid
  refine ⟨substrate, ?_⟩
  intro input spent
  obtain ⟨i, coin, pos, same⟩ := LedgerProjection.spend (t := vm.ledger tx) spent
  obtain ⟨t, d, script, event, laws⟩ := spends i coin pos
  have member := valid.member event.reads.active
  rw [← event.active] at pos
  have atInput := Option.some.inj (event.reads.active.symm.trans pos)
  subst coin
  obtain ⟨actual, normal⟩ := interpret readers accepted views checks faithful models event
  by_cases empty : (projected vm tx).authorized input = []
  · exact .inl ⟨empty, _, member, same, _, _, script, actual⟩
  refine .inr ⟨t, d, event.selected, ?_⟩
  intro entries resolved k origin
  obtain ⟨view, site⟩ := laws origin
  have run := normal origin view
  rcases site with ⟨kind, syntaxView, primitives⟩ | localLaws
  · have exactLaw : EmptyGuard.ExactLaw _ _ _ _ _ := GuardPrimitives.exactCase syntaxView primitives
    have zero : PathRun.count d (projected vm tx) = 0 := by
      rcases kind with delegate | ⟨leader, absent⟩
      · have checked := origin.gate.delegate
        rw [readers.program] at checked
        exact DelegateCount.sound delegate checked origin.checked.retained exactLaw run
      · exact EmptyGuard.sound leader absent .none origin.checked.outputs exactLaw run
    unfold PathRun.count at zero
    rw [same] at zero
    exact False.elim (empty (List.length_eq_zero_iff.mp zero))
  · exact ⟨localLaws, member, same, ⟨script, actual⟩, (indexed event.reads).2, run⟩

end ScriptRun
