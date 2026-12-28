import ScriptRunSpec
import EmbeddedInput
import LedgerProjection
import EmptyGuard
import DelegateCount

open Aeneas Aeneas.Std Validator

namespace ScriptRun

theorem sound : Sound := by
  intro b x vm layouts r h p seen readers accepted views checks faithful models
  refine ⟨(BackendRoot.sound readers accepted views checks).1, ?_⟩
  intro live tx valid spends
  obtain ⟨substrate, indexed⟩ := LedgerProjection.sound valid
  refine ⟨substrate, ?_⟩
  intro input spent
  obtain ⟨i, coin, pos, same⟩ := LedgerProjection.spend (t := vm.ledger tx) spent
  obtain ⟨t, d, script, selected, active, world, opened, ran, laws⟩ := spends i coin pos
  have member := valid.member world.active
  rw [← active] at pos ran
  have atInput := Option.some.inj (world.active.symm.trans pos)
  subst coin
  have chosen := selected
  obtain ⟨app, _, _, read, inside, _, _, funcs, atPos, flag⟩ := chosen
  have known := (views.localActors app read t.actor.val).2 ⟨t.actor, rfl, inside⟩
  obtain ⟨actual, _, compile, frame⟩ :=
    EmbeddedInput.sound readers accepted views checks selected
      (models _ known) opened
  by_cases empty : (projected vm tx).authorized input = []
  · exact .inl ⟨empty, _, member, same, _, _, script, actual⟩
  refine .inr ⟨t, d, selected, ?_⟩
  intro entries resolved k origin
  obtain ⟨view, site⟩ := laws origin
  have run := faithful compile funcs atPos flag origin.checked.retained frame.length
    frame.pre frame.post ran
  rw [view] at run
  rcases site with ⟨kind, exactLaw⟩ | localLaws
  · have zero : PathRun.count d (projected vm tx) = 0 := by
      rcases kind with delegate | ⟨leader, absent⟩
      · have checked := origin.gate.delegate
        rw [readers.program] at checked
        exact DelegateCount.sound delegate checked origin.checked.retained exactLaw run
      · exact EmptyGuard.sound leader absent .none origin.checked.outputs exactLaw run
    unfold PathRun.count at zero
    rw [same] at zero
    exact False.elim (empty (List.length_eq_zero_iff.mp zero))
  · exact ⟨localLaws, member, same, ⟨script, actual⟩, (indexed world).2, run⟩

end ScriptRun
