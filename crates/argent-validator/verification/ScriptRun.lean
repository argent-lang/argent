import ScriptRunSpec
import EmbeddedInput

open Aeneas Aeneas.Std Validator

namespace ScriptRun

theorem sound : Sound := by
  intro b x vm layouts r h p seen readers accepted views checks faithful models
  refine ⟨(BackendRoot.sound readers accepted views checks).1, ?_⟩
  intro live tx substrate spends
  refine ⟨substrate, ?_⟩
  intro i spent
  obtain ⟨t, d, script, selected, member, atInput, opened, ran, laws⟩ := spends i spent
  have chosen := selected
  obtain ⟨app, _, _, read, inside, _, _, funcs, atPos, flag⟩ := chosen
  have known := (views.localActors app read t.actor.val).2 ⟨t.actor, rfl, inside⟩
  obtain ⟨actual, _, compile, frame⟩ :=
    EmbeddedInput.sound readers accepted views checks selected
      (models _ known) opened
  by_cases empty : tx.authorized i = []
  · exact .inl ⟨empty, _, member, atInput, _, _, script, actual⟩
  refine .inr ⟨t, d, selected, ?_⟩
  intro entries resolved k origin
  obtain ⟨view, localLaws⟩ := laws empty origin
  have run := faithful compile funcs atPos flag origin.checked.retained frame.length
    frame.pre frame.post ran
  rw [view] at run
  exact ⟨localLaws, member, atInput, ⟨script, actual⟩, run⟩

end ScriptRun
