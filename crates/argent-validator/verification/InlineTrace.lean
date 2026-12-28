import InlineTraceSpec
import RouteStep
import DirectDemand

open Aeneas Aeneas.Std Validator

namespace InlineTrace

theorem sound : Sound := by
  intro b k d h p seen entries bindings live tx layouts groups owner a replay evidence remaining caller
  obtain ⟨post, run, same⟩ := replay
  obtain ⟨done, hits, trace, holds⟩ := AuthTrace.sound run
  refine ⟨post, done, hits, run, same, trace, ?_⟩
  intro ordinal coin present
  obtain ⟨hit, reached, row, route, j, i, atRoute, project, index, absolute, found⟩ :=
    RouteStep.locate evidence trace present
  refine ⟨hit, reached, row, route, j, i, atRoute, project, index, absolute, found, ?_⟩
  intro facts use
  have materialized : DirectDemand.direct (V := a.V) h p route = none := by
    obtain ⟨⟨_, dest⟩, ⟨_, tag, mode, _⟩, _⟩ := use
    simp [DirectDemand.direct, dest, tag, mode]
  obtain ⟨plan, term, read, state, _⟩ :=
    (remaining trace hit reached route project materialized).1 facts use
  obtain ⟨actual, selected, paid⟩ := holds hit reached index
  have eq : actual = coin := Option.some.inj (selected.symm.trans found)
  subst actual
  have claim := DirectDemand.inlineExpected (k := k) (d := d) (tx := tx) (h := h) (p := p)
    project use read state hit.2 j
  change (a.effects.demand false hit.1 hit.2).expect j = _ at claim
  rw [claim] at paid
  obtain ⟨value, bytes, evaluated, encoded, lock⟩ :=
    InlineCoin.sound.lock evidence.primitive paid
  subst owner
  exact ⟨plan, term, value, bytes, read, state, evaluated, encoded, lock⟩

end InlineTrace
