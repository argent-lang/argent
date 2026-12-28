import CounterSpendSpec
import Bump
import CheckedSpend
import CounterTerm
import Displaced

open Aeneas Aeneas.Std Validator
open LedgerProjection (project spentAt)

namespace CounterSpend

theorem sound : Sound := by
  intro b x r vm z layouts h p seen live tx runs input decoy successor scripts ledger
    accepted fixed laws initialized projected valid events fixtureAt
  have spent : spentAt (vm.ledger tx) 0 = some input := by
    rw [projected]
    rfl
  obtain ⟨e, entries, resolved, k, matched⟩ :=
    CheckedSpend.sound accepted fixed laws initialized valid events spent
  rw [projected] at matched
  have inputEq := matched.input
  subst input
  obtain ⟨_, typed, ⟨fixture⟩⟩ := fixtureAt matched
  have counter := CounterTerm.counter fixture.shape fixture.laws fixture.encode
  have locked := Bump.fromEntry (scripts := scripts) (decoy := decoy) (successor := successor)
    matched typed fixture.body counter fixture.current fixture.increment
  obtain ⟨_, _, _, authorized, _, _, _, _⟩ :=
    Displaced.sound e.d.effects.world.input successor [decoy] []
  have paid : ((project ledger).authorized e.d.effects.world.input.outpoint)[0]? = some successor := by
    change ((project (Displaced.transaction e.d.effects.world.input successor [decoy] [])).authorized
      e.d.effects.world.input.outpoint)[0]? = some successor
    rw [authorized]
    rfl
  have replay := matched.replay
  rw [ExitReplay.Replay, typed] at replay
  have linked : EntryRun.Linked (site h p ledger e k) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨value, bytes, evaluated, encoded, _⟩ := Bump.initializer linked fixture.body replay paid
  obtain ⟨n, m, first, second, result⟩ := counter.add value evaluated
  have left := e.d.call.domain.num_inj (Option.some.inj (first.symm.trans fixture.current))
  have right := e.d.call.domain.num_inj (Option.some.inj (second.symm.trans fixture.increment))
  rw [left, right] at result
  have finalValue : value = fixture.record 9 := result
  rw [finalValue] at evaluated encoded
  rw [fixture.encode 9 (by decide) bytes encoded] at encoded
  exact ⟨rfl, rfl, e, entries, resolved, k, fixture, matched, evaluated, encoded, locked⟩

end CounterSpend
