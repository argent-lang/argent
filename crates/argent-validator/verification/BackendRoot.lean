import BackendRootSpec
import Selection
import Backend

open Aeneas Aeneas.Std Validator
open Selection (Build)

namespace BackendRoot

theorem sound : Sound := by
  intro b x p readers accepted views checks
  obtain ⟨app, appAt, covered⟩ := Selection.sound readers accepted
  obtain ⟨_, _, _, appAgain, _, _, _, _, _, _, _, _, products⟩ :=
    Backend.sound _ _ _ _ _ _ checks.1
  cases Result.ok_injective (appAt.symm.trans appAgain)
  have bound : ∀ i : Usize, i.val < app.actor_count.val →
      ∃ id key contract,
        b.dispatch.ModelInst.actor b.model i = .ok (some (id, key)) ∧
        b.contracts.contract b.compiled id = .ok (.Ok contract) ∧ At x p i id contract := by
    intro i inside
    obtain ⟨id, key, contract, _, _, _, actor, loaded, _⟩ := covered i inside
    obtain ⟨_, _, _, actorAgain, _, binding⟩ := products i inside
    cases Option.some.inj (Result.ok_injective (actor.symm.trans actorAgain))
    obtain ⟨_, base, embedded, _, _, _, _, named, compiled, stored, _, abi, _, _, _, _,
      certified, _⟩ := binding
    have issued := Result.ok_injective ((views.base loaded).symm.trans compiled)
    obtain ⟨existsAt, read⟩ := views.embedded actor named abi stored
    have raw := Result.ok_injective ((views.raw _ existsAt).symm.trans read)
    rw [certified.frame] at raw
    exact ⟨id, key, contract, actor, loaded, base, issued, existsAt, raw, certified.span,
      views.plan actor loaded issued⟩
  constructor
  · refine ⟨views.count, views.raw, ⟨views.distinct, ?_⟩, checks.2⟩
    intro a member
    obtain ⟨i, rfl, inside⟩ := (views.localActors app appAt a).mp member
    obtain ⟨_, _, _, _, _, base, _, valid, raw, _, matched⟩ := bound i inside
    exact ⟨valid, base.frame, raw, matched⟩
  · intro t chosen
    obtain ⟨_, _, _, read, inside, actor, loaded, _⟩ := chosen
    cases Result.ok_injective (appAt.symm.trans read)
    obtain ⟨_, _, _, actorAgain, loadedAgain, linked⟩ := bound t.actor inside
    cases Option.some.inj (Result.ok_injective (actor.symm.trans actorAgain))
    cases Result.ok_injective (loaded.symm.trans loadedAgain)
    exact linked

end BackendRoot
