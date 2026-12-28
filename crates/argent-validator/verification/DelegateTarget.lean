import DelegateTargetSpec
import DelegateRole

open Aeneas Aeneas.Std Validator

namespace DelegateTarget

theorem sound : Sound := by
  intro b x p layouts h t entries resolved k d world width i peer target a readers
    accepted ids views counts models selected origin kind access live
  obtain ⟨slot, label, app, first, appRead, inside, found, delegates⟩ :=
    DelegateRole.sound readers accepted ids selected origin kind access.source
  have known := (views.localActors app appRead slot.val).2 ⟨slot, rfl, inside⟩
  have data := live found known
  have span := (models slot.val known).width
  have shape := access.shape
  unfold Live at data
  cases form : a.identity with
  | FixedSelf =>
    rw [form] at shape
    obtain ⟨rfl, _⟩ := shape
    obtain ⟨sourceApp, key, _, lookup, within, read, _⟩ := selected
    exact ⟨t.actor, key, first, read, (views.localActors sourceApp lookup _).2
      ⟨t.actor, rfl, within⟩, delegates, rfl⟩
  | Fixed key =>
    rw [form] at shape data
    have length := counts found access.fields
    rw [shape.2.1] at length
    have none : layouts slot.val = [] := List.length_eq_zero_iff.mp length
    rw [none] at span
    exact ⟨slot, label, first, found, known, delegates, span, data⟩
  | Singleton =>
    rw [form] at shape
    refine ⟨slot, label, first, found, known, delegates, ?_⟩
    obtain ⟨_, _, single, lookup, one⟩ := shape
    cases Result.ok_injective (lookup.symm.trans appRead)
    intro actor member
    obtain ⟨n, valEq, lt⟩ := (views.localActors _ appRead _).1 member
    rw [one] at inside lt
    change slot.val < 1 at inside
    change n.val < 1 at lt
    rw [← valEq]
    exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)).trans
      (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ inside)).symm
  | Template stem =>
    rw [form] at data
    exact ⟨slot, label, first, found, known, delegates, data.1.trans span.symm, data.2⟩

end DelegateTarget
