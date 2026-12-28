import DelegateTargetSpec
import DelegateRole

open Aeneas Aeneas.Std Validator

namespace DelegateTarget

open Selection (Build)

/-- Both directions use the same physical layout and live operand
obligations once the target has been located in the application. -/
theorem operands {b : Build} {x : BackendRoot.Products b} {p layouts h t k ordinal}
    {d : PathRun.Context b} {world width i peer target a slot label optional}
    (views : BackendRoot.Readers x p) (counts : FieldCount b layouts)
    (models : ∀ j ∈ p.actors, PhysicalSpan.Models p j (layouts j))
    (selected : Invoked.Selected t) (access : InputHandle.Check t k ordinal d world i peer target a optional)
    (found : b.dispatch.ModelInst.actor b.model slot = .ok (some (target, label)))
    (known : slot.val ∈ p.actors)
    (live : ∀ {j key}, b.dispatch.ModelInst.actor b.model j = .ok (some (target, key)) →
      j.val ∈ p.actors → Live h p layouts t d world width a j.val) :
    ∃ (j : Usize), ∃ key, b.dispatch.ModelInst.actor b.model j = .ok (some (target, key)) ∧
      j.val ∈ p.actors ∧ PeerIdentity.Operands h p t.actor.val j.val d.env d.effects.world
        d.codec world width a.stmt a.before.frame.globals a.identity := by
  have data := live found known
  have span := (models slot.val known).width
  have shape := access.shape
  unfold Live at data
  cases form : a.identity with
  | FixedSelf =>
    rw [form] at shape
    obtain ⟨rfl, _⟩ := shape
    obtain ⟨sourceApp, key, _, lookup, within, read, _⟩ := selected
    exact ⟨t.actor, key, read, (views.localActors sourceApp lookup _).2
      ⟨t.actor, rfl, within⟩, rfl⟩
  | Fixed key =>
    rw [form] at shape data
    have length := counts found access.fields
    rw [shape.2.1] at length
    have none : layouts slot.val = [] := List.length_eq_zero_iff.mp length
    rw [none] at span
    exact ⟨slot, label, found, known, span, data⟩
  | Singleton =>
    rw [form] at shape
    refine ⟨slot, label, found, known, ?_⟩
    obtain ⟨_, _, single, lookup, one⟩ := shape
    obtain ⟨atSlot, slotEq, inside⟩ := (views.localActors _ lookup _).1 known
    intro actor member
    obtain ⟨n, valEq, lt⟩ := (views.localActors _ lookup _).1 member
    rw [one] at inside lt
    change atSlot.val < 1 at inside
    change n.val < 1 at lt
    rw [← valEq, ← slotEq]
    exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)).trans
      (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ inside)).symm
  | Template stem =>
    rw [form] at data
    exact ⟨slot, label, found, known, data.1.trans span.symm, data.2⟩

theorem sound : Sound := by
  intro b x p layouts h t entries resolved k d world width i peer target a readers
    accepted ids views counts models selected origin kind access live
  obtain ⟨slot, label, app, first, appRead, inside, found, delegates⟩ :=
    DelegateRole.sound readers accepted ids selected origin kind access.source
  have known := (views.localActors app appRead slot.val).2 ⟨slot, rfl, inside⟩
  obtain ⟨j, key, actorAt, member, data⟩ :=
    operands views counts models selected access.toCheck found known live
  exact ⟨j, key, first, actorAt, member, delegates, data⟩

end DelegateTarget
