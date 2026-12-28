import InlineCoinSpec
import StorageSpan

open Aeneas Aeneas.Std Validator

namespace InlineCoin

theorem sound : Sound := by
  constructor
  · intro V codec fields h env owner route facts source bindings values code use storage output
    obtain ⟨⟨id, dest⟩, ⟨actor, kind, strategy, mapped⟩, shape⟩ := use
    simp [RouteOutput.project, dest, kind, strategy, mapped, RouteOutput.staticTarget,
      shape.current] at output
    subst code
    intro ident state tail accepted
    obtain ⟨rfl, rfl, evaluated⟩ := accepted
    refine ⟨?_, none, ⟨rfl, rfl⟩, rfl⟩
    intro bytes encoded other chosen
    change other = owner at chosen
    subst other
    obtain ⟨⟨snapshot, physical, contract, retained, actual⟩, aligned, packed⟩ := storage
    obtain ⟨payloads, pushes⟩ := packed state evaluated bytes encoded
    refine ⟨payloads, pushes, ?_⟩
    rw [← actual] at aligned ⊢
    exact StorageSpan.sound retained aligned
  · intro V codec h p seen owner ops w coin source primitive paid
    obtain ⟨ident, state, tail, ⟨rfl, rfl, evaluated⟩, passed⟩ := paid
    obtain ⟨frame, bytes, encoded, _, locked, current⟩ :=
      primitive (expected := none) ⟨rfl, rfl⟩ passed
    change frame = p.frame owner at current
    exact ⟨state, bytes, evaluated, encoded, current ▸ locked⟩

end InlineCoin
