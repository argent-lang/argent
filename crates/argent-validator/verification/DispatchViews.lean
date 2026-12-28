import DispatchViewsSpec
import LiveCall
import InputOrder

open Aeneas Aeneas.Std Validator

namespace DispatchViews

theorem sound : Sound := by
  intro V tx owner wire c k active schema src x method result order observed
  obtain ⟨_, mode, receiver, args, j, script, request, selected, found, read, _⟩ := observed
  change (tx.inputs.map Input.script)[j]? = some script at found
  rw [List.getElem?_map] at found
  obtain ⟨input, atIndex, rfl⟩ := Option.map_eq_some_iff.mp found
  refine ⟨mode, receiver, args, j, input, request, ?_, atIndex, read, ?_⟩
  · cases mode with
    | input => exact selected
    | covenant =>
      obtain ⟨⟨tail, slots⟩, distinct⟩ := selected
      have indices := order receiver _ slots
      exact ⟨distinct, InputOrder.first_iff.mp (by rw [← indices]; rfl)⟩
  · intro provider
    rw [← List.getElem?_map] at found
    exact LiveCall.explains (tx := view tx provider) (schema := schema) (method := method)
      (mode := mode) selected ⟨j, input.script, selected, found, read⟩

end DispatchViews
