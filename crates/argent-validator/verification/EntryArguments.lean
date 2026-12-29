import EntryArgumentsSpec
import Signature

open Aeneas Aeneas.Std Validator

namespace EntryArguments

theorem sound : Sound := by
  intro V source header params args visible initialGlobals sourceGlobals
    accepted arity shown installed agreed j authored atAuthored
  have authoredBound := (List.getElem?_eq_some_iff.mp atAuthored).choose
  have verified := Signature.retainedSound source header params accepted
  have retainedAt : params.val[source.bus.toList.length + j]? =
      some (SignatureSpec.authoredSlot authored) := by
    rw [verified.parameters.exactSlots, SignatureSpec.slots, List.append_assoc,
      List.getElem?_append_right (by simp)]
    simp only [List.length_map, Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simpa only [List.length_map] using authoredBound),
      List.getElem?_map, atAuthored]
    rfl
  have retainedBound := (List.getElem?_eq_some_iff.mp retainedAt).choose
  have argBound : source.bus.toList.length + j < args.length := by omega
  have argAt := List.getElem?_eq_getElem argBound
  refine ⟨_, retainedAt, argAt, ?_, ?_⟩
  · rw [shown, List.getElem?_take_of_lt authoredBound, List.getElem?_drop]
    exact argAt
  · exact (agreed _ (List.mem_of_getElem? retainedAt)).trans (installed retainedAt argAt)

end EntryArguments
