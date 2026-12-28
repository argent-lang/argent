import ScanSlotsSpec
import ReaderProof

open Aeneas Aeneas.Std Aeneas.Std.WP Validator ReaderProof
open outputs (Slot)

namespace ScanSlots

private theorem readIndex {handles i index : Usize} {fromEnd : Bool}
    (read : (if fromEnd then (do let rest ← handles - i; rest - 1#usize : Result Usize)
      else .ok i) = .ok index) :
    index.val = (if fromEnd then handles.val - 1 - i.val else i.val) := by
  cases fromEnd with
  | false => exact congrArg UScalar.val (Result.ok_injective read).symm
  | true =>
    change (do let rest ← handles - i; rest - 1#usize : Result Usize) = .ok index at read
    change index.val = handles.val - 1 - i.val
    obtain ⟨rest, removed, read⟩ := bindOk read
    have first := UScalar.sub_equiv handles i
    have second := UScalar.sub_equiv rest (1#usize)
    rw [removed] at first
    rw [read] at second
    have left : handles.val = rest.val + i.val := first.2.1
    have right : rest.val = index.val + 1 := by simpa using second.2.1
    omega

private theorem scan {R : Type*} {readerApi : check.mixed.ReadSlot R} {reader : R}
    {handles count : Usize} {fromEnd : Bool} {results : alloc.vec.Vec Slot}
    (i : Usize) (seen : alloc.vec.Vec Slot) (size : seen.val.length = i.val)
    (known : ∀ j slot, seen.val[j]? = some slot → Read readerApi reader handles fromEnd j slot)
    (accepted : check.mixed.collect_loop readerApi reader handles count fromEnd seen i = .ok results) :
    ∀ j slot, results.val[j]? = some slot → Read readerApi reader handles fromEnd j slot := by
  rw [check.mixed.collect_loop.eq_def] at accepted
  by_cases inside : i < count
  · rw [ite_eq_left inside] at accepted
    obtain ⟨index, chosen, accepted⟩ := bindOk accepted
    obtain ⟨slot, read, accepted⟩ := bindOk accepted
    cases slot with
    | none =>
      cases Result.ok_injective accepted
      exact known
    | some slot =>
      obtain ⟨nextSeen, pushed, accepted⟩ := bindOk accepted
      obtain ⟨next, inc, accepted⟩ := bindOk accepted
      have room : seen.val.length < Usize.max := by rw [size]; scalar_tac
      obtain ⟨out, evaluated, pushedVals⟩ := specReturn (alloc.vec.Vec.push_spec seen slot room)
      have vals : nextSeen.val = seen.val ++ [slot] := by
        rw [Result.ok_injective (pushed.symm.trans evaluated), pushedVals]
      have advanced := UScalar.add_equiv i (1#usize)
      rw [inc] at advanced
      have step : next.val = i.val + 1 := by simpa using advanced.2.1
      have size' : nextSeen.val.length = next.val := by simp [vals, size, step]
      refine scan next nextSeen size' ?_ accepted
      intro j found indexed
      rw [vals] at indexed
      by_cases earlier : j < seen.val.length
      · rw [List.getElem?_append_left earlier] at indexed
        exact known j found indexed
      · have limit := (List.getElem?_eq_some_iff.mp indexed).1
        simp only [List.length_append, List.length_cons, List.length_nil] at limit
        have eq : j = i.val := by omega
        subst j
        rw [List.getElem?_append_right (by omega), size, Nat.sub_self] at indexed
        cases Option.some.inj indexed
        exact ⟨index, readIndex chosen, read⟩
  · rw [ite_eq_right inside] at accepted
    cases Result.ok_injective accepted
    exact known
termination_by count.val - i.val
decreasing_by scalar_tac

/-- Invert every element of a complete production slot scan. -/
theorem sound : Sound := by
  intro R readerApi reader handles count fromEnd results full collected j inside
  have readAll := scan (i := 0#usize) (seen := alloc.vec.Vec.new Slot) (by rfl)
    (by
      intro i slot impossible
      change ([] : List Slot)[i]? = some slot at impossible
      simp at impossible)
    collected
  have index : j < results.val.length := by simpa only [full] using inside
  refine ⟨results.val[j], List.getElem?_eq_getElem index, ?_⟩
  exact readAll j _ (List.getElem?_eq_getElem index)

abbrev outputReader {A Entry Input Output Auth Route S E : Type*}
    (api : ast.Source A Entry Input Output Auth Route S E) :=
  check.outputs.OutputSlots.Insts.ValidatorCheckMixedReadSlot api

/-- Invert one successful output slot read down to the actual stable
binding and initializer lookup. -/
theorem outputBinding {A Entry Input Output Auth Route S E : Type*}
    {api : ast.Source A Entry Input Output Auth Route S E} {a : A}
    {body : Slice S} {handles : Slice Output} {index : Usize} {fromEnd : Bool} {slot : Slot}
    (hit : (outputReader api).slot { a, body, handles } index fromEnd = .ok (some slot)) :
    OutputBinding api a body handles index fromEnd slot := by
  change check.outputs.OutputSlots.Insts.ValidatorCheckMixedReadSlot.slot api
    { a, body, handles } index fromEnd = .ok (some slot) at hit
  unfold check.outputs.OutputSlots.Insts.ValidatorCheckMixedReadSlot.slot at hit
  obtain ⟨node, indexed, hit⟩ := bindOk hit
  obtain ⟨⟨handle, kind⟩, output, hit⟩ := bindOk hit
  unfold check.outputs.slot at hit
  simp only [lift, bind_ok] at hit
  obtain ⟨localName, generated, hit⟩ := bindOk hit
  obtain ⟨binding, read, hit⟩ := bindOk hit
  cases binding with
  | none => simp at hit
  | some found =>
    obtain ⟨pos, init⟩ := found
    exact ⟨node, handle, _, kind, localName, pos, init, sliceIndex indexed, output,
      rfl, generated, read, hit⟩

end ScanSlots
