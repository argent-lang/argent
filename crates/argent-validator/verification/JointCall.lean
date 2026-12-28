import JointCallSpec
import DispatchViews
import CheckedSpend
import ReadService

open Aeneas Aeneas.Std Validator
open Selection (Build)
open DispatchViews (Whole view)
open LedgerProjection (spentAt)

namespace JointCall

private theorem spend {V : Type} {tx : Whole V} {wire : WireValue.Codec V}
    {active receiver j mode owner}
    (chosen : DispatchViews.Chosen tx wire active receiver j mode)
    (provider : Provider tx mode receiver j owner) :
    ∃ coin, spentAt (view tx owner) j = some coin := by
  cases mode with
  | input => exact provider
  | covenant =>
    change owner = receiver at provider
    subst owner
    exact chosen.2.1

theorem sound : Sound := by
  intro V tx owner wire c k active schema src x method result order call header
  obtain ⟨mode, receiver, args, j, input, request, chosen, atIndex, read, _⟩ :=
    DispatchViews.sound order call
  refine ⟨mode, receiver, args, j, input, request, chosen, atIndex, read, ?_⟩
  intro b products r vm z layouts h p seen live actual runs provider
    selected ledger accepted fixed laws initialized valid events enabled
  obtain ⟨coin, spent⟩ := spend chosen selected
  rw [← ledger] at spent
  obtain ⟨e, entries, resolved, cut, matched⟩ :=
    CheckedSpend.sound accepted fixed laws initialized valid events spent
  obtain ⟨_, found, exec⟩ := events spent
  cases Option.some.inj (matched.selected.symm.trans found)
  refine ⟨coin, e, entries, resolved, cut, spent, matched, ?_⟩
  intro same codec readers script ops
  have observed := ops.input
  rw [ScriptRun.VM.sigScripts, ledger] at observed
  change (tx.inputs.map DispatchViews.Input.script)[j]? = some script at observed
  rw [List.getElem?_map, atIndex] at observed
  cases Option.some.inj observed
  subst V
  change wire = e.d.effects.wire at codec
  subst wire
  exact ReadService.sound laws.selection exec matched enabled readers ops header read

end JointCall
