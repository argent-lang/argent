import ArmCallSpec
import ArmFocus
import StatementCall
import CheckedSpend
import EntryReaders
import LiveCall
import ServiceBus
import SilHead

open Aeneas Aeneas.Std Validator

namespace ArmCall

theorem sound : Sound := by
  intro b x r t vm z layouts h p seen live tx runs accepted fixed checked laws initialized
    ledger events i coin spent
  obtain ⟨e, entries, resolved, k, matched⟩ :=
    CheckedSpend.sound accepted fixed laws initialized ledger events spent
  refine ⟨e, entries, resolved, k, matched, ?_⟩
  obtain ⟨_, atInput, exec⟩ := events spent
  cases Option.some.inj (matched.selected.symm.trans atInput)
  have spend := exec.inputs.valid.spend
  have bus : ServiceBus.Ready k (vm.ledger tx) i e :=
    ServiceBus.sound laws.selection spend matched.origin matched.run (exec.service matched.origin)
  have setup := (exec.body matched.origin bus).setup
  intro n parent test yes no pos branch
  obtain ⟨taken⟩ := ArmFocus.matched accepted fixed laws ledger exec matched pos branch
  refine ⟨taken, ?_⟩
  intro arm xs m node stmt kind operand method selected block child authored command plain arg root localLaws
  obtain ⟨ys, selectedCode, names, final, ending, cleanup, ⟨visit⟩⟩ :=
    taken.visit selected block child
  let loc : Location taken xs m node := ⟨ys, names, final, selectedCode, ending, cleanup, visit⟩
  obtain ⟨s, y, post, value, index, read, compared, point, ran, eval, effect⟩ :=
    StatementCall.evaluateStep spend.ops.entry setup.calls.expressions loc.visit.checked
      loc.visit.localLaws loc.visit.aligned loc.visit.targetSuffix authored command plain arg
  obtain ⟨_, context⟩ := EntryReaders.sound checked spend.event.selected localLaws
  have ctx := context (SilHead.live ran) (some stmt) loc.visit.source
  refine ⟨loc, s, y, post, value, index, read, ran, eval, effect,
    LiveCall.sound ctx compared root ?_ eval⟩
  rw [localLaws.domain]
  exact point

end ArmCall
