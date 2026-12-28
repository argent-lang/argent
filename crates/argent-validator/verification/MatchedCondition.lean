import MatchedConditionSpec
import FirstCondition
import ServiceBus
import PathRun

open Aeneas Aeneas.Std Validator

namespace MatchedCondition

theorem sound : Sound := by
  intro b x r vm z layouts h p seen tx i e runs coin entries resolved k node test yes no
    readers exec matched first branch
  have spend := exec.inputs.valid.spend
  have bus : ServiceBus.Ready k (vm.ledger tx) i e :=
    ServiceBus.sound readers spend matched.origin matched.run (exec.service matched.origin)
  have laws := exec.body matched.origin bus
  let d := ServiceBus.context k (vm.ledger tx) i e.d
  cases mode : ExitReplay.listed k with
  | none =>
    have start := PathRun.start (d := d) (eff := d.effects) matched.origin.checked
      spend.ops.entry spend.empty laws.setup matched.run
    have testRun := FirstCondition.sound start (laws.plain mode) first branch
    exact testRun
  | some handles =>
    let typed := DirectDemand.context h p k d
    let ledger := LedgerProjection.project (vm.ledger tx)
    have start := PathRun.start (d := typed) (eff := PathRun.slots k typed ledger)
      matched.origin.checked spend.ops.entry spend.empty
      ⟨laws.setup.calls, laws.setup.sourceStack, laws.setup.globals⟩ matched.run
    have testRun := FirstCondition.sound start (laws.typed mode).body first branch
    exact testRun

end MatchedCondition
