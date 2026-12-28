import FirstConditionSpec
import CheckedSpendSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)
open DelegatePair (Input)

namespace MatchedCondition

/-- A condition at the start of a tracked entry. The test expression is
fixed by the source. The retained operand, runtime store and Boolean are
recovered from the execution recorded at this input. -/
def Sound : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {r : BuildStep.Table b}
    {vm : ScriptRun.VM b} {z layouts h p seen tx i} {e : Input b}
    {runs coin entries resolved k node test yes no},
    Selection.Readers b →
    CheckedSpend.Execution x r z vm layouts h p seen tx i e →
    CheckedSpend.Matched h p seen (vm.ledger tx) runs i coin e entries resolved k →
    k.xs.val[0]? = some node →
    b.source.authored k.bodyFacts.readers.source node = .ok (.If test yes no) →
    FirstCondition.Evaluated (PathRun.window k e.d e.d.effects e.t.fn) test

end MatchedCondition
