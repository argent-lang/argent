import DelegateRulesSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)

namespace LeaderEntry

/-- A first input cannot be a delegate. With a multi-input covenant and
a nonempty list of delegates pointing to this actor it cannot be a solo
entry either. Hence it coordinates and owns all continuations. -/
def Sound : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {vm : ScriptRun.VM b}
    {layouts h seen tx i t} {d : PathRun.Context b} {script covenant entries resolved k first}
    {world : LeaderOperand.World b.Stmt d.V},
    Selection.Readers b → ExpectedIdentity.IdEquality b.dispatch.ModelInst →
    GroupRules.Spend x vm layouts h seen tx i t d script covenant →
    Invoked.Origin t entries resolved k → PathRun.Runs k d →
    DelegateSite.Unequal b.api.SourceInst.SilInst b.reader d.call.runtime →
    LeaderOperand.Primitives b.api.SourceInst.SilInst b.reader d.call.runtime d.call.domain world →
    OutputRules.Permits k resolved (vm.ledger tx) i →
    GroupRules.Ordinary t entries resolved k (vm.ledger tx) i →
    b.dispatch.ModelInst.delegate b.model t.owner 0#usize = .ok (some first) →
    (InputOrder.indices (vm.ledger tx).inputs)[0]? = some i →
    (InputOrder.indices (vm.ledger tx).inputs).length ≥ 2 →
    ReaderRule5.Coordinated b.api.SourceInst b.reader k.decl ∧
      CoordinatedInput.Owns (vm.ledger tx) i

end LeaderEntry
