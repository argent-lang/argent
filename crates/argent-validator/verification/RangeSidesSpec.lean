import RangeGroupSpec
import MixedPeersSpec

open Aeneas Aeneas.Std Validator
open LedgerProjection (spentAt)
open Selection (Build)

namespace RangeSides

/-- Peer slots are zero-based in the covenant, with the leader at zero.
After the range the singleton at source ordinal j moves to j+n.
An empty range therefore leaves the following singleton at j. -/
def slot (r n j : Nat) := if r < j then j + n else j + 1

/-- Both sides are evaluated against the same group's actual size. -/
def Sound : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {vm : ScriptRun.VM b}
    {layouts h seen tx i t} {d : PathRun.Context b} {script covenant entries resolved k xs r g}
    {world : LeaderOperand.World b.Stmt d.V},
    ExpectedIdentity.IdEquality b.dispatch.ModelInst →
    GroupRules.Spend x vm layouts h seen tx i t d script covenant →
    Invoked.Origin t entries resolved k → PathRun.Runs k d →
    LeaderOperand.Primitives b.api.SourceInst.SilInst b.reader d.call.runtime d.call.domain world →
    ConsumeShape.Ranged k xs r → RangeGroup.Checked k resolved xs r d g →
    let ledger := vm.ledger tx
    let group := InputOrder.indices ledger.inputs
    group[0]? = some i → group.length = xs.val.length + g.n →
    ∀ {j : Usize} {input}, j ≠ r → xs.val[j.val]? = some input →
      ∃ peer coin target a, group[slot r.val g.n j.val]? = some peer ∧ peer ≠ i ∧
        spentAt ledger peer = some coin ∧ SingletonGroup.Names d input a ∧
        InputHandle.Check t k j d world i peer target a false

end RangeSides
