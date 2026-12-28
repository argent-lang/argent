import PeerScheduleSpec

open Aeneas Aeneas.Std Validator ControlRun
open Selection (Build)
open LedgerProjection (spentAt)

namespace RangeItems

/-- Successful integer addition returns the mathematical sum of the
evaluated operands. Out-of-range sums need not succeed. -/
def Addition {A S E Ty V T : Type} (sil : ast.Sil A S E) (a : A)
    (m : Model S E Ty V T) (dom : TermRun.Domain V) : Prop :=
  ∀ {s st e left right value}, sil.expr a e = .ok (.Binary .Add left right) →
    m.dst s st e value →
    ∃ l r : Int, m.dst s st left (dom.num l) ∧ m.dst s st right (dom.num r) ∧
      value = dom.num (l + r)

/-- For each position in the range, the actual lookup and the next
statement check the same input. Their expected actor is the resolved
target at ordinal r, regardless of the number of iterations. -/
def Sound : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {vm : ScriptRun.VM b}
    {layouts h seen tx i t} {d : PathRun.Context b} {script covenant entries resolved k xs r g}
    {world : LeaderOperand.World b.Stmt d.V},
    ExpectedIdentity.IdEquality b.dispatch.ModelInst →
    GroupRules.Spend x vm layouts h seen tx i t d script covenant →
    Invoked.Origin t entries resolved k → PathRun.Runs k d →
    LeaderOperand.Primitives b.api.SourceInst.SilInst b.reader d.call.runtime d.call.domain world →
    PeerSchedule.Primitives b.api.SourceInst.SilInst b.reader (PathRun.view k)
      d.call.runtime d.call.domain →
    Addition b.api.SourceInst.SilInst b.reader d.call.runtime d.call.domain →
    RangeGroup.Checked k resolved xs r d g →
    let ledger := vm.ledger tx
    let group := InputOrder.indices ledger.inputs
    group[0]? = some i →
    ∀ j : Nat, j < g.n →
      ∃ peer coin target a, group[r.val + 1 + j]? = some peer ∧ peer ≠ i ∧
        spentAt ledger peer = some coin ∧ SingletonGroup.NamesFor d g.input .Range a ∧
        InputHandle.Check t k r d world i peer target a (decide (g.lo = 0#i64))

end RangeItems
