import CheckedSpendSpec

open Lineage (Hashes Plan Presented)
open Selection (Build)
open DelegatePair (Input)
open LedgerProjection (Transaction spentAt)

namespace CheckedTransaction

/-- A boundary is witnessed by a real spent input, the matched dynamic
entry and its single continuation. This says nothing about authorization
of a new root, or whether any other coins survive a migration. -/
def Boundary {b : Build} (h : Hashes) (p : Plan) (seen : Presented)
    (tx : Transaction) (runs : Nat → Option (Input b)) : Prop :=
  ∃ i coin e entries resolved k, spentAt tx i = some coin ∧
    CheckedSpend.Matched h p seen tx runs i coin e entries resolved k ∧
    ExitReplay.Handoff tx i e.d k

/-- A step from a reachable checkpoint under the same accepted build.
Every tracked input has a matched execution. Either we can exhibit a
handoff or every successor under this root remains initialized. -/
def Sound : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {r : BuildStep.Table b}
    {vm : ScriptRun.VM b} {z layouts h p seen},
    LocalBuild.Accepted x r → ArtifactLock.Accepted b z →
    CheckedSpend.Assumptions x r z vm layouts h p seen →
    CheckedPaths.Selected b ∧
    ∀ {authority genesis initial live tx runs},
      Lineage.Reachable h seen authority genesis initial p live →
      LedgerProjection.Valid (vm.ledger tx) live →
      CheckedSpend.Events x r z vm layouts h p seen tx runs →
      let projected := ScriptRun.projected vm tx
      let next := projected.after live
      CheckedSpend.All h p seen (vm.ledger tx) runs ∧
        (Boundary h p seen (vm.ledger tx) runs ∨
          (Lineage.TypedStep h p seen live projected ∧
            Lineage.Reachable h seen authority genesis initial p next ∧ Lineage.Initialized h p next))

end CheckedTransaction
