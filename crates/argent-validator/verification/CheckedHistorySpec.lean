import DynamicExitSpec

open Lineage (Authority Coin Hashes Plan Presented)
open Selection (Build)
open DelegatePair (Input)

namespace CheckedHistory

variable {b : Build}

/-- A transaction carries one indexed table of VM records, shared by
the source lookup, the group checks and the replay of every exit. -/
structure Item (vm : ScriptRun.VM b) where
  tx : vm.Transaction
  runs : Nat → Option (Input b)

variable (x : BackendRoot.Products b) (r : BuildStep.Table b) (z : ArtifactLock.Objects)
    {vm : ScriptRun.VM b} (layouts : PhysicalOperands.Layouts) (h : Hashes) (p : Plan)
    (seen : Presented)

/-- Supply each ledger and execution through the first dynamic call,
inclusive. No execution under a successor root is required. -/
def Inputs : List Coin → List (Item vm) → Prop
  | _, [] => True
  | live, item :: rest =>
    LedgerProjection.Valid (vm.ledger item.tx) live ∧
    CheckedSpend.Events x r z vm layouts h p seen item.tx item.runs ∧
    (¬ DynamicExit.Called (vm.ledger item.tx) item.runs →
      Inputs ((ScriptRun.projected vm item.tx).after live) rest)

/-- All visited checkpoints are initialized under the original root.
Every visited transaction has a match for each tracked spend, even
when one of those spends hands control to another application. -/
def Verified (authority : Authority) (genesis : Plan) (initial : List Coin) :
    List Coin → List (Item vm) → Prop
  | live, [] =>
    Lineage.Reachable h seen authority genesis initial p live ∧ Lineage.Initialized h p live
  | live, item :: rest =>
    Lineage.Reachable h seen authority genesis initial p live ∧ Lineage.Initialized h p live ∧
    CheckedSpend.All h p seen (vm.ledger item.tx) item.runs ∧
    ((DynamicExit.Called (vm.ledger item.tx) item.runs ∧
        CheckedTransaction.Boundary h p seen (vm.ledger item.tx) item.runs) ∨
      (¬ DynamicExit.Called (vm.ledger item.tx) item.runs ∧
        Lineage.TypedStep h p seen live (ScriptRun.projected vm item.tx) ∧
        Verified authority genesis initial ((ScriptRun.projected vm item.tx).after live) rest))

/-- Fix one accepted build throughout the history. Only the starting
checkpoint is assumed reachable. Approval of a new root stays external. -/
def Sound : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {r : BuildStep.Table b}
    {vm : ScriptRun.VM b} {z layouts h p seen},
    LocalBuild.Accepted x r → ArtifactLock.Accepted b z →
    CheckedSpend.Assumptions x r z vm layouts h p seen →
    CheckedPaths.Selected b ∧ ∀ {authority genesis initial live} {items : List (Item vm)},
      Lineage.Reachable h seen authority genesis initial p live →
      Inputs x r z layouts h p seen live items →
      Verified h p seen authority genesis initial live items

end CheckedHistory
