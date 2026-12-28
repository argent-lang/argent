import ScriptRunSpec
import PhysicalOperandsSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)
open Lineage (Actor Coin Tx Plan Hashes Presented)

namespace LocalBuild

/-- Four production validation passes and the artifact frame scan, on
one selected app, one set of products and one transport collection. -/
structure Accepted {b : Build} (x : BackendRoot.Products b) (r : BuildStep.Table b) : Prop where
  selection : Selection.Accepted b
  transport : check.transport.check r.app r.entries = .ok (.Ok ())
  products : BackendRoot.Accepted x

variable {b : Build} (x : BackendRoot.Products b) (r : BuildStep.Table b)
    (vm : ScriptRun.VM b) (layouts : PhysicalOperands.Layouts)
    (h : Hashes) (p : Plan) (seen : Presented)

/-- These facts must hold for the actual adapters, layouts and primitives.
They are fixed before any execution is considered. -/
structure Assumptions : Prop where
  selection : Selection.Readers b
  names : SelectedEntries.SourceNamesUnique b
  transport : BuildStep.Aligned r p
  backend : BackendRoot.Readers x p
  sil : ScriptRun.Faithful x vm
  spans : ∀ a ∈ p.actors, PhysicalSpan.Models p a (layouts a)
  binding : Lineage.Binding h p seen

/-- Each transaction records the active scripts and function positions.
Continuations require the local execution laws and field-level operand
facts. Scripts on inputs without continuations still have to open. -/
def Segment : List Coin → List vm.Transaction → Prop
  | _, [] => True
  | live, tx :: rest =>
      LedgerProjection.Valid (vm.ledger tx) live ∧
      ScriptRun.SpendsWith x vm layouts r h p seen
        (PhysicalOperands.AtUses layouts h p r.bindings) tx ∧
      Segment ((ScriptRun.projected vm tx).after live) rest

/-- Under one accepted local build, the checked entry bijections and the
physical routing invariant hold together. The conclusion concerns the
lineage projection of typed transactions with normal entry exit. -/
def Sound : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {r : BuildStep.Table b} {vm layouts h p seen},
    Accepted x r → Assumptions x r vm layouts h p seen →
    CheckedPaths.Selected b ∧
    ∀ {authority genesis initial live txs},
      Lineage.Reachable h seen authority genesis initial p live →
      Segment x r vm layouts h p seen live txs →
      let final := (txs.map (ScriptRun.projected vm)).foldl (fun coins tx => tx.after coins) live
      Lineage.Reachable h seen authority genesis initial p final ∧
        Lineage.Initialized h p final

end LocalBuild
