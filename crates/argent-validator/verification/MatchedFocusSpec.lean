import EntryFocusSpec
import CheckedSpendSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)
open DelegatePair (Input)
open LedgerProjection (Transaction)

namespace MatchedFocus

variable {b : Build} (h : Lineage.Hashes) (p : Lineage.Plan)
    (tx : Transaction) (i : Nat) (e : Input b) (k : EntryPath.Cut b)

/-- The source effects are fixed by the declaration, even when a typed
output range is empty. Both cases read the bus of this same input. -/
noncomputable def effects : AuthRun.Effects b.Stmt b.Expr b.Auth b.Route e.d.V :=
  let d := ServiceBus.context k tx i e.d
  match ExitReplay.listed k with
  | none => d.effects
  | some _ => PathRun.slots k (DirectDemand.context h p k d) (LedgerProjection.project tx)

noncomputable abbrev site := PathRun.window k e.d (effects h p tx i e k) e.t.fn

/-- Locate any top-level statement of the matched input. The declared
output mode, prelude, route indices and the incoming stores follow from
the same spend. No position in retained code is supplied. -/
def Sound : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {r : BuildStep.Table b}
    {vm : ScriptRun.VM b} {z layouts h p seen live tx i} {e : Input b}
    {runs coin entries resolved} {k : EntryPath.Cut b} {n : Nat} {node},
    LocalBuild.Accepted x r → ArtifactLock.Accepted b z →
    CheckedSpend.Assumptions x r z vm layouts h p seen →
    LedgerProjection.Valid (vm.ledger tx) live →
    CheckedSpend.Execution x r z vm layouts h p seen tx i e →
    CheckedSpend.Matched h p seen (vm.ledger tx) runs i coin e entries resolved k →
    k.xs.val[n]? = some node →
    EntryFocus.Reached (site h p (vm.ledger tx) i e k) n node

end MatchedFocus
