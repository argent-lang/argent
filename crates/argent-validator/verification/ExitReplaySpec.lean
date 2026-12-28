import ExitKindSpec
import TypedSiteSpec

open Aeneas Aeneas.Std Validator
open Lineage (Hashes Plan Presented)
open LedgerProjection (Transaction positions project)
open Selection (Build)

namespace ExitReplay

variable {b : Build} (h : Hashes) (p : Plan) (seen : Presented)
    (tx : Transaction) (i : Nat) (t : Invoked.Target b) (d : PathRun.Context b) (k : EntryPath.Cut b)

/-- All local successors have checked recipes applied to this active
input and its actual environment. This holds vacuously for zero outputs. -/
def Routed : Prop :=
  ∀ (j : Nat) output, ((project tx).authorized d.effects.world.input.outpoint)[j]? = some output →
    ∃ code : Lineage.Output, code.Checked h p t.actor.val ∧
      code.Passes h p seen d.env t.actor.val d.effects.world.input output

/-- The source declaration names a dynamic output. The position in the
full transaction and the coin in the projected ledger agree. No choice
of a new root or external approval is inferred from a count check. -/
def Handoff : Prop :=
  b.api.SourceInst.kind b.reader k.decl = .ok .Leader ∧
    ∃ handle q coin, b.api.SourceInst.emits b.reader k.decl = .ok (.Dynamic handle) ∧
      positions i tx.outputs = [q] ∧ d.effects.world.outputs[q]? = some coin ∧
      (project tx).authorized d.effects.world.input.outpoint = [coin]

/-- Typed entries replay the authored suffix even if a range is empty.
The empty and dynamic alternatives concern ownership and counts only. -/
def Outcome : Prop :=
  Handoff tx i d k ∨
  (Routed h p seen tx t d ∧
    (((b.api.SourceInst.kind b.reader k.decl = .ok .Delegate ∨
       (b.api.SourceInst.kind b.reader k.decl = .ok .Leader ∧
        b.api.SourceInst.emits b.reader k.decl = .ok .None)) ∧ positions i tx.outputs = []) ∨
     (b.api.SourceInst.kind b.reader k.decl = .ok .Leader ∧
       ∃ handles, b.api.SourceInst.emits b.reader k.decl = .ok (.Outputs handles) ∧
         RouteStep.Ran (PathRun.invocation k (DirectDemand.context h p d) (project tx)))))

def Sound : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {r : BuildStep.Table b}
    {vm : ScriptRun.VM b} {z layouts h p seen live tx i t d script covenant entries resolved k},
    LocalBuild.Accepted x r → LocalBuild.Assumptions x r vm layouts h p seen →
    ArtifactLock.Accepted b z → ArtifactLock.Readers x z h →
    Lineage.Initialized h p live → LedgerProjection.Valid (vm.ledger tx) live →
    GroupRules.Spend x vm layouts h seen tx i t d script covenant →
    Invoked.Origin t entries resolved k → PathRun.Runs k d →
    OutputRules.Permits k resolved (vm.ledger tx) i →
    (∀ {handles}, b.api.SourceInst.kind b.reader k.decl = .ok .Leader →
      b.api.SourceInst.emits b.reader k.decl = .ok (.Outputs handles) →
      TypedSite.Laws z r layouts h p seen (ScriptRun.projected vm tx) t d resolved k handles) →
    Lineage.Active h p seen d.effects.world.input t.actor.val d.env ∧
      Outcome h p seen (vm.ledger tx) i t d k

end ExitReplay
