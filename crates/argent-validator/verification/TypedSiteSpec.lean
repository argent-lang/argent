import GroupRulesSpec
import LocalBuildSpec
import DirectSiteSpec
import ShellHitSpec

open Aeneas Aeneas.Std Validator ControlRun
open Selection (Build)
open Lineage (Hashes Plan Presented Tx)

namespace TypedSite

variable {b : Build}

/-- Additional obligations for a typed output list. The entry
reader, initial target stack, count primitives and absolute input index
already belong to the VM record used to check group membership. -/
structure Laws (z : ArtifactLock.Objects) (r : BuildStep.Table b) (layouts : PhysicalOperands.Layouts) (h : Hashes)
    (p : Plan) (seen : Presented) (tx : Tx) (t : Invoked.Target b)
    (d : PathRun.Context b) (resolved : b.Resolved) (k : EntryPath.Cut b) (handles : Slice b.Output) : Prop where
  idAt : r.ids[d.ordinal]? = some (t.owner, k.index)
  row : r.entries.val[d.ordinal]? = some d.transport
  aligned : DeclaredOutputs.Aligned b.api.SourceInst b.reader handles k.prefixFacts.current.outputs.val
  lookup : CurrentValue.Lookup b.api.SourceInst.SilInst b.reader
    (EntryWindow.prefixModel (PathRun.site k d tx t.fn)) d.call.domain d.effects.world
  constants : DirectSite.Runtime h p t k d tx
  body : EntryWindow.Body (DirectSite.site h p t k d tx)
    (DirectSite.policy z h p t k d tx resolved)
  primitive : RouteCoin.Primitive d.codec h p seen t.actor.val d.effects.validation
  materialized : ∀ {inputs}, ShellProgram.Read r.shell t.owner t.contract inputs →
    ShellHit.Reads (ShellHit.row inputs) h p layouts r.bindings
      (PathRun.invocation k (DirectDemand.context h p k d) tx)

/-- Replay and lineage evidence apply to this same retained function and
matched cut. No second choice of a matching source entry is needed. -/
def Sound : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {r : BuildStep.Table b}
    {vm : ScriptRun.VM b} {z layouts h p seen live tx i t d script covenant entries resolved k handles},
    LocalBuild.Accepted x r → LocalBuild.Assumptions x r vm layouts h p seen →
    ArtifactLock.Accepted b z → ArtifactLock.Readers x z h →
    LedgerProjection.Valid (vm.ledger tx) live →
    GroupRules.Spend x vm layouts h seen tx i t d script covenant →
    Invoked.Origin t entries resolved k → PathRun.Runs k d →
    Lineage.Active h p seen d.effects.world.input t.actor.val d.env →
    b.api.SourceInst.kind b.reader k.decl = .ok .Leader →
    b.api.SourceInst.emits b.reader k.decl = .ok (.Outputs handles) →
    PathRun.Setup k d → Laws z r layouts h p seen (ScriptRun.projected vm tx) t d resolved k handles →
    let projected := ScriptRun.projected vm tx
    let source := DirectDemand.context h p k d
    EntryLineage.Spend h p seen r.entries r.bindings live projected d.effects.world.input.outpoint
      (PathRun.site k source projected t.fn) (PathRun.plan k source projected resolved)

end TypedSite
