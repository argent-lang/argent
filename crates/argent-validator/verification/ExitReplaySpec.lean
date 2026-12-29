import ExitKindSpec
import StorageOpeningSpec
import TypedSiteSpec
import InlineTraceSpec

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

/-- The declaration decides which source semantics applies. Even a
zero-length typed range uses the typed rule. No case tests the
observed number of continuations to decide whether to replay. -/
def listed : Option (Slice b.Output) :=
  match (b.api.SourceInst.kind b.reader k.decl).match with
  | .ok .Leader =>
    match (b.api.SourceInst.emits b.reader k.decl).match with
    | .ok (.Outputs handles) => some handles
    | _ => none
  | _ => none

/-- A typed exit retains a single trace from which every authorized
output and each in-place state value can be recovered. -/
def Replay (owner : Lineage.Actor) : Prop :=
  match listed k with
  | some _ => InlineTrace.Replay (PathRun.invocation k (DirectDemand.context h p k d) (project tx))
      d.final h p owner (project tx)
  | none => EntryWindow.Replay (PathRun.actions k d d.effects) d.final

/-- All entry modes have the same setup. Only a typed list invokes
the local transport obligations. Foreign constraints, service calls
and embedded statements still have their ordinary operational laws. -/
structure Laws (z : ArtifactLock.Objects) (r : BuildStep.Table b)
    (layouts : PhysicalOperands.Layouts) (resolved : b.Resolved) : Prop where
  setup : PathRun.Setup k d
  plain : listed k = none →
    EntryWindow.Body (PathRun.window k d d.effects t.fn)
      (AuthRun.positions (PathRun.call k d) d.effects)
  typed : ∀ {handles}, listed k = some handles →
    TypedSite.Laws z r layouts h p seen (project tx) t d resolved k handles

/-- The exit class links counts to the matching declaration.
Replay of the authored suffix is common to all classes. -/
def Outcome : Prop :=
  Handoff tx i d k ∨
  (Routed h p seen tx t d ∧
    (((b.api.SourceInst.kind b.reader k.decl = .ok .Delegate ∨
       (b.api.SourceInst.kind b.reader k.decl = .ok .Leader ∧
        b.api.SourceInst.emits b.reader k.decl = .ok .None)) ∧ positions i tx.outputs = []) ∨
     (b.api.SourceInst.kind b.reader k.decl = .ok .Leader ∧
       ∃ handles, b.api.SourceInst.emits b.reader k.decl = .ok (.Outputs handles))))

def Sound : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {r : BuildStep.Table b}
    {vm : ScriptRun.VM b} {z layouts h p seen live tx i t d script covenant entries resolved k},
    LocalBuild.Accepted x r → LocalBuild.Assumptions x r vm layouts h p seen →
    ArtifactLock.Accepted b z → ArtifactLock.Readers x z h →
    Lineage.Initialized h p live → LedgerProjection.Valid (vm.ledger tx) live →
    GroupRules.Spend x vm layouts h seen tx i t d script covenant →
    Invoked.Origin t entries resolved k → PathRun.Runs k d →
    OutputRules.Permits k resolved (vm.ledger tx) i →
    Laws h p seen (vm.ledger tx) t d k z r layouts resolved →
    Lineage.Active h p seen d.effects.world.input t.actor.val d.env ∧
      (∀ layout, PhysicalSpan.Models p t.actor.val layout →
        StorageOpening.Opened p t.actor.val layout d.env script) ∧
      Replay h p (vm.ledger tx) d k t.actor.val ∧
      Outcome h p seen (vm.ledger tx) i t d k

end ExitReplay
