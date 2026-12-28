import CheckedPathsSpec
import PathRunSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)

namespace Invoked

/-- Identify an invoked function by its actor and its position among
the actual retained functions. A function name alone is insufficient. -/
structure Target (b : Build) where
  actor : Usize
  owner : b.Id
  contract : b.Contract
  position : Nat
  fn : b.F

variable {b : Build} (t : Target b)

/-- These lookups involve the selected actor and the retained program
only. They require no choice of a source entry. -/
def Selected : Prop :=
  ∃ app label funcs,
    b.dispatch.ModelInst.app b.model = .ok app ∧ t.actor < app.actor_count ∧
    b.dispatch.ModelInst.actor b.model t.actor = .ok (some (t.owner, label)) ∧
    b.contracts.contract b.compiled t.owner = .ok (.Ok t.contract) ∧
    b.api.funcs b.reader t.contract = .ok funcs ∧
    funcs.val[t.position]? = some t.fn ∧ b.api.entrypoint b.reader t.fn = .ok true

/-- The resolved source belongs to this actor and has the invoked name.
The checked path is fixed before choosing any transaction. -/
structure Origin (entries : Slice b.Decl) (resolved : b.Resolved) (k : EntryPath.Cut b) : Prop where
  declarations : b.dispatch.ModelInst.entries b.model t.owner = .ok (.Ok entries)
  names : ∃ label, b.api.SourceInst.entry_name b.reader k.decl = .ok label ∧
    b.api.func_name b.reader t.fn = .ok label
  checked : EntryPath.Checked t.owner entries resolved t.fn k
  gate : Gate.ChecksPassed b.gate b.dispatch b.bounds b.routes b.reader b.model t.owner t.contract
    entries k.decl resolved k.xs t.fn

/-- For a selected target, one source path works for all executions of
that target satisfying the leader, source and local interpreter laws.
The recovered groups are the partition used by the lineage step. -/
def Replays (resolved : b.Resolved) (k : EntryPath.Cut b) : Prop :=
  ∀ (d : PathRun.Context b) (tx : Lineage.Tx),
    PathRun.Laws k d tx resolved t.fn → RouteStep.Ledger d.effects.world tx → PathRun.Runs k d →
    let a := PathRun.invocation k d tx
    EntryWindow.Replay a d.final ∧ ∃ groups,
      SlotPartition.Checked (PathRun.count d tx) groups ∧
      groups.length = k.prefixFacts.current.outputs.val.length ∧
      IndexMap.ByGroup a.effects groups a.group

def Sound : Prop :=
  ∀ {b : Build}, Selection.Readers b → Selection.Accepted b →
    SelectedEntries.SourceNamesUnique b →
    ∀ {t : Target b}, Selected t →
      ∃ entries resolved k, Origin t entries resolved k ∧ Replays t resolved k

end Invoked
