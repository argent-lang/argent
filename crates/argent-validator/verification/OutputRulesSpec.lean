import ScriptRunSpec
import CoordinatedInputSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)
open LedgerProjection (Transaction positions project)

namespace OutputRules

variable {b : Build}

/-- Rule 4 counts the active input's authorized outputs. A delegate
must have none. A leader must meet its declared count or range. -/
def Count (k : EntryPath.Cut b) (resolved : b.Resolved) (mine : Nat) : Prop :=
  (b.api.SourceInst.kind b.reader k.decl = .ok .Delegate ∧ mine = 0) ∨
  (b.api.SourceInst.kind b.reader k.decl = .ok .Leader ∧
    ∃ source, check.outputs.declared b.api.SourceInst b.bounds b.reader k.decl resolved =
      .ok (some source) ∧ Outputs.allowed mine source)

/-- The same invocation, declaration and ledger determine both counts
and ownership. The coordinator's position within its group is Rule 3. -/
def Permits (k : EntryPath.Cut b) (resolved : b.Resolved) (tx : Transaction) (i : Nat) : Prop :=
  Count k resolved (positions i tx.outputs).length ∧
  (ReaderRule5.Coordinated b.api.SourceInst b.reader k.decl → CoordinatedInput.Owns tx i)

/-- Start with an actual VM event. The compiler checks identify the source
declaration. The proof must use that entry's execution for both results.
Only the output rules are in scope, including the count for a handoff. -/
def Sound : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {vm : ScriptRun.VM b}
    {layouts : Lineage.Actor → List PhysicalSpan.Field} {h p seen},
    Selection.Readers b → Selection.Accepted b → SelectedEntries.SourceNamesUnique b →
    BackendRoot.Readers x p → BackendRoot.Accepted x → ScriptRun.Faithful x vm →
    (∀ a ∈ p.actors, PhysicalSpan.Models p a (layouts a)) →
    ∀ {tx i t d script live}, ScriptRun.Event x vm layouts h seen tx i t d script →
      LedgerProjection.Valid (vm.ledger tx) live → EntryFrame.Empty d.initial →
      (∀ {entries resolved k}, Invoked.Origin t entries resolved k →
        vm.view t.owner t.position = PathRun.view k) →
      ∀ {covenant}, OwnershipTrace.Primitives b.api.SourceInst.SilInst b.reader
        (vm.view t.owner t.position) d.call.runtime d.call.domain i
        (project (vm.ledger tx)).outputs.length
        (positions i (vm.ledger tx).outputs).length covenant →
      ∃ entries resolved k, Invoked.Origin t entries resolved k ∧
        PathRun.Runs k d ∧ Permits k resolved (vm.ledger tx) i

end OutputRules
