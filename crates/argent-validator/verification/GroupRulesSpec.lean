import OutputRulesSpec
import GroupSourceSpec
import GroupTraceSpec
import InputOrderSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)
open LedgerProjection (Transaction positions project)

namespace GroupRules

variable {b : Build}

/-- The reader reports the actual declarations of this actor. A leader
is identified by the model's list of delegates naming that actor. -/
def Ordinary (t : Invoked.Target b) (entries : Slice b.Decl) (resolved : b.Resolved)
    (k : EntryPath.Cut b) (tx : Transaction) (i : Nat) : Prop :=
  b.api.SourceInst.kind b.reader k.decl = .ok .Leader →
    ∃ position firstDelegate,
      (InputOrder.indices tx.inputs)[position]? = some i ∧
      b.dispatch.ModelInst.delegate b.model t.owner 0#usize = .ok firstDelegate ∧
      GroupSource.Permits b.api.SourceInst b.bounds b.reader k.decl resolved
        entries firstDelegate.isSome position (InputOrder.indices tx.inputs).length

/-- If another input is first and owns every continuation, the selected
actor's ordinary entries cannot stand in for a delegate. The actor itself
must still be authenticated against the requested input handle. -/
def Follower (entries : Slice b.Decl) (k : EntryPath.Cut b) (tx : Transaction) (i : Nat) : Prop :=
  ∀ {leader}, (InputOrder.indices tx.inputs)[0]? = some leader →
    i ≠ leader → CoordinatedInput.Owns tx leader →
    (∃ e ∈ entries.val, b.api.SourceInst.kind b.reader e = .ok .Delegate) →
    b.api.SourceInst.kind b.reader k.decl = .ok .Delegate

/-- The successful script, group operations and payment operations
describe a single execution for this absolute input index. -/
structure Spend (x : BackendRoot.Products b) (vm : ScriptRun.VM b)
    (layouts : Lineage.Actor → List PhysicalSpan.Field) (h : Lineage.Hashes)
    (seen : Lineage.Presented) (tx : vm.Transaction) (i : Nat)
    (t : Invoked.Target b) (d : PathRun.Context b) (script : Lineage.Bytes)
    (covenant : d.V) : Prop where
  event : ScriptRun.Event x vm layouts h seen tx i t d script
  empty : EntryFrame.Empty d.initial
  view : ∀ {entries resolved k}, Invoked.Origin t entries resolved k →
    vm.view t.owner t.position = PathRun.view k
  ops : OwnershipTrace.Primitives b.api.SourceInst.SilInst b.reader
    (vm.view t.owner t.position) d.call.runtime d.call.domain i
    (project (vm.ledger tx)).outputs.length
    (positions i (vm.ledger tx).outputs).length covenant
  inputs : GroupTrace.Inputs b.api.SourceInst.SilInst b.reader d.call.runtime d.call.domain
  members : d.call.domain.inputs covenant = some (InputOrder.indices (vm.ledger tx).inputs)

/-- One matched source entry satisfies the output rules and the ordinary
group constraints together. The first input can be at any absolute index. -/
def Sound : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {vm : ScriptRun.VM b}
    {layouts : Lineage.Actor → List PhysicalSpan.Field} {h p seen},
    Selection.Readers b → Selection.Accepted b → SelectedEntries.SourceNamesUnique b →
    BackendRoot.Readers x p → BackendRoot.Accepted x → ScriptRun.Faithful x vm →
    (∀ a ∈ p.actors, PhysicalSpan.Models p a (layouts a)) →
    ∀ {tx i t d script live covenant}, LedgerProjection.Valid (vm.ledger tx) live →
      Spend x vm layouts h seen tx i t d script covenant →
      ∃ entries resolved k, Invoked.Origin t entries resolved k ∧ PathRun.Runs k d ∧
        OutputRules.Permits k resolved (vm.ledger tx) i ∧
        Ordinary t entries resolved k (vm.ledger tx) i ∧
        (ReaderRule5.Coordinated b.api.SourceInst b.reader k.decl →
          (InputOrder.indices (vm.ledger tx).inputs)[0]? = some i) ∧
        Follower entries k (vm.ledger tx) i

end GroupRules
