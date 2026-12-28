import DelegateTargetSpec
import LeaderEntrySpec

open Aeneas Aeneas.Std Validator
open Selection (Build)
open LedgerProjection (Transaction spentAt positions)
open Lineage (Actor Hashes Plan Presented)

namespace DelegatePair

/-- The chosen execution at one absolute input. Each actor may have its
own value representation. Only the ledger and the build must be shared. -/
structure Input (b : Build) where
  t : Invoked.Target b
  d : PathRun.Context b
  script : Lineage.Bytes
  covenant : d.V
  world : LeaderOperand.World b.Stmt d.V
  width : b.Stmt → Nat

variable {b : Build}

/-- A site obligation for the exact statement and target ordinal
selected by the consume check. It is shared by all three input paths. -/
abbrev Requirement (e : Input b) :=
  EntryPath.Cut b → InputHandle.Site b e.d → Usize → Prop

def operands (h : Hashes) (p : Plan) (layouts : Actor → List PhysicalSpan.Field)
    (e : Input b) : Requirement e := fun _ a slot =>
  DelegateTarget.Live h p layouts e.t e.d e.world e.width a slot.val

structure ValidWith (x : BackendRoot.Products b) (vm : ScriptRun.VM b)
    (layouts : Actor → List PhysicalSpan.Field) (h : Hashes) (p : Plan) (seen : Presented)
    (tx : vm.Transaction) (i : Nat) (e : Input b) (needs : Requirement e) : Prop where
  spend : GroupRules.Spend x vm layouts h seen tx i e.t e.d e.script e.covenant
  unequal : DelegateSite.Unequal b.api.SourceInst.SilInst b.reader e.d.call.runtime
  ops : LeaderOperand.Primitives b.api.SourceInst.SilInst b.reader e.d.call.runtime
    e.d.call.domain e.world
  reads : PeerIdentity.Reads (vm.ledger tx) h seen e.d.effects.world e.d.codec e.world e.width
  live : ∀ {entries resolved k peer target a slot label},
    Invoked.Origin e.t entries resolved k →
    b.api.SourceInst.kind b.reader k.decl = .ok .Delegate →
    DelegateRules.Access e.t resolved k e.d e.world i peer target a →
    b.dispatch.ModelInst.actor b.model slot = .ok (some (target, label)) →
    slot.val ∈ p.actors → needs k a slot

abbrev Valid (x : BackendRoot.Products b) (vm : ScriptRun.VM b)
    (layouts : Actor → List PhysicalSpan.Field) (h : Hashes) (p : Plan) (seen : Presented)
    (tx : vm.Transaction) (i : Nat) (e : Input b) :=
  ValidWith x vm layouts h p seen tx i e (operands h p layouts e)

/-- Rule 2 in the same transaction. The resolved handle names the actor
actually executing at the first covenant input. That execution matches a
coordinated source entry and owns all continuations, even if there are none. -/
def Paired (tx : Transaction) (runs : Nat → Option (Input b)) (i : Nat)
    (e : Input b) (k : EntryPath.Cut b) : Prop :=
  let group := InputOrder.indices tx.inputs
  group.length ≥ 2 ∧ (positions i tx.outputs).length = 0 ∧
  ∃ peer leader, group[0]? = some peer ∧ peer ≠ i ∧ runs peer = some leader ∧
    b.dispatch.ModelInst.consume_target b.model e.t.owner k.index 0#usize = .ok (some leader.t.owner) ∧
    ∃ entries resolved cut, Invoked.Origin leader.t entries resolved cut ∧ PathRun.Runs cut leader.d ∧
      ReaderRule5.Coordinated b.api.SourceInst b.reader cut.decl ∧ CoordinatedInput.Owns tx peer

/-- Recover a matching execution and apply the delegate implication to
that same entry. Every tracked input has a fixed event in the run table. -/
def Sound : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {vm : ScriptRun.VM b}
    {layouts : Actor → List PhysicalSpan.Field} {h p seen},
    Selection.Readers b → Selection.Accepted b → SelectedEntries.SourceNamesUnique b →
    ExpectedIdentity.IdEquality b.dispatch.ModelInst → BackendRoot.Readers x p →
    BackendRoot.Accepted x → ScriptRun.Faithful x vm → DelegateTarget.FieldCount b layouts →
    (∀ j ∈ p.actors, PhysicalSpan.Models p j (layouts j)) → Lineage.Binding h p seen →
    ∀ {live tx} {runs : Nat → Option (Input b)}, Lineage.Initialized h p live →
    LedgerProjection.Valid (vm.ledger tx) live →
    (∀ {i coin}, spentAt (vm.ledger tx) i = some coin →
      ∃ e, runs i = some e ∧ Valid x vm layouts h p seen tx i e) →
    ∀ {i coin}, spentAt (vm.ledger tx) i = some coin →
      ∃ e entries resolved k, runs i = some e ∧ Invoked.Origin e.t entries resolved k ∧
        PathRun.Runs k e.d ∧ OutputRules.Permits k resolved (vm.ledger tx) i ∧
        (b.api.SourceInst.kind b.reader k.decl = .ok .Delegate →
          Paired (vm.ledger tx) runs i e k)

end DelegatePair
