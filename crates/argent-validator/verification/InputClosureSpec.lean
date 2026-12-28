import SingletonPairsSpec
import RangeItemsSpec
import PeerPartitionSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)
open DelegatePair (Input Valid)
open LedgerProjection (Transaction spentAt)

namespace InputClosure

variable {b : Build}

/-- Additional target semantics and live physical operands for consumes.
These refer only to the coordinating execution and the actor table.
They do not assume which actors or entries the other inputs execute. -/
structure LawsWith (p : Lineage.Plan) (i : Nat) (e : Input b)
    (k : EntryPath.Cut b) (xs : Slice b.Input) (needs : DelegatePair.Requirement e) : Prop where
  single : SingletonPairs.LiveWith p i e k xs needs
  schedule : PeerSchedule.Primitives b.api.SourceInst.SilInst b.reader
    (PathRun.view k) e.d.call.runtime e.d.call.domain
  add : RangeItems.Addition b.api.SourceInst.SilInst b.reader e.d.call.runtime e.d.call.domain
  range : ∀ {r : Usize} {input peer target a optional} {slot : Usize} {label},
    xs.val[r.val]? = some input → SingletonGroup.NamesFor e.d input .Range a →
    InputHandle.Check e.t k r e.d e.world i peer target a optional →
    b.dispatch.ModelInst.actor b.model slot = .ok (some (target, label)) →
    slot.val ∈ p.actors → needs k a slot

abbrev Laws (h : Lineage.Hashes) (p : Lineage.Plan)
    (layouts : Lineage.Actor → List PhysicalSpan.Field) (i : Nat) (e : Input b)
    (k : EntryPath.Cut b) (xs : Slice b.Input) :=
  LawsWith p i e k xs (DelegatePair.operands h p layouts e)

/-- A variable group. With m declarations and n inputs in the range,
the size is 1 + (m−1) + n. The slot formulation also covers n = 0.
Each non-leader slot has exactly one owner in the source declaration,
and its spent input runs that actor and points back when required. -/
def Ranged (tx : Transaction) (runs : Nat → Option (Input b)) (i : Nat)
    (e : Input b) (resolved : b.Resolved) (k : EntryPath.Cut b)
    (xs : Slice b.Input) (r : Usize) : Prop :=
  let group := InputOrder.indices tx.inputs
  group[0]? = some i ∧ CoordinatedInput.Owns tx i ∧
    ∃ (n : Nat) (input : b.Input) (handle : Slice U8) (lo hi : I64),
      xs.val[r.val]? = some input ∧ b.api.SourceInst.input b.reader input = .ok (handle, .Range) ∧
      b.bounds.input_bounds resolved r = .ok (some (handle, lo, hi)) ∧
      lo.val ≤ n ∧ (n : Int) ≤ hi.val ∧ group.length = xs.val.length + n ∧
      ∀ q : Nat, 0 < q → q < group.length →
        ∃ (j : Usize) (decl : b.Input), xs.val[j.val]? = some decl ∧
          PeerPartition.Member r.val n j.val q ∧
          (∀ l : Usize, PeerPartition.Member r.val n l.val q → l = j) ∧
          SingletonPairs.Peer tx runs i e k j q

/-- One selected source entry and target run for the input rules and
continuation guards. Both directions of actor identification refer
to a single table of successful VM events for this transaction. -/
def Permits (tx : Transaction) (runs : Nat → Option (Input b)) (i : Nat)
    (e : Input b) (entries : Slice b.Decl) (resolved : b.Resolved) (k : EntryPath.Cut b) : Prop :=
  OutputRules.Permits k resolved tx i ∧ GroupRules.Ordinary e.t entries resolved k tx i ∧
  GroupRules.Follower entries k tx i ∧
  (b.api.SourceInst.kind b.reader k.decl = .ok .Delegate → DelegatePair.Paired tx runs i e k) ∧
  (ReaderRule5.Coordinated b.api.SourceInst b.reader k.decl →
    ∃ xs, (SingletonGroup.Fixed k xs ∧ SingletonPairs.Closed tx runs i e k xs) ∨
      ∃ r, ConsumeShape.Ranged k xs r ∧ Ranged tx runs i e resolved k xs r)

def Sound : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {vm : ScriptRun.VM b}
    {layouts : Lineage.Actor → List PhysicalSpan.Field} {h p seen},
    Selection.Readers b → Selection.Accepted b → SelectedEntries.SourceNamesUnique b →
    SingletonPairs.LocalNames b → ExpectedIdentity.IdEquality b.dispatch.ModelInst →
    BackendRoot.Readers x p → BackendRoot.Accepted x → ScriptRun.Faithful x vm →
    DelegateTarget.FieldCount b layouts →
    (∀ j ∈ p.actors, PhysicalSpan.Models p j (layouts j)) → Lineage.Binding h p seen →
    ∀ {live tx} {runs : Nat → Option (Input b)}, Lineage.Initialized h p live →
    LedgerProjection.Valid (vm.ledger tx) live →
    (∀ {i coin}, spentAt (vm.ledger tx) i = some coin →
      ∃ e, runs i = some e ∧ Valid x vm layouts h p seen tx i e ∧
        ∀ {entries resolved k xs}, Invoked.Origin e.t entries resolved k →
          b.api.SourceInst.inputs b.reader k.decl = .ok xs →
          ReaderRule5.Coordinated b.api.SourceInst b.reader k.decl → Laws h p layouts i e k xs) →
    ∀ {i coin}, spentAt (vm.ledger tx) i = some coin →
      ∃ e entries resolved k, runs i = some e ∧ Invoked.Origin e.t entries resolved k ∧
        PathRun.Runs k e.d ∧ Permits (vm.ledger tx) runs i e entries resolved k

end InputClosure
