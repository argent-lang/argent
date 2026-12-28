import SingletonGroupSpec
import DelegatePairSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)
open DelegatePair (Input Valid)
open LedgerProjection (Transaction spentAt positions)

namespace SingletonPairs

variable {b : Build}

/-- Consistency between two views of the selected actor table. The
actor_name reader can only find a declaration in this application. -/
def LocalNames (b : Build) : Prop :=
  ∀ {id spelling}, b.dispatch.ModelInst.actor_name b.model id = .ok (some spelling) →
    ∃ app, ∃ (slot : Usize), ∃ label, b.dispatch.ModelInst.app b.model = .ok app ∧
      slot.val < app.actor_count.val ∧
      b.dispatch.ModelInst.actor b.model slot = .ok (some (id, label))

/-- The remaining fixed-alias and template operand facts at these
specific source handles. The peer's execution is absent from this law. -/
def LiveWith (p : Lineage.Plan) (i : Nat) (e : Input b) (k : EntryPath.Cut b)
    (xs : Slice b.Input) (needs : DelegatePair.Requirement e) : Prop :=
  ∀ {j : Usize} {input peer target a} {slot : Usize} {label}, xs.val[j.val]? = some input →
    SingletonGroup.Names e.d input a →
    InputHandle.Check e.t k j e.d e.world i peer target a false →
    b.dispatch.ModelInst.actor b.model slot = .ok (some (target, label)) →
    slot.val ∈ p.actors → needs k a slot

abbrev Live (h : Lineage.Hashes) (p : Lineage.Plan) (layouts : Lineage.Actor → List PhysicalSpan.Field)
    (i : Nat) (e : Input b) (k : EntryPath.Cut b) (xs : Slice b.Input) :=
  LiveWith p i e k xs (DelegatePair.operands h p layouts e)

/-- The actor at covenant position q is the resolved target of handle j.
Its actual entry has no continuations. If that actor declares delegates,
the entry is one of them and points back to the same coordinator. -/
def Peer (tx : Transaction) (runs : Nat → Option (Input b)) (i : Nat)
    (e : Input b) (k : EntryPath.Cut b) (j : Usize) (q : Nat) : Prop :=
  ∃ peer other entries resolved cut,
    (InputOrder.indices tx.inputs)[q]? = some peer ∧ peer ≠ i ∧ runs peer = some other ∧
    b.dispatch.ModelInst.consume_target b.model e.t.owner k.index j = .ok (some other.t.owner) ∧
    Invoked.Origin other.t entries resolved cut ∧ PathRun.Runs cut other.d ∧
    (positions peer tx.outputs).length = 0 ∧
    ((∃ decl ∈ entries.val, b.api.SourceInst.kind b.reader decl = .ok .Delegate) →
      b.api.SourceInst.kind b.reader cut.decl = .ok .Delegate ∧
      b.dispatch.ModelInst.consume_target b.model other.t.owner cut.index 0#usize =
        .ok (some e.t.owner))

/-- The entire group is accounted for. Every declared handle names
the actor actually executed at its slot. If that actor has delegates,
this entry is one of them and names this coordinator in return. -/
def Closed (tx : Transaction) (runs : Nat → Option (Input b)) (i : Nat)
    (e : Input b) (k : EntryPath.Cut b) (xs : Slice b.Input) : Prop :=
  let group := InputOrder.indices tx.inputs
  group[0]? = some i ∧ group.length = xs.val.length + 1 ∧ CoordinatedInput.Owns tx i ∧
    ∀ {j : Usize} {input}, xs.val[j.val]? = some input →
      Peer tx runs i e k j (j.val + 1)

def Sound : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {vm : ScriptRun.VM b}
    {layouts : Lineage.Actor → List PhysicalSpan.Field} {h p seen},
    Selection.Readers b → Selection.Accepted b → SelectedEntries.SourceNamesUnique b →
    LocalNames b → ExpectedIdentity.IdEquality b.dispatch.ModelInst → BackendRoot.Readers x p →
    BackendRoot.Accepted x → ScriptRun.Faithful x vm → DelegateTarget.FieldCount b layouts →
    (∀ j ∈ p.actors, PhysicalSpan.Models p j (layouts j)) → Lineage.Binding h p seen →
    ∀ {live tx} {runs : Nat → Option (Input b)}, Lineage.Initialized h p live →
    LedgerProjection.Valid (vm.ledger tx) live →
    (∀ {i coin}, spentAt (vm.ledger tx) i = some coin →
      ∃ e, runs i = some e ∧ Valid x vm layouts h p seen tx i e) →
    ∀ {i coin}, spentAt (vm.ledger tx) i = some coin →
      ∃ e entries resolved k, runs i = some e ∧ Invoked.Origin e.t entries resolved k ∧
        PathRun.Runs k e.d ∧ OutputRules.Permits k resolved (vm.ledger tx) i ∧
        GroupRules.Ordinary e.t entries resolved k (vm.ledger tx) i ∧
        GroupRules.Follower entries k (vm.ledger tx) i ∧
        ∀ {xs}, SingletonGroup.Fixed k xs → Live h p layouts i e k xs →
          Closed (vm.ledger tx) runs i e k xs

end SingletonPairs
