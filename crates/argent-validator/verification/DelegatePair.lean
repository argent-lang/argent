import DelegatePairSpec
import LeaderEntry
import DelegateTarget
import GroupRules
import PeerIdentity
import BackendRoot
import ScriptRun

open Aeneas Aeneas.Std Validator

namespace DelegatePair

open Selection (Build)
open LedgerProjection (spentAt)

variable {b : Build} {x : BackendRoot.Products b} {vm : ScriptRun.VM b}
    {layouts : Lineage.Actor → List PhysicalSpan.Field} {h p seen live tx}
    {runs : Nat → Option (Input b)}

theorem identifies (readers : Selection.Readers b) (accepted : Selection.Accepted b)
    (views : BackendRoot.Readers x p) (checks : BackendRoot.Accepted x)
    (faithful : ScriptRun.Faithful x vm)
    (models : ∀ j ∈ p.actors, PhysicalSpan.Models p j (layouts j))
    (binding : Lineage.Binding h p seen) (initialized : Lineage.Initialized h p live)
    (ledger : LedgerProjection.Valid (vm.ledger tx) live)
    {i peer e other k ordinal target a slot label optional}
    (facts : Valid x vm layouts h p seen tx i e)
    (info : Valid x vm layouts h p seen tx peer other)
    (access : InputHandle.Check e.t k ordinal e.d e.world i peer target a optional)
    (actorAt : b.dispatch.ModelInst.actor b.model slot = .ok (some (target, label)))
    (known : slot.val ∈ p.actors)
    (operands : PeerIdentity.Operands h p e.t.actor.val slot.val e.d.env e.d.effects.world
      e.d.codec e.world e.width a.stmt a.before.frame.globals a.identity) :
    other.t.owner = target := by
  have active := facts.spend.event
  have event := info.spend.event
  have artifact := (BackendRoot.sound readers accepted views checks).1
  have separate := (RootFrames.sound artifact.count artifact.lookup artifact.localRoot artifact.frames).1
  have ours := (ScriptRun.interpret readers accepted views checks faithful models active).1
  have theirs := (ScriptRun.interpret readers accepted views checks faithful models event).1
  have theirsAt := event.reads.active
  rw [event.active] at theirsAt
  have used := access.used
  rw [← active.active] at used
  have slotEq := PeerIdentity.inputSound binding separate ours
    (initialized _ (ledger.member active.reads.active)) active.reads.active theirs theirsAt
    known facts.reads operands used
  obtain ⟨_, _, _, _, _, read, _⟩ := event.selected
  rw [UScalar.eq_of_val_eq slotEq] at read
  exact congrArg Prod.fst (Option.some.inj (Result.ok_injective (read.symm.trans actorAt)))

/-- Apply Rule 2 to the very same source cut that was identified when
checking the coordinator's consumes. -/
theorem paired (readers : Selection.Readers b) (accepted : Selection.Accepted b)
    (names : SelectedEntries.SourceNamesUnique b) (ids : ExpectedIdentity.IdEquality b.dispatch.ModelInst)
    (views : BackendRoot.Readers x p) (checks : BackendRoot.Accepted x)
    (faithful : ScriptRun.Faithful x vm) (counts : DelegateTarget.FieldCount b layouts)
    (models : ∀ j ∈ p.actors, PhysicalSpan.Models p j (layouts j))
    (binding : Lineage.Binding h p seen) (initialized : Lineage.Initialized h p live)
    (ledger : LedgerProjection.Valid (vm.ledger tx) live)
    (all : ∀ {i coin}, spentAt (vm.ledger tx) i = some coin →
      ∃ e, runs i = some e ∧ Valid x vm layouts h p seen tx i e)
    {i e entries resolved k} (facts : Valid x vm layouts h p seen tx i e)
    (origin : Invoked.Origin e.t entries resolved k) (run : PathRun.Runs k e.d)
    (kind : b.api.SourceInst.kind b.reader k.decl = .ok .Delegate) :
    Paired (vm.ledger tx) runs i e k := by
  obtain ⟨zero, size, peer, other, target, a, first, distinct, member, access⟩ :=
    DelegateRules.sound readers ids facts.spend origin run kind facts.unequal facts.ops
  obtain ⟨slot, label, ref, actorAt, known, points, operands⟩ :=
    DelegateTarget.sound readers accepted ids views counts models facts.spend.event.selected
      origin kind access (facts.live origin kind access)
  obtain ⟨leader, atLeader, info⟩ := all member
  have same := identifies readers accepted views checks faithful models binding initialized ledger
    facts info access.toCheck actorAt known operands
  subst target
  obtain ⟨decls, model, cut, src, ran, payments, ordinary, _⟩ :=
    GroupRules.sound readers accepted names views checks faithful models ledger info.spend
  have paired := LeaderEntry.sound readers ids info.spend src ran info.unequal info.ops
    payments ordinary points first size
  exact ⟨size, zero, peer, leader, first, distinct, atLeader, access.source,
    decls, model, cut, src, ran, paired⟩

theorem sound : Sound := by
  intro b x vm layouts h p seen readers accepted names ids views checks faithful counts models
    binding live tx runs initialized ledger all i coin spent
  obtain ⟨e, atInput, facts⟩ := all spent
  obtain ⟨entries, resolved, k, origin, run, permits, _⟩ :=
    GroupRules.sound readers accepted names views checks faithful models ledger facts.spend
  refine ⟨e, entries, resolved, k, atInput, origin, run, permits, ?_⟩
  exact paired readers accepted names ids views checks faithful counts models binding
    initialized ledger all facts origin run

end DelegatePair
