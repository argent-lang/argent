import DelegatePairSpec
import LeaderEntry
import DelegateTarget
import GroupRules
import PeerIdentity
import BackendRoot
import ScriptRun

open Aeneas Aeneas.Std Validator

namespace DelegatePair

theorem sound : Sound := by
  intro b x vm layouts h p seen readers accepted names ids views checks faithful counts models
    binding live tx runs initialized ledger all i coin spent
  obtain ⟨e, atInput, facts⟩ := all spent
  obtain ⟨entries, resolved, k, origin, run, permits, _⟩ :=
    GroupRules.sound readers accepted names views checks faithful models ledger facts.spend
  refine ⟨e, entries, resolved, k, atInput, origin, run, permits, ?_⟩
  intro kind
  obtain ⟨zero, size, peer, other, target, a, first, distinct, member, access⟩ :=
    DelegateRules.sound readers ids facts.spend origin run kind facts.unequal facts.ops
  obtain ⟨slot, label, ref, actorAt, known, points, operands⟩ :=
    DelegateTarget.sound readers accepted ids views counts models facts.spend.event.selected
      origin kind access (facts.live origin kind access)
  obtain ⟨leader, atLeader, info⟩ := all member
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
  have slotEq := PeerIdentity.sound binding separate ours
    (initialized _ (ledger.member active.reads.active)) active.reads.active theirs theirsAt
    known facts.reads operands used
  obtain ⟨_, _, _, _, _, read, _⟩ := event.selected
  rw [UScalar.eq_of_val_eq slotEq] at read
  have same : leader.t.owner = target :=
    congrArg Prod.fst (Option.some.inj (Result.ok_injective (read.symm.trans actorAt)))
  subst target
  obtain ⟨decls, model, cut, src, ran, payments, ordinary, _⟩ :=
    GroupRules.sound readers accepted names views checks faithful models ledger info.spend
  have paired := LeaderEntry.sound readers ids info.spend src ran info.unequal info.ops
    payments ordinary points first size
  exact ⟨size, zero, peer, leader, first, distinct, atLeader, access.source,
    decls, model, cut, src, ran, paired⟩

end DelegatePair
