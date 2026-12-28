import SingletonPairsSpec
import SingletonGroup
import DelegatePair

open Aeneas Aeneas.Std Validator

namespace SingletonPairs

theorem sound : Sound := by
  intro b x vm layouts h p seen readers accepted names localNames ids views checks faithful
    counts models binding live tx runs initialized ledger all i coin spent
  obtain ⟨e, atInput, facts⟩ := all spent
  obtain ⟨entries, resolved, k, origin, run, permits, ordinary, _⟩ :=
    GroupRules.sound readers accepted names views checks faithful models ledger facts.spend
  refine ⟨e, entries, resolved, k, atInput, origin, run, permits, ?_⟩
  intro xs fixed locals
  obtain ⟨first, size, handles⟩ :=
    SingletonGroup.sound readers ids facts.spend origin run ordinary facts.ops fixed
  have owns := permits.2 ⟨fixed.kind, xs, fixed.read, fixed.nonempty⟩
  refine ⟨first, size, owns, ?_⟩
  intro j input atPos
  obtain ⟨peer, otherCoin, target, a, position, diff, member, spelling, access⟩ := handles atPos
  obtain ⟨app, slot, _, appRead, inside, found⟩ := localNames access.actorName
  have known := (views.localActors app appRead slot.val).2 ⟨slot, rfl, inside⟩
  obtain ⟨_, _, actorAt, inPlan, operands⟩ :=
    DelegateTarget.operands views counts models facts.spend.event.selected access found known
      (locals atPos spelling access)
  obtain ⟨other, atPeer, info⟩ := all member
  have same := DelegatePair.identifies readers accepted views checks faithful models binding
    initialized ledger facts info access actorAt inPlan operands
  subst target
  obtain ⟨decls, model, cut, src, ran, _, _, _, follower⟩ :=
    GroupRules.sound readers accepted names views checks faithful models ledger info.spend
  have zero := GroupRules.noneOwned member diff owns
  refine ⟨peer, other, decls, model, cut, position, diff, atPeer, access.source, src, ran,
    by rw [zero]; rfl, ?_⟩
  intro delegates
  have kind := follower first diff owns delegates
  obtain ⟨_, _, leader, actual, headAt, _, atLeader, source, _⟩ :=
    DelegatePair.paired readers accepted names ids views checks faithful counts models binding
      initialized ledger all info src ran kind
  cases Option.some.inj (headAt.symm.trans first)
  cases Option.some.inj (atLeader.symm.trans atInput)
  exact ⟨kind, source⟩

end SingletonPairs
