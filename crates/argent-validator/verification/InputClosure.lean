import InputClosureSpec
import SingletonPairs
import ConsumeShape
import PeerPartition
import RangeGroup
import RangeSides
import RangeItems

open Aeneas Aeneas.Std Validator
open DelegatePair (Input Valid)
open LedgerProjection (spentAt)

namespace InputClosure

theorem sound : Sound := by
  intro b x vm layouts h p seen readers accepted names localNames ids views checks faithful
    counts models binding live tx runs initialized ledger inputs i coin spent
  have all : ∀ {i coin}, spentAt (vm.ledger tx) i = some coin →
      ∃ e, runs i = some e ∧ Valid x vm layouts h p seen tx i e := by
    intro i coin hit
    obtain ⟨e, found, valid, _⟩ := inputs hit
    exact ⟨e, found, valid⟩
  obtain ⟨e, entries, resolved, k, atInput, origin, run, permits, ordinary, follower, singles⟩ :=
    SingletonPairs.sound readers accepted names localNames ids views checks faithful
      counts models binding initialized ledger all spent
  obtain ⟨_, other, facts, laws⟩ := inputs spent
  cases Option.some.inj (atInput.symm.trans other)
  refine ⟨e, entries, resolved, k, atInput, origin, run, permits, ordinary, follower,
    DelegatePair.paired readers accepted names ids views checks faithful counts models
      binding initialized ledger all facts origin run, ?_⟩
  intro coordinated
  obtain ⟨xs, source⟩ := ConsumeShape.sound readers origin coordinated
  refine ⟨xs, ?_⟩
  rcases source with fixed | ⟨r, ranged⟩
  · exact .inl ⟨fixed, singles fixed (laws origin fixed.read coordinated).single⟩
  have ops := laws origin ranged.read coordinated
  obtain ⟨first, g, length, checked⟩ := RangeGroup.sound readers facts.spend origin run ordinary ranged
  have owns := permits.2 coordinated
  refine .inr ⟨r, ranged, first, owns, g.n, g.input, g.handle, g.lo, g.hi,
    checked.declared, checked.ranged, checked.bounds, checked.within.1, checked.within.2,
    length, ?_⟩
  intro q positive inside
  rw [length] at inside
  obtain ⟨j, decl, present, member, unique⟩ := PeerPartition.sound ranged.inside positive inside
  refine ⟨j, decl, present, member, unique, ?_⟩
  unfold PeerPartition.Member at member
  by_cases same : j = r
  · subst j
    rw [ite_eq_left rfl] at member
    let tick := q - (r.val + 1)
    have lt : tick < g.n := by unfold tick; omega
    obtain ⟨_, _, _, _, pos, diff, spentAtPeer, spelling, access⟩ :=
      RangeItems.sound ids facts.spend origin run facts.ops ops.schedule ops.add checked first tick lt
    have slot : r.val + 1 + tick = q := by unfold tick; omega
    rw [slot] at pos
    exact SingletonPairs.peer readers accepted names localNames ids views checks faithful counts
      models binding initialized ledger all atInput facts first owns pos diff spentAtPeer access
      (ops.range checked.declared spelling access)
  · have ne : j.val ≠ r.val := fun eq => same (UScalar.eq_of_val_eq eq)
    rw [ite_eq_right ne] at member
    obtain ⟨_, _, _, _, pos, diff, spentAtPeer, spelling, access⟩ :=
      RangeSides.sound ids facts.spend origin run facts.ops ranged checked first length same present
    rw [member]
    exact SingletonPairs.peer readers accepted names localNames ids views checks faithful counts
      models binding initialized ledger all atInput facts first owns pos diff spentAtPeer access
      (ops.single present spelling access)

end InputClosure
