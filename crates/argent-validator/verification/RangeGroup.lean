import RangeGroupSpec
import ReaderPeers
import PeerCount
import PeerLoop
import PeerOffset

open Aeneas Aeneas.Std Validator

namespace RangeGroup

theorem sound : Sound := by
  intro b x vm layouts h seen tx i t d script covenant entries resolved k xs r
    readers spend origin run ordinary source
  obtain ⟨pos, _, first, _, facts⟩ := ordinary source.kind
  have inside := source.inside
  have nonempty : xs.val ≠ [] := by intro eq; simp [eq] at inside
  rw [(facts.1 source.read nonempty).1] at first
  have checked := origin.gate.peers
  rw [readers.program] at checked
  obtain ⟨body, bounds, after, countAt, init, input, handle, card, lo, hi, guard, code, actor,
    retained, declared, inputRead, resolvedBounds, ⟨count, countName, countBinding⟩, slice,
    suffix, bounded, expected, traversal, rangeVal, totalVal, size, loop, traverses, guardEq,
    atCov, cov, active, binding, call, current, later, mixed⟩ :=
    ReaderPeers.verified.2 b.api b.dispatch.ModelInst b.bounds b.reader b.model
      k.decl resolved t.fn xs r source.kind source.read source.selected inside checked
  cases Result.ok_injective (retained.symm.trans origin.checked.retained)
  obtain ⟨_, named⟩ := source.shape r.val input declared
  have isRange : card = .Range := by
    simpa using congrArg Prod.snd (Result.ok_injective (inputRead.symm.trans named))
  subst card
  subst guard
  have ops := spend.ops
  rw [spend.view origin] at ops
  obtain ⟨interval, live⟩ := PeerCount.sound ops spend.inputs spend.members binding call
    current later countBinding slice bounded spend.empty run
  obtain ⟨n, low, high, length⟩ := size _ interval
  rw [totalVal, Int.toNat_natCast] at length
  have total : (InputOrder.indices (vm.ledger tx).inputs).length = xs.val.length + n := by omega
  have offset := PeerOffset.offset traverses
  rw [rangeVal] at offset
  refine ⟨first, ⟨n, input, handle, lo, hi, atCov, cov, active, countAt, count,
    after, code, actor⟩, total, declared, inputRead, resolvedBounds, ⟨low, high⟩,
    binding, call, current, later, countName, ?_, suffix, expected, loop.1, loop.2.1, offset,
    PeerLoop.sound _ _ _ _ _ _ _ traversal, mixed⟩
  intro cursor mid past prefixRun
  have stored := live past prefixRun
  rw [total, totalVal, Nat.cast_add, add_comm, add_sub_cancel_right] at stored
  exact stored

end RangeGroup
