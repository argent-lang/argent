import RangeSidesSpec
import MixedPeers
import ExpectedIdentity
import PeerCount
import InputOrder

open Aeneas Aeneas.Std Validator Statements ControlRun

namespace RangeSides

private theorem lookup {A S E Ty V T : Type} {sil : ast.Sil A S E} {a : A}
    {d : View S E Ty} {m : Model S E Ty V T} {domain : TermRun.Domain V}
    {active total mine covenant group} {s st e value} {r j n count : Nat}
    (ops : OwnershipTrace.Primitives sil a d m domain active total mine covenant)
    (inputs : GroupTrace.Inputs sil a m domain) (members : domain.inputs covenant = some group)
    (size : group.length = count + n) (inside : j < count)
    (empty : EntryFrame.Empty st) (live : st.frame.globals ast.COV = some covenant)
    (viewed : Current.Lookup sil a true (PeerDistance.Ordinal sil a (decide (r < j))
      (if r < j then count - j else j + 1)) e) (evaluated : m.dst s st e value) :
    ∃ peer : Nat, group[slot r n j]? = some peer ∧ value = domain.num peer := by
  obtain ⟨_, _, call, ident, lit, ordinal, expr⟩ := viewed
  obtain ⟨cid, xs, k, peer, cidRead, kRead, found, atPeer, result⟩ := inputs.index call evaluated
  cases OwnershipTrace.readBinding ops empty live ident cidRead
  cases Option.some.inj (found.symm.trans members)
  have pos : k = slot r n j := by
    by_cases past : r < j
    · simp only [past, decide_true, ite_true] at expr ordinal
      have diff := PeerCount.adjusted ops inputs members empty live (.inr expr) kRead
      have arith := domain.num_inj diff
      rw [slot, ite_eq_left past]
      omega
    · simp only [past, decide_false, Bool.false_eq_true, ite_false] at expr ordinal
      rw [slot, ite_eq_right past]
      exact Int.ofNat.inj ((ops.guards.integer expr kRead).trans ordinal)
  exact ⟨peer, pos ▸ atPeer, result⟩

theorem sound : Sound := by
  intro b x vm layouts h seen tx i t d script covenant entries resolved k xs r g world
    ids spend origin run semantics source checked ledger group first size j input distinct atInput
  obtain ⟨handle, one⟩ := source.shape j.val input atInput
  have ne : j.val ≠ r.val := fun eq => distinct (UScalar.eq_of_val_eq eq)
  rw [ite_eq_right ne] at one
  obtain ⟨actor, expected, matched⟩ := MixedPeers.sound
    (api := b.api.SourceInst) (modelApi := b.dispatch.ModelInst)
    (reader := ⟨b.reader, b.model, resolved, k.body, xs, g.boundAt⟩) (handle := handle)
    checked.mixed distinct atInput one
  obtain ⟨_, _, target, label, fields, idAt, resolvedAt, named, count, shape⟩ :=
    ExpectedIdentity.sound ids expected
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (origin.checked.owner.symm.trans idAt))
  have ops := spend.ops
  rw [spend.view origin] at ops
  have inside := (List.getElem_of_getElem? atInput).choose
  obtain ⟨peer, index, state, s, before, after, found, idx, st, reached,
    step, empty, stored, guard, used⟩ :=
    PeerSite.withLookup (slot := slot r.val g.n j.val) (group := InputOrder.indices (vm.ledger tx).inputs)
      (shape := Current.Lookup b.api.SourceInst.SilInst b.reader true
        (PeerDistance.Ordinal b.api.SourceInst.SilInst b.reader (decide (r.val < j.val))
          (if r.val < j.val then xs.val.length - j.val else j.val + 1)))
      ops semantics checked.covenant checked.call checked.active matched
      (fun clean live viewed eval =>
        lookup ops spend.inputs spend.members size inside clean live viewed eval) spend.empty run
  obtain ⟨coin, spent⟩ := InputOrder.mem_iff.mp (List.mem_of_getElem? found)
  have different : peer ≠ i := by
    intro eq
    subst peer
    obtain ⟨_, _, unique⟩ := InputOrder.sound (t := vm.ledger tx) spent
    have bad := (unique found).trans (unique first).symm
    unfold slot at bad
    split at bad <;> omega
  exact ⟨peer, coin, target, ⟨index.deref, state.deref, label, fields, actor, s, before, after⟩,
    found, different, spent, ⟨handle, index, state, one, idx, rfl, st, rfl⟩,
    resolvedAt, named, count, shape, reached, step, empty, stored, guard, used⟩

end RangeSides
