import RangeItemsSpec
import PeerSchedule
import PeerVisit
import PeerOffset
import ExpectedIdentity
import InputOrder

open Aeneas Aeneas.Std Validator Statements ControlRun

namespace RangeItems

private abbrev plainModel {S E Ty V T : Type} (m : Model S E Ty V T) : Model S E Ty V T :=
  { m with valid := fun _ _ => True }

/-- Evaluate the exact offset plus the current loop ordinal. This is
a covenant position. The result of OpCovInputIdx is an absolute index. -/
private theorem lookup {A S E Ty V T : Type} {sil : ast.Sil A S E} {a : A}
    {d : View S E Ty} {m : Model S E Ty V T} {domain : TermRun.Domain V}
    {active total mine covenant group s st e value label offset} {r j : Nat}
    (ops : OwnershipTrace.Primitives sil a d m domain active total mine covenant)
    (inputs : GroupTrace.Inputs sil a m domain) (members : domain.inputs covenant = some group)
    (add : Addition sil a m domain) (empty : EntryFrame.Empty st)
    (live : st.frame.globals ast.COV = some covenant)
    (position : st.frame.globals label = some (domain.num j))
    (offsetRead : check.peers.loop_offset sil a e label = .ok (some offset))
    (start : offset.val = (r : Int) + 1) (evaluated : m.dst s st e value) :
    ∃ peer : Nat, group[r + 1 + j]? = some peer ∧ value = domain.num peer := by
  obtain ⟨_, _, call, id, _, _, sum, literal, counter⟩ := PeerOffset.sound offsetRead
  obtain ⟨cid, xs, slot, peer, cidRead, kRead, found, atPeer, result⟩ := inputs.index call evaluated
  cases OwnershipTrace.readBinding ops empty live id cidRead
  cases Option.some.inj (found.symm.trans members)
  obtain ⟨_, _, readLeft, readRight, added⟩ := add sum kRead
  have right := ops.guards.identifier counter readRight
  simp only [FrameRun.targetLocation, empty.1, LayoutRun.targetSlot, Store.read] at right
  have leftEq := (ops.guards.integer literal readLeft).trans start
  have rightEq := domain.num_inj (Option.some.inj (right.symm.trans position))
  have slotEq := domain.num_inj added
  have same : slot = r + 1 + j := by omega
  exact ⟨peer, same ▸ atPeer, result⟩

theorem sound : Sound := by
  intro b x vm layouts h seen tx i t d script covenant entries resolved k xs r g world
    ids spend origin run semantics laws add checked ledger group first j inside
  obtain ⟨_, _, target, label, fields, idAt, resolvedAt, named, count, shape⟩ :=
    ExpectedIdentity.sound ids checked.expected
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (origin.checked.owner.symm.trans idAt))
  have ops := spend.ops
  rw [spend.view origin] at ops
  obtain ⟨loop, body, index, state, init, guard, binder, mid, out,
    indexName, stateName, stable, atGuard, auth, offset, binderAt, empty, executed, lift⟩ :=
    PeerSchedule.sound ops laws checked spend.empty run
  have tick : ((List.range g.n).map (fun k : Nat => d.call.domain.num (k : Int)))[j]? =
      some (d.call.domain.num j) := by simp [inside]
  obtain ⟨start, finish, ready, position, iteration, back⟩ :=
    PeerVisit.sound ops.entry binderAt empty executed tick
  obtain ⟨⟨node, atNode, decl⟩, _⟩ := stable
  have split : body.val = node :: guard :: body.val.drop 2 := by
    have atZero : body.val[0]? = some node := atNode
    obtain ⟨firstIn, firstEq⟩ := List.getElem?_eq_some_iff.mp atZero
    obtain ⟨nextIn, nextEq⟩ := List.getElem?_eq_some_iff.mp atGuard
    change body.val.drop 0 = _
    rw [List.drop_eq_getElem_cons firstIn, firstEq, List.drop_eq_getElem_cons nextIn, nextEq]
  rw [split] at iteration
  cases iteration with
  | step bind more =>
    rename_i before
    have live : start.frame.globals ast.COV = some covenant := by
      refine (lift (s := node) (back ?_)).2
      rw [split]
      exact .first (.head bind) more
    obtain ⟨cmd, operand, key, atIndex⟩ := ops.readers.declaration decl
    have spelling := ops.readers.noWrite.binder decl atIndex
    obtain ⟨value, evaluated, stored⟩ := SilHead.declared (m := plainModel d.call.runtime)
      ops.entry cmd operand atIndex bind
    obtain ⟨peer, found, result⟩ :=
      lookup ops spend.inputs spend.members add ready live position offset checked.offset evaluated
    have clean := EntryFrame.stepEmpty ops.entry ready bind
    cases more with
    | step hit rest =>
      rename_i after
      have installed : before.frame.globals index.deref = some (d.call.domain.num peer) := by
        rw [Exit.next.inj stored, ← spelling, result]
        simp [Store.put]
      have viewed := ReaderDelegate.inputShape _ _ _ _ _ _ _ auth
      have used := LeaderOperand.inputSound ops semantics viewed hit clean installed
      obtain ⟨coin, spent⟩ := InputOrder.mem_iff.mp (List.mem_of_getElem? found)
      have distinct : peer ≠ i := by
        intro eq
        subst peer
        obtain ⟨_, _, unique⟩ := InputOrder.sound (t := ledger) spent
        have bad := (unique found).trans (unique first).symm
        omega
      refine ⟨peer, coin, target, ⟨index.deref, state.deref, label, fields, g.actor,
        guard, before, after⟩, found, distinct, spent,
        ⟨g.handle, index, state, checked.ranged, indexName, rfl, stateName, rfl⟩,
        resolvedAt, named, count, shape, ?_, hit, clean, installed, viewed, used⟩
      refine (lift (back ?_)).1
      rw [split]
      exact .tail bind (.first (.head hit) rest)

end RangeItems
