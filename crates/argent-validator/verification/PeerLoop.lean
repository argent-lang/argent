import PeerLoopSpec
import ReaderProof
import Binding

open Aeneas Aeneas.Std Aeneas.Std.WP Validator
open ReaderProof

namespace PeerLoop

variable {A S E : Type} (sil : ast.Sil A S E) (a : A)

private theorem nextIndex {body : Slice S} {i k : Usize} (inside : i.val < body.val.length)
    (added : (i + 1#usize : Result Usize) = .ok k) : k.val = i.val + 1 := by
  have size := body.property
  obtain ⟨_, result, value⟩ := specReturn (Usize.add_spec
    (x := i) (y := 1#usize) (by simp; omega))
  simpa using (congrArg UScalar.val (Result.ok_injective (added.symm.trans result))).trans value

private theorem uninitialized (stmt : S)
    (h : check.peers.uninitialized sil a stmt = .ok true) :
    ∃ binder ty, sil.stmt a stmt = .ok (.Let binder ty none) := by
  unfold check.peers.uninitialized at h
  obtain ⟨view, read, h⟩ := bindOk h
  cases view <;> try solve | simp at h
  case Let binder ty init =>
    cases init with
    | none => exact ⟨binder, ty, read⟩
    | some _ => simp at h

private theorem prefixScan (after : Slice S) (i next : Usize)
    (h : check.peers.traversal_loop0 sil a after i = .ok next) :
    ∀ (j : Nat) stmt, i.val ≤ j → j < next.val → after.val[j]? = some stmt →
      ∃ binder ty, sil.stmt a stmt = .ok (.Let binder ty none) := by
  intro j stmt lo hi atStmt
  rw [check.peers.traversal_loop0.eq_1] at h
  by_cases inside : i.val < after.val.length
  · rw [ite_eq_left (show i < after.len from inside)] at h
    obtain ⟨node, atNode, h⟩ := bindOk h
    obtain ⟨uninit, read, h⟩ := bindOk h
    cases uninit with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h
      have finish := Result.ok_injective h
      subst next
      omega
    | true =>
      simp only [ite_true] at h
      obtain ⟨k, added, rest⟩ := bindOk h
      have step := nextIndex inside added
      by_cases atStart : j = i.val
      · subst j
        have same := Option.some.inj ((sliceIndex atNode).symm.trans atStmt)
        subst stmt
        exact uninitialized sil a node read
      · exact prefixScan after k next rest j stmt (by omega) hi atStmt
  · rw [ite_eq_right (show ¬ i < after.len from inside)] at h
    have finish := Result.ok_injective h
    subst next
    omega
termination_by after.val.length - i.val

private theorem bodyScan (ident : Slice U8) (body : Slice S) (i next : Usize)
    (h : check.peers.traversal_loop1 sil a ident body i = .ok next) :
    ∀ (j : Nat) stmt, i.val ≤ j → j < next.val → body.val[j]? = some stmt →
      ast.preserves sil a stmt ident = .ok true := by
  intro j stmt lo hi atStmt
  rw [check.peers.traversal_loop1.eq_1] at h
  by_cases inside : i.val < body.val.length
  · rw [ite_eq_left (show i < body.len from inside)] at h
    obtain ⟨node, atNode, h⟩ := bindOk h
    obtain ⟨stable, read, h⟩ := bindOk h
    cases stable with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h
      have finish := Result.ok_injective h
      subst next
      omega
    | true =>
      simp only [ite_true] at h
      obtain ⟨k, added, rest⟩ := bindOk h
      have step := nextIndex inside added
      by_cases atStart : j = i.val
      · subst j
        have same := Option.some.inj ((sliceIndex atNode).symm.trans atStmt)
        subst stmt
        exact read
      · exact bodyScan ident body k next rest j stmt (by omega) hi atStmt
  · rw [ite_eq_right (show ¬ i < body.len from inside)] at h
    have finish := Result.ok_injective h
    subst next
    omega
termination_by body.val.length - i.val

private theorem named (e : E) (bytes : Slice U8) (h : ast.named sil a e bytes = .ok true) :
    sil.expr a e = .ok (.Ident bytes) := by
  unfold ast.named at h
  obtain ⟨view, read, h⟩ := bindOk h
  cases view <;> try solve | simp at h
  case Ident actual =>
    obtain ⟨same, compared, h⟩ := bindOk h
    cases same with
    | false => simp at h
    | true => exact byteEq actual bytes compared ▸ read

private theorem sameName {left right : Slice U8}
    (h : core.cmp.impls.PartialEqShared.ne
      (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) left right = .ok false) :
    left = right := by
  simp [core.cmp.impls.PartialEqShared.ne] at h
  obtain ⟨same, eq, h⟩ := bindOk h
  cases same with
  | false => simp at h
  | true => exact byteEq left right eq

theorem sound : Sound := by
  intro A S E sil a after handle actor optional code h
  unfold check.peers.traversal at h
  obtain ⟨next, scanned, h⟩ := bindOk h
  dsimp only at h
  split at h
  · simp at h
  obtain ⟨loop, atLoop, h⟩ := bindOk h
  obtain ⟨view, loopRead, h⟩ := bindOk h
  cases view <;> try solve | simp at h
  case For ident start stop max body =>
    obtain ⟨startView, startRead, h⟩ := bindOk h
    obtain ⟨maxView, maxRead, h⟩ := bindOk h
    cases startView <;> try solve | simp at h
    case Int first =>
      cases maxView <;> try solve | simp at h
      case Int limit =>
        simp only [lift, bind_ok] at h
        obtain ⟨position, posName, h⟩ := bindOk h
        obtain ⟨different, compared, h⟩ := bindOk h
        cases different with
        | true => simp at h
        | false =>
          simp only [Bool.false_eq_true, ite_false] at h
          obtain ⟨count, countName, h⟩ := bindOk h
          obtain ⟨countMatches, countRead, h⟩ := bindOk h
          cases countMatches with
          | false => simp at h
          | true =>
            simp only [ite_true] at h
            obtain ⟨last, checked, h⟩ := bindOk h
            split at h
            · simp at h
            · rename_i finish
              have complete : last = body.len := UScalar.eq_of_val_eq (by simpa using finish)
              obtain ⟨index, indexName, h⟩ := bindOk h
              obtain ⟨binding, indexRead, h⟩ := bindOk h
              cases binding with
              | none => simp at h
              | some pair =>
                obtain ⟨bindAt, lookup⟩ := pair
                dsimp only at h
                cases hZero : (bindAt : Nat) with
                | succ n => simp [hZero] at h
                | zero =>
                  have bindZero : bindAt = 0#usize := UScalar.eq_of_val_eq (by simpa using hZero)
                  rw [bindZero] at h
                  change (if body.len < 2#usize then Result.ok none else _) = _ at h
                  split at h
                  · simp at h
                  · obtain ⟨guard, atGuard, h⟩ := bindOk h
                    obtain ⟨state, stateName, h⟩ := bindOk h
                    obtain ⟨matched, actorRead, h⟩ := bindOk h
                    cases matched with
                    | false => simp at h
                    | true =>
                      simp only [ite_true] at h
                      obtain ⟨offset, offsetRead, h⟩ := bindOk h
                      cases offset with
                      | none => simp at h
                      | some n =>
                        obtain rfl := (Option.some.inj (Result.ok_injective h)).symm
                        have identEq := sameName compared
                        have stable : ∀ stmt ∈ body.val, ast.preserves sil a stmt ident = .ok true := by
                          intro stmt mem
                          obtain ⟨j, inside, eq⟩ := List.mem_iff_getElem.mp mem
                          apply bodyScan sil a ident body 0#usize last checked j stmt
                          · simp
                          · simpa [complete] using inside
                          · simpa [List.getElem?_eq_getElem inside] using eq
                        have atZero := Binding.sound sil a body index.deref .Int bindAt lookup indexRead
                        exact ⟨next, loop, start, stop, max, body, position, count, index, state,
                          lookup, guard, sliceIndex atLoop,
                          fun j s hi atS => prefixScan sil a after 0#usize next scanned j s (by simp) hi atS,
                          identEq ▸ loopRead, posName, countName, startRead, named sil a stop count.deref countRead,
                          maxRead, identEq ▸ stable, indexName, bindZero ▸ atZero, sliceIndex atGuard,
                          stateName, actorRead, identEq ▸ offsetRead⟩

end PeerLoop
