import PeerDistanceSpec
import Current
import ReaderPeers

open Aeneas Aeneas.Std Validator ReaderProof

namespace PeerDistance

variable {A S E : Type*} {sil : ast.Sil A S E} {a : A}

private theorem countOwner {e : E}
    (read : check.mixed.count_owner sil a e true = .ok (some true)) :
    Current.Count sil a true e := by
  simp only [check.mixed.count_owner, ↓reduceIte, lift, bind_ok] at read
  obtain ⟨arg, unaryRead, read⟩ := bindOk read
  cases arg with
  | none => simp at read
  | some owner =>
    obtain ⟨owned, named, read⟩ := bindOk read
    have yes : owned = true := by simpa using read
    rw [yes] at named
    exact ⟨owner, Current.unaryShape sil a rfl unaryRead, Current.namedShape sil a named⟩

private theorem pairArgs {args : Slice E} {owner position : E}
    (length : args.val.length = 2)
    (first : Slice.index_usize args 0#usize = .ok owner)
    (second : Slice.index_usize args 1#usize = .ok position) :
    args.val = [owner, position] := by
  apply List.ext_getElem?
  intro i
  by_cases zero : i = 0
  · subst i
    simpa using sliceIndex first
  by_cases one : i = 1
  · subst i
    simpa using sliceIndex second
  have after : 2 ≤ i := by omega
  rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simpa using after)]

/-- An active lookup recovers the covenant owner and the exact literal
accepted by the checker. In the suffix branch, the count has that owner too. -/
theorem sound : Sound := by
  intro A S E sil a e fromEnd slot read active
  simp only [check.mixed.lookup, ↓reduceIte, bind_ok] at read
  obtain ⟨view, expr, read⟩ := bindOk read
  cases view <;> try solve | simp at read
  case Call opcode args =>
    dsimp only at read
    split at read
    · simp at read
    rename_i notDifferentLength
    obtain ⟨different, compared, read⟩ := bindOk read
    cases different
    · obtain ⟨owner, first, read⟩ := bindOk read
      obtain ⟨position, second, read⟩ := bindOk read
      obtain ⟨owned, named, read⟩ := bindOk read
      have opcodeBytes : opcode.val = Current.bytes "OpCovInputIdx" := by
        simp only [core.cmp.impls.PartialEqShared.ne] at compared
        obtain ⟨same, eq, compared⟩ := bindOk compared
        cases same
        · simp at compared
        · rw [byteEq _ _ eq]
          rfl
      have length : args.val.length = 2 := by scalar_tac
      have call : Current.Call sil a e "OpCovInputIdx" [owner, position] :=
        ⟨opcode, args, expr, opcodeBytes, pairArgs length first second⟩
      have shape : owned = true ∧ Ordinal sil a fromEnd slot.ordinal.val position := by
        cases fromEnd
        · simp only [Bool.false_eq_true, ↓reduceIte] at read
          obtain ⟨same, lit, literal, literalVal⟩ :=
            ReaderPeers.slotLiteral sil a position owned slot read
          exact ⟨same.trans active, lit, literalVal, literal⟩
        · simp only [↓reduceIte] at read
          obtain ⟨shape, binary, read⟩ := bindOk read
          cases shape <;> try solve | simp at read
          case Binary op count offset =>
            cases op <;> try solve | simp at read
            obtain ⟨countOwnerResult, countRead, read⟩ := bindOk read
            cases countOwnerResult with
            | none => simp at read
            | some countOwned =>
              obtain ⟨bothOwned, combined, read⟩ := bindOk read
              obtain ⟨same, lit, literal, literalVal⟩ :=
                ReaderPeers.slotLiteral sil a offset bothOwned slot read
              rw [same.trans active] at combined
              have owners : owned = true ∧ countOwned = true := by
                cases owned <;> simp_all
              rw [owners.2] at countRead
              exact ⟨owners.1, lit, literalVal, count, offset, binary,
                countOwner countRead, literal⟩
      rw [shape.1] at named
      exact ⟨owner, position, call, Current.namedShape sil a named, shape.2⟩
    · simp at read

end PeerDistance
