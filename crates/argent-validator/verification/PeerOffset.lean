import PeerOffsetSpec
import Current
import Peers

open Aeneas Aeneas.Std Validator ReaderProof

namespace PeerOffset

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
  intro A S E sil a lookup ident offset h
  unfold check.peers.loop_offset at h
  obtain ⟨expr, readCall, h⟩ := bindOk h
  cases expr <;> try solve | simp at h
  rename_i opcode args
  simp only [lift, bind_ok] at h
  obtain ⟨different, compared, h⟩ := bindOk h
  split at h
  · simp at h
  rename_i sameOpcode
  have no : different = false := by simpa using sameOpcode
  rw [no] at compared
  have nameBytes : opcode.val = Current.bytes "OpCovInputIdx" := by
    rw [sameName compared]
    rfl
  split at h
  · simp at h
  rename_i arity
  have length : args.val.length = 2 := by scalar_tac
  obtain ⟨ordinal, ordinalAt, h⟩ := bindOk h
  obtain ⟨expr, readOrdinal, h⟩ := bindOk h
  cases expr <;> try solve | simp at h
  rename_i op left right
  cases op <;> try solve | simp at h
  obtain ⟨expr, readOffset, h⟩ := bindOk h
  cases expr <;> try solve | simp at h
  rename_i actual
  obtain ⟨owner, ownerAt, h⟩ := bindOk h
  obtain ⟨_, ownerRead, h⟩ := bindOk h
  split at h <;> try solve | simp at h
  rename_i ownerNamed
  rw [ownerNamed] at ownerRead
  obtain ⟨_, identRead, h⟩ := bindOk h
  split at h <;> try solve | simp at h
  rename_i identNamed
  rw [identNamed] at identRead
  have offsetEq : actual = offset := by simpa using h
  have first : args.val[0]'(by omega) = owner := by
    have atZero : args.val[0]? = some owner := by simpa using sliceIndex ownerAt
    rwa [List.getElem?_eq_getElem (by omega : 0 < args.val.length), Option.some.injEq] at atZero
  have second : args.val[1]'(by omega) = ordinal := by
    have atOne : args.val[1]? = some ordinal := by simpa using sliceIndex ordinalAt
    rwa [List.getElem?_eq_getElem (by omega : 1 < args.val.length), Option.some.injEq] at atOne
  have operands : args.val = [owner, ordinal] :=
    (List.eq_getElem_of_length_eq_two _ length).trans (by rw [first, second])
  exact ⟨owner, ordinal, ⟨opcode, args, readCall, nameBytes, operands⟩,
    Current.namedShape sil a ownerRead,
    left, right, readOrdinal, offsetEq ▸ readOffset, Current.namedShape sil a identRead⟩

/-- The checked offset skips the leader and all preceding singleton peers. -/
theorem offset {before maximum : I64} {code : peers.Traversal}
    (h : peers.traverses before maximum code = .ok true) :
    code.offset.val = before.val + 1 := by
  unfold peers.traverses at h
  split at h <;> try solve | simp at h
  split at h <;> try solve | simp at h
  split at h <;> try solve | simp at h
  obtain ⟨value, subtracted, h⟩ := bindOk h
  have same : value = before := by simpa using h
  have diff := IScalar.sub_equiv code.offset (1#i64)
  rw [subtracted] at diff
  have arithmetic : before.val = code.offset.val - 1 := by simpa [same] using diff.2.1
  omega

end PeerOffset
