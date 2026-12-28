import PeerBoundsSpec
import Current
import ReaderOutputs

open Aeneas Aeneas.Std Validator ReaderProof

namespace PeerBounds

variable {A S E : Type*} {sil : ast.Sil A S E} {a : A}

private theorem countOwner {value : E}
    (h : check.mixed.count_owner sil a value true = .ok (some true)) :
    Current.Count sil a true value := by
  unfold check.mixed.count_owner at h
  simp only [↓reduceIte, lift, bind_ok] at h
  obtain ⟨arg, read, h⟩ := bindOk h
  cases arg with
  | none => simp at h
  | some arg =>
    obtain ⟨owner, named, h⟩ := bindOk h
    have yes : owner = true := by simpa using h
    rw [yes] at named
    exact ⟨arg, Current.unaryShape sil a rfl read, Current.namedShape sil a named⟩

private theorem countBinding {value : E} {subtract : I64}
    (h : check.outputs.count_binding sil a value true = .ok (some (true, subtract))) :
    CountSyntax sil a value subtract := by
  have direct (h : (do
      let result ← check.mixed.count_owner sil a value true
      match result with
      | none => Result.ok none
      | some active => Result.ok (some (active, 0#i64))) = .ok (some (true, subtract))) :
      CountSyntax sil a value subtract := by
    obtain ⟨owner, count, h⟩ := bindOk h
    cases owner with
    | none => simp at h
    | some active =>
      have facts : active = true ∧ 0#i64 = subtract := by simpa using h
      rw [facts.1] at count
      exact Or.inl ⟨facts.2.symm, countOwner count⟩
  unfold check.outputs.count_binding at h
  obtain ⟨expr, read, h⟩ := bindOk h
  cases expr <;> try exact direct h
  rename_i op count offset
  cases op <;> try exact direct h
  obtain ⟨expr, readOffset, h⟩ := bindOk h
  cases expr <;> try solve | simp at h
  rename_i literal
  obtain ⟨owner, countRead, h⟩ := bindOk h
  cases owner with
  | none => simp at h
  | some active =>
    have facts : active = true ∧ literal = subtract := by simpa using h
    rw [facts.1] at countRead
    exact Or.inr ⟨count, offset, read, countOwner countRead, facts.2 ▸ readOffset⟩

private theorem addVal {x y z : Usize} (h : (x + y : Result Usize) = .ok z) :
    z.val = x.val + y.val := by
  have facts := UScalar.add_equiv x y
  rw [h] at facts
  exact facts.2.1

theorem sound : Sound := by
  intro A S E sil a body bounds pos subtract lo hi sliced h
  unfold check.outputs.bounded at h
  dsimp only at h
  split at h
  · simp at h
  rename_i width
  have length : bounds.val.length = 3 := by scalar_tac
  have room : pos.val + 2 < body.val.length := by
    rw [sliced, List.slice, List.length_take, List.length_drop] at length
    omega
  have atBody {j : Nat} {i : Usize} {s : S} (index : i.val = j) (within : j < 3)
      (read : Slice.index_usize bounds i = .ok s) :
      s = body.val[pos.val + j]'(by omega) := by
    have atIndex := sliceIndex read
    rw [index, sliced, List.slice, Nat.add_sub_cancel_left, List.getElem?_take_of_lt within,
      List.getElem?_drop, List.getElem?_eq_getElem (by omega : pos.val + j < body.val.length)] at atIndex
    exact (Option.some.inj atIndex).symm
  unfold check.outputs.bounded_at at h
  dsimp only at h
  split at h
  · simp at h
  obtain ⟨_, _, h⟩ := bindOk h
  split at h
  · simp at h
  obtain ⟨binding, atBinding, h⟩ := bindOk h
  obtain ⟨stmt, readStmt, h⟩ := bindOk h
  cases stmt <;> try solve | simp at h
  rename_i id ty init
  cases ty <;> try solve | simp at h
  cases init <;> try solve | simp at h
  rename_i value
  obtain ⟨count, readCount, h⟩ := bindOk h
  cases count <;> try solve | simp at h
  rename_i pair
  obtain ⟨active, offset⟩ := pair
  obtain ⟨one, addOne, h⟩ := bindOk h
  obtain ⟨lowerStmt, atLower, h⟩ := bindOk h
  obtain ⟨lower, readLower, h⟩ := bindOk h
  cases lower <;> try solve | simp at h
  rename_i lower
  obtain ⟨two, addTwo, h⟩ := bindOk h
  obtain ⟨upperStmt, atUpper, h⟩ := bindOk h
  obtain ⟨upper, readUpper, h⟩ := bindOk h
  cases upper <;> try solve | simp at h
  rename_i upper
  have vals : active = true ∧ offset = subtract ∧ lower = lo ∧ upper = hi := by
    simpa using h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := vals
  have oneVal : one.val = 1 := by simpa using addVal addOne
  have twoVal : two.val = 2 := by simpa using addVal addTwo
  rw [atBody (show (0#usize).val = 0 by simp) (by decide) atBinding] at readStmt
  rw [atBody oneVal (by decide) atLower] at readLower
  rw [atBody twoVal (by decide) atUpper] at readUpper
  exact ⟨id, value, room, readStmt, countBinding readCount,
    ReaderOutputs.boundSyntax sil a _ id .Ge lower readLower,
    ReaderOutputs.boundSyntax sil a _ id .Le upper readUpper⟩

end PeerBounds
