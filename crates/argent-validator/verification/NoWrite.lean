import NoWriteSpec
import ReaderProof

open Aeneas Aeneas.Std Aeneas.Std.WP Validator ReaderProof

namespace NoWrite

variable {A S E : Type*} {api : ast.Sil A S E} {a : A} {s : S}
    {key : Option (Slice U8)}

private theorem distinct {written : Slice U8} (read : ast.writes written key = .ok false) :
    key ≠ some written := by
  cases key with
  | none => simp
  | some id =>
    have spec := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 written id
      (fun _ _ => by simp [spec_ok])
    rw [ast.writes] at read
    rw [read] at spec
    exact fun eq => Bool.false_ne_true (((spec_ok _).mp spec).mpr (Option.some.inj eq).symm)

private theorem negatedWrite {written : Slice U8}
    (h : (do let b ← ast.writes written key; Result.ok (!b)) = .ok true) :
    key ≠ some written := by
  obtain ⟨b, compared, h⟩ := bindOk h
  cases b with
  | false => exact distinct compared
  | true => simp at h

private theorem unlessWrite {written : Slice U8} {tail : Result Bool}
    (h : (do let b ← ast.writes written key; if b then .ok false else tail) = .ok true) :
    key ≠ some written ∧ tail = .ok true := by
  obtain ⟨b, compared, h⟩ := bindOk h
  cases b with
  | false => exact ⟨distinct compared, h⟩
  | true => simp at h

private theorem thenOk {test tail : Result Bool}
    (h : (do let b ← test; if b then tail else .ok false) = .ok true) :
    test = .ok true ∧ tail = .ok true := by
  obtain ⟨b, read, h⟩ := bindOk h
  cases b <;> simp_all

private theorem afterIncrement {i next : Usize}
    (h : (i + 1#usize : Result Usize) = .ok next) : next.val = i.val + 1 := by
  have added := UScalar.add_equiv i (1#usize)
  rw [h] at added
  simpa using added.2.1

private theorem scan (stop : Usize) (loop covered : Usize → Prop)
    (step : ∀ i, i < stop → loop i →
      covered i ∧ ∃ next : Usize, next.val = i.val + 1 ∧ loop next)
    (i j : Usize) (started : i ≤ j) (inside : j < stop) (accepted : loop i) :
    covered j := by
  obtain ⟨current, next, advance, rest⟩ := step i (by scalar_tac) accepted
  by_cases same : i = j
  · exact same ▸ current
  · exact scan stop loop covered step next j (by scalar_tac) inside rest
termination_by stop.val - i.val
decreasing_by scalar_tac

private theorem multi {count : Usize}
    (h : ast.reaches_next_loop api a s key count 0#usize = .ok true) :
    Safe api a s key (.MultiAssign count) := by
  intro j inside
  apply scan count (fun i => ast.reaches_next_loop api a s key count i = .ok true)
    (fun i => ∃ written, api.write_name a s i = .ok (some written) ∧ key ≠ some written)
    ?_ 0#usize j (by scalar_tac) inside h
  intro i here accepted
  rw [ast.reaches_next_loop.eq_def, ite_eq_left here] at accepted
  obtain ⟨named, read, accepted⟩ := bindOk accepted
  cases named with
  | none => simp at accepted
  | some written =>
    obtain ⟨clear, accepted⟩ := unlessWrite accepted
    obtain ⟨next, added, accepted⟩ := bindOk accepted
    exact ⟨⟨written, read, clear⟩, next, afterIncrement added, accepted⟩

private theorem bodySafe {body : Slice S}
    (h : ast.body_reaches_next api a body key = .ok true) : Body api a key body := by
  rw [ast.body_reaches_next.eq_def] at h
  intro t mem
  obtain ⟨j, inside, atJ⟩ := List.mem_iff_getElem.mp mem
  let index := Usize.ofNatCore j (Nat.lt_trans inside body.len.hBounds)
  have indexVal : index.val = j := Usize.ofNatCore_val_eq _
  have indexed : body.val[index.val]? = some t := by
    rw [indexVal]
    exact List.getElem?_eq_some_iff.mpr ⟨inside, atJ⟩
  apply scan body.len (fun i => ast.body_reaches_next_loop api a body key i = .ok true)
    (fun i => ∀ x, body.val[i.val]? = some x → ast.reaches_next api a x key = .ok true)
    ?_ 0#usize index (by scalar_tac) (show index.val < body.val.length by rwa [indexVal]) h t indexed
  intro i here accepted
  rw [ast.body_reaches_next_loop.eq_def, ite_eq_left here] at accepted
  obtain ⟨x, read, accepted⟩ := bindOk accepted
  obtain ⟨checked, accepted⟩ := thenOk accepted
  obtain ⟨next, added, accepted⟩ := bindOk accepted
  refine ⟨?_, next, afterIncrement added, accepted⟩
  intro y atI
  cases Option.some.inj ((sliceIndex read).symm.trans atI)
  exact checked

/-- Invert one successful run of the extracted statement checker. -/
theorem step (hit : ast.reaches_next api a s key = .ok true) :
    ∃ cmd, api.stmt a s = .ok cmd ∧ Safe api a s key cmd := by
  rw [ast.reaches_next.eq_def] at hit
  obtain ⟨cmd, read, hit⟩ := bindOk hit
  refine ⟨cmd, read, ?_⟩
  cases cmd with
  | Let _ _ _ | Assign _ => exact negatedWrite hit
  | Tuple _ _ =>
    obtain ⟨left, hit⟩ := unlessWrite hit
    exact ⟨left, negatedWrite hit⟩
  | MultiAssign _ => exact multi hit
  | Block _ => exact bodySafe hit
  | If yes no =>
    obtain ⟨first, other⟩ := thenOk hit
    refine ⟨bodySafe first, ?_⟩
    intro body eq
    cases eq
    exact bodySafe other
  | For _ _ _ _ _ =>
    obtain ⟨clear, body⟩ := unlessWrite hit
    exact ⟨clear, bodySafe body⟩
  | Return => simp at hit
  | Require _ | Call _ _ | Console | RequireAgeDaa | RequireTxDaa | RequireTxTime => trivial

theorem preserves {written : Slice U8} (hit : ast.preserves api a s written = .ok true) :
    ∃ cmd, api.stmt a s = .ok cmd ∧ Safe api a s (some written) cmd :=
  step hit

theorem fallsThrough (hit : ast.falls_through api a s = .ok true) :
    ∃ cmd, api.stmt a s = .ok cmd ∧ Safe api a s none cmd :=
  step hit

end NoWrite
