import ConstantLookupSpec
import ReaderProof

open Aeneas Aeneas.Std Aeneas.Std.WP Validator ReaderProof

namespace ConstantLookup

variable {A F C Entry Input Output Auth Route S E : Type}
    {api : ast.Program A F C Entry Input Output Auth Route S E}
    {a : A} {contract : C} {key : Slice U8} {width n : Usize} {expected : Option (Slice U8)}

private theorem different {x y : Slice U8}
    (read : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 x y = .ok false) :
    x ≠ y := by
  have h := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 x y
    (fun _ _ => by simp [spec_ok])
  rw [read, spec_ok] at h
  exact fun eq => Bool.false_ne_true (h.mpr eq)

private theorem increment {i j : Usize} (h : (i + 1#usize : Result Usize) = .ok j) :
    j.val = i.val + 1 := by
  have spec := UScalar.add_equiv i 1#usize
  rw [h] at spec
  exact spec.2.1

local notation "scan" => check.prelude.constant_loop api a contract key (some width)
local notation "readAt" => api.constant a contract

/-- Once a match has been seen, no later match is possible. Otherwise
the remaining interval must contain the unique match. -/
private theorem suffix (i : Usize) (seen : Bool)
    (size : api.constants_len a contract = .ok n)
    (ok : scan expected seen i = .ok true) :
    if seen then
      ∀ j ty value, i ≤ j → j < n → readAt j ≠ .ok (some (key, ty, value))
    else
      ∃ j ty value, i ≤ j ∧ j < n ∧ readAt j = .ok (some (key, ty, value)) ∧
        ∀ k t v, i ≤ k → k < n → readAt k = .ok (some (key, t, v)) → k = j := by
  rw [check.prelude.constant_loop.eq_def, size, bind_ok] at ok
  split at ok
  · rename_i live
    obtain ⟨_ | ⟨label, ty, value⟩, read, ok⟩ := bindOk ok <;> try solve | simp at ok
    obtain ⟨same, compared, ok⟩ := bindOk ok
    cases same
    · have miss : ∀ t v, readAt i ≠ .ok (some (key, t, v)) := by
        intro t v found
        exact different compared (Prod.mk.inj (Option.some.inj (Result.ok_injective
          (read.symm.trans found)))).1
      obtain ⟨j, add, rest⟩ := bindOk ok
      have advance := increment add
      have later := suffix j seen size rest
      cases seen <;> simp only [Bool.false_eq_true, ite_false, ite_true] at later ⊢
      · obtain ⟨pos, t, v, after, bound, decl, unique⟩ := later
        refine ⟨pos, t, v, by scalar_tac, bound, decl, ?_⟩
        intro k u x lower upper hit
        by_cases eq : i = k
        · subst k; exact (miss u x hit).elim
        exact unique k u x (by scalar_tac) upper hit
      · intro k t v lower upper hit
        by_cases eq : i = k
        · subst k; exact miss t v hit
        exact later k t v (by scalar_tac) upper hit
    · have eq := byteEq _ _ compared
      rw [eq] at read
      cases seen <;> simp only [ite_true, Bool.false_eq_true, ite_false] at ok
      case true => simp at ok
      obtain ⟨valid, _, ok⟩ := bindOk ok
      cases valid
      · simp at ok
      simp only [ite_true] at ok
      obtain ⟨_ | literal, _, ok⟩ := bindOk ok <;> try solve | simp at ok
      dsimp only at ok
      split at ok
      · simp at ok
      have more : ∃ j, (i + 1#usize : Result Usize) = .ok j ∧ scan expected true j = .ok true := by
        cases expected
        · exact bindOk ok
        · obtain ⟨mismatch, _, ok⟩ := bindOk ok
          cases mismatch <;> try solve | simp at ok
          exact bindOk ok
      obtain ⟨j, add, rest⟩ := more
      have advance := increment add
      have later := suffix j true size rest
      simp only [ite_true] at later
      simp only [Bool.false_eq_true, ite_false]
      refine ⟨i, ty, value, le_rfl, live, read, ?_⟩
      intro k t v lower upper hit
      by_contra ne
      exact later k t v (by scalar_tac) upper hit
  · cases seen
    · simp [core.option.Option.is_some] at ok
    · simp only [ite_true]
      intro j _ _ lower upper
      scalar_tac
termination_by n.val - i.val
decreasing_by all_goals scalar_tac

theorem sound : Sound := by
  intro A F C Entry Input Output Auth Route S E api a contract key width expected ok
  have start : check.prelude.constant_loop api a contract key (some width) expected false 0#usize =
      .ok true := ok
  have first := start
  rw [check.prelude.constant_loop.eq_def] at first
  obtain ⟨n, size, _⟩ := bindOk first
  have found := suffix 0#usize false size start
  simp only [Bool.false_eq_true, ite_false] at found
  obtain ⟨j, ty, value, _, inside, read, unique⟩ := found
  exact ⟨ty, value, n, j, size, inside, read, fun k t v upper => unique k t v (by scalar_tac) upper⟩

end ConstantLookup
