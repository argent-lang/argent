import TerminalGateSpec
import ReaderProof

open Aeneas Aeneas.Std Validator ReaderProof

namespace TerminalGate

variable {Q S E X R : Type} {api : check.body.Source Q S E X R} {q : Q}

private theorem increment {i next : Usize} (h : (i + 1#usize : Result Usize) = .ok next) :
    next.val = i.val + 1 := by
  have added := UScalar.add_equiv i 1#usize
  rw [h] at added
  exact added.2.1

/-- Indexing at len−1 identifies precisely the last statement. -/
private theorem lastStep {xs : Slice X} {i : Usize} {x : X}
    (last : (xs.len - 1#usize : Result Usize) = .ok i)
    (read : Slice.index_usize xs i = .ok x) : ∃ prior, xs.val = prior ++ [x] := by
  have sub := UScalar.sub_equiv xs.len 1#usize
  rw [last] at sub
  have size : i.val + 1 = xs.val.length := sub.2.1.symm
  obtain ⟨inside, item⟩ := List.getElem?_eq_some_iff.mp (sliceIndex read)
  refine ⟨xs.val.take i.val, ?_⟩
  conv_lhs => rw [← List.take_append_drop i.val xs.val]
  rw [List.drop_eq_getElem_cons inside, item, size, List.drop_length]

private theorem routeFound {count : Nat} {output : Usize} {routes : Slice R} {i : Usize}
    (hit : check.body.has_route_loop api q output routes i = .ok true) :
    ∃ r ∈ routes.val, group api q count r = output.val := by
  rw [check.body.has_route_loop.eq_def] at hit
  dsimp only at hit
  split at hit
  · obtain ⟨route, atRoute, hit⟩ := bindOk hit
    obtain ⟨result, found, hit⟩ := bindOk hit
    cases result with
    | none =>
      obtain ⟨j, more, hit⟩ := bindOk hit
      exact routeFound hit
    | some ordinal =>
      by_cases same : ordinal = output
      · subst ordinal
        exact ⟨route, List.mem_of_getElem? (sliceIndex atRoute), by simp [group, found]⟩
      · simp only [same, ↓reduceIte] at hit
        obtain ⟨j, more, hit⟩ := bindOk hit
        exact routeFound hit
  · simp at hit
termination_by routes.val.length - i.val
decreasing_by
  all_goals
    have inside := (List.getElem?_eq_some_iff.mp (sliceIndex atRoute)).choose
    rw [increment more]
    omega

open Lean.Order Aeneas.Data.Coinductive in
unseal Result in
private theorem returnedMember {approximations : Result Bool → Prop}
    {ordered : chain approximations} (returned : CCPO.csup ordered = .ok true) :
    approximations (.ok true) :=
  ITree.csup_ret_mem ordered returned

/-- The source reader is abstract. Induction over the successful
recursive computation follows its actual reads, including both arms
of a conditional even when a particular transaction takes only one. -/
private theorem endsAt (count : Nat) (output : Usize) :
    ∀ x, check.body.ends api q output x = .ok true →
      Terminal.Ends api q (group api q count) output.val x := by
  apply check.body.ends.fixpoint_induct api q output (motive := fun f =>
    ∀ x, f x = .ok true → Terminal.Ends api q (group api q count) output.val x)
  · intro approximations ordered all x returned
    simp only [← Lean.Order.fun_csup_eq, Lean.Order.fun_csup] at returned
    obtain ⟨f, approved, call⟩ := returnedMember returned
    exact all f approved x call
  · intro recur ih x hit
    obtain ⟨view, read, hit⟩ := bindOk hit
    cases view <;> try solve | simp at hit
    case Become routes =>
      unfold check.body.has_route at hit
      obtain ⟨r, mem, resolved⟩ := routeFound (count := count) hit
      exact .leaf read mem resolved
    case Block children =>
      obtain ⟨empty, _, hit⟩ := bindOk hit
      cases empty <;> simp at hit
      obtain ⟨index, prev, hit⟩ := bindOk hit
      obtain ⟨last, atLast, nested⟩ := bindOk hit
      obtain ⟨prior, tail⟩ := lastStep prev atLast
      exact .block read tail (ih _ nested)
    case If test yes no =>
      cases no <;> try solve | simp at hit
      obtain ⟨passes, left, right⟩ := bindOk hit
      cases passes <;> simp at right
      exact .branch read (ih _ left) (ih _ right)

private theorem namedFrom {count j : Usize} {node : X}
    (checked : check.body.named_loop api q count node j = .ok true) :
    ∀ g, j.val ≤ g → g < count.val →
      Terminal.Ends api q (group api q count.val) g node := by
  intro g lower upper
  rw [check.body.named_loop.eq_def, ite_eq_left (show j < count from Nat.lt_of_le_of_lt lower upper)] at checked
  obtain ⟨passes, accepted, checked⟩ := bindOk checked
  cases passes <;> simp at checked
  by_cases same : g = j.val
  · exact same.symm ▸ endsAt count.val j node accepted
  obtain ⟨next, step, tail⟩ := bindOk checked
  exact namedFrom tail g (by rw [increment step]; omega) upper
termination_by count.val - j.val
decreasing_by rw [increment step]; omega

theorem sound : Sound := by
  intro Q S E X R O api q outputs count xs accepted g inside
  unfold check.body.terminal check.body.named at accepted
  have nonzero : count ≠ 0#usize := by intro eq; subst count; simp at inside
  rw [ite_eq_right nonzero] at accepted
  obtain ⟨empty, _, accepted⟩ := bindOk accepted
  cases empty <;> simp at accepted
  obtain ⟨_, prev, accepted⟩ := bindOk accepted
  obtain ⟨node, read, checked⟩ := bindOk accepted
  obtain ⟨prior, tail⟩ := lastStep prev read
  exact ⟨prior, node, tail, namedFrom checked g (by simp) inside⟩

end TerminalGate
