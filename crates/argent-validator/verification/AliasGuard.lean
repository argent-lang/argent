import AliasGuardSpec
import ReaderProof

open Aeneas Aeneas.Std Validator ReaderProof
open check.prelude (no_other_write no_other_write_loop preserves_value)

namespace AliasGuard

variable {A S E : Type} {api : ast.Sil A S E} {a : A} {label : Slice U8}

private theorem bothTrue {test more : Result Bool}
    (ran : (do let b ← test; if b then more else .ok false) = .ok true) :
    test = .ok true ∧ more = .ok true := by
  obtain ⟨b, seen, rest⟩ := bindOk ran
  cases b <;> simp_all

private theorem increment {i next : Usize} (add : i + 1#usize = Result.ok next) :
    next.val = i.val + 1 := by
  have step := UScalar.add_equiv i 1#usize
  rw [add] at step
  simpa using step.2.1

private theorem scanned {body : Slice S} {atPos start : Usize}
    (accepted : no_other_write_loop api a body atPos label start = .ok true)
    (j : Nat) (s : S) (later : start.val ≤ j) (indexed : body.val[j]? = some s)
    (other : j ≠ atPos.val) : preserves_value api a s label = .ok true := by
  have jInside := (List.getElem?_eq_some_iff.mp indexed).1
  have live : start < body.len := by scalar_tac
  rw [no_other_write_loop.eq_def, ite_eq_left live] at accepted
  by_cases atMark : start = atPos
  · rw [ite_eq_right (show ¬ (start != atPos) = true by simp [atMark])] at accepted
    obtain ⟨next, add, tail⟩ := bindOk accepted
    have nextVal := increment add
    have mark := congrArg UScalar.val atMark
    exact scanned tail j s (by omega) indexed other
  · rw [ite_eq_left (show (start != atPos) = true by simp [atMark])] at accepted
    obtain ⟨node, read, rest⟩ := bindOk accepted
    obtain ⟨here, more⟩ := bothTrue rest
    by_cases same : j = start.val
    · subst j
      cases Option.some.inj ((sliceIndex read).symm.trans indexed)
      exact here
    · obtain ⟨next, add, tail⟩ := bindOk more
      have nextVal := increment add
      exact scanned tail j s (by omega) indexed other
termination_by body.val.length - start.val
decreasing_by all_goals omega

private def Tail (api : ast.Sil A S E) (a : A) (label : Slice U8) (body : Slice S) (i : Nat) : Prop :=
  ∀ j s, i ≤ j → body.val[j]? = some s → preserves_value api a s label = .ok true

private theorem whole {body : Slice S}
    (accepted : no_other_write api a body body.len label = .ok true) :
    Tail api a label body 0 := by
  intro j s later indexed
  exact scanned (start := 0#usize) (by simpa only [check.prelude.no_other_write.eq_def] using accepted) j s later indexed
    (by have := (List.getElem?_eq_some_iff.mp indexed).1; simpa using this.ne)

private theorem writesFalse {ident : Slice U8}
    (read : core.cmp.impls.PartialEqShared.ne
      (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) ident label = .ok true) :
    ast.writes ident (some label) = .ok false := by
  rw [ast.writes]
  change (do
    let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 ident label
    Result.ok (!b)) = .ok true at read
  obtain ⟨b, compared, result⟩ := bindOk read
  cases b
  · exact compared
  · simp at result

open Lean.Order Aeneas.Data.Coinductive in
unseal Result in
private theorem returnedMember {approximations : Result Bool → Prop}
    {ordered : chain approximations} (returned : CCPO.csup ordered = .ok true) :
    approximations (.ok true) :=
  ITree.csup_ret_mem ordered returned

/-- Combine the two successful scans by induction on the fallthrough
computation. This accounts for nested bodies through the actual readers. -/
private theorem combine :
    ∀ s, ast.reaches_next api a s none = .ok true → preserves_value api a s label = .ok true →
      ast.reaches_next api a s (some label) = .ok true := by
  apply ast.reaches_next.fixpoint_induct api a none
    (motive_1 := fun f => ∀ s, f s = .ok true → preserves_value api a s label = .ok true →
      ast.reaches_next api a s (some label) = .ok true)
    (motive_2 := fun f => ∀ body, f body = .ok true → Tail api a label body 0 →
      ast.body_reaches_next api a body (some label) = .ok true)
    (motive_3 := fun f => ∀ body i, f body i = .ok true → Tail api a label body i.val →
      ast.body_reaches_next_loop api a body (some label) i = .ok true)
  case adm_1 | adm_2 =>
    intro approximations ordered all node checked safe
    simp only [← Lean.Order.fun_csup_eq, Lean.Order.fun_csup] at checked
    obtain ⟨f, approved, call⟩ := returnedMember checked
    exact all f approved node call safe
  case adm_3 =>
    intro approximations ordered all body i checked safe
    simp only [← Lean.Order.fun_csup_eq, Lean.Order.fun_csup] at checked
    obtain ⟨_, member, call⟩ := returnedMember checked
    obtain ⟨f, approved, rfl⟩ := member
    exact all f approved body i call safe
  case h_1 =>
    intro recurse ih s checked safe
    obtain ⟨node, read, checked⟩ := bindOk checked
    rw [check.prelude.preserves_value.eq_def, read, bind_ok] at safe
    cases node <;> try exact safe
    case Block body =>
      rw [ast.reaches_next.eq_def, read, bind_ok]
      exact ih body checked (whole safe)
    case If yes no =>
      obtain ⟨onYes, onNo⟩ := bothTrue checked
      rw [ast.reaches_next.eq_def, read, bind_ok]
      cases no with
      | none => simp [ih yes onYes (whole safe), bind_ok]
      | some no =>
        obtain ⟨first, second⟩ := bothTrue safe
        simp [ih yes onYes (whole first), ih no onNo (whole second), bind_ok]
    case For ident _ _ _ body =>
      have bodyFalls : recurse body = .ok true := by simpa [ast.writes, bind_ok] using checked
      obtain ⟨different, safeBody⟩ := bothTrue safe
      rw [ast.reaches_next.eq_def, read, bind_ok]
      simp [writesFalse different, ih body bodyFalls (whole safeBody), bind_ok]
    case Return => simp at checked
  case h_2 =>
    intro loop ih body checked safe
    rw [ast.body_reaches_next.eq_def]
    exact ih body 0#usize checked safe
  case h_3 =>
    intro stmt loop first rest body i checked safe
    rw [ast.body_reaches_next_loop.eq_def]
    dsimp only at checked ⊢
    split at checked
    · rename_i live
      rw [ite_eq_left live]
      obtain ⟨node, read, checked⟩ := bindOk checked
      obtain ⟨head, later⟩ := bothTrue checked
      obtain ⟨next, advanced, resumed⟩ := bindOk later
      have nextVal := increment advanced
      have here := first node head (safe i.val node le_rfl (sliceIndex read))
      have tail := rest body next resumed (fun j s after atJ => safe j s (by omega) atJ)
      simp [read, here, advanced, tail, bind_ok]
    · rename_i past
      rw [ite_eq_right past]

theorem sound : Sound := by
  intro A S E api a body atPos label accepted i s indexed other falls
  exact combine s falls
    (scanned (start := 0#usize) (by simpa only [check.prelude.no_other_write.eq_def] using accepted)
      i s (Nat.zero_le _) indexed other)

end AliasGuard
