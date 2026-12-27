import Validator

open Aeneas Aeneas.Std Aeneas.Std.WP Validator.frames

namespace Frames

/-- A script matches an actor if its complete length agrees and every byte
outside the state span agrees. No assumption about the bytes *inside* the
span is needed here. This includes every correctly initialized actor state.

Read `∀ j` as "for every byte position j" and `∨` as "or". A position before
the state is in the prefix. A position at or beyond the end is in the suffix.
The question mark makes indexing total, returning none beyond the list. -/
def Fits (actor : Frame) (script : List U8) : Prop :=
  script.length = actor.bytecode.val.length ∧
  ∀ j : Nat, j < actor.state_start.val ∨ actor.state_end.val ≤ j →
    script[j]? = actor.bytecode.val[j]?

/-- No single redeem script fits both actors. -/
def Disjoint (a b : Frame) : Prop :=
  ∀ script, Fits a script → Fits b script → False

-- Each successful scan reports a witness byte. The induction measure is
-- the number of remaining indices. This also proves every Rust read and
-- increment in the loop is within bounds.
private theorem scan (a b : Slice U8) (stop : Usize)
    (ha : stop.val ≤ a.val.length) (hb : stop.val ≤ b.val.length)
    (i : Usize) (n : Nat) (remaining : stop.val - i.val = n) :
    different_loop a b i stop ⦃ yes => yes = true →
      ∃ j : Nat, i.val ≤ j ∧ j < stop.val ∧ a.val[j]? ≠ b.val[j]? ⦄ := by
  induction n generalizing i with
  | zero =>
    have done : ¬ i < stop := by
      change ¬ i.val < stop.val
      omega
    rw [different_loop.eq_1, ite_eq_right done]
    simp [spec_ok]
  | succ n ih =>
    have hi : i.val < stop.val := by omega
    rw [different_loop.eq_1, ite_eq_left (show i < stop from hi)]
    have ia : i.val < a.val.length := by omega
    have ib : i.val < b.val.length := by omega
    apply spec_bind (Slice.index_usize_spec a i ia)
    intro x hx
    apply spec_bind (Slice.index_usize_spec b i ib)
    intro y hy
    split
    · rename_i neq
      rw [spec_ok]
      intro _
      refine ⟨i.val, le_rfl, hi, ?_⟩
      simp only [List.getElem?_eq_getElem ia, List.getElem?_eq_getElem ib, ne_eq, Option.some.injEq]
      simpa [hx, hy] using neq
    · have inc : i.val + (1#usize).val ≤ Usize.max := by
        have max : stop.val ≤ Usize.max := by scalar_tac
        simp
        omega
      apply spec_bind (Usize.add_spec inc)
      intro next hn
      simp at hn
      apply spec_mono (ih next (by omega))
      intro _ witness yes
      obtain ⟨j, hj, hstop, diff⟩ := witness yes
      exact ⟨j, by omega, hstop, diff⟩

/-- The executable Rust check returns normally. A true answer rules out a
shared complete script. A false answer can be a conservative rejection.

Read the brackets as "on return, the result named yes satisfies ...".
The arrow points from acceptance to the property it guarantees. -/
theorem sound (a b : Frame) :
    separated a b ⦃ yes => yes = true → Disjoint a b ⦄ := by
  simp [separated, lift]
  split
  case isFalse unequal =>
    rw [spec_ok]
    exact fun _ _ ha hb => unequal (ha.1.symm.trans hb.1)
  rename_i sameLength
  split
  · simp [spec_ok]
  rename_i valid
  let p := core.cmp.impls.OrdUsize.min a.state_start b.state_start
  let q := core.cmp.impls.OrdUsize.max a.state_end b.state_end
  have hp : p.val = min a.state_start.val b.state_start.val := by simp [p]
  have hq : q.val = max a.state_end.val b.state_end.val := by simp [q]
  apply spec_bind (scan a.bytecode b.bytecode p (by omega) (by omega) 0#usize _ rfl)
  intro found prefixDiff
  cases found
  · apply spec_mono (scan a.bytecode b.bytecode a.bytecode.len le_rfl
      (by simpa using sameLength.le) q _ rfl)
    intro _ suffixDiff yes script ha hb
    obtain ⟨j, hj, _, differs⟩ := suffixDiff yes
    exact differs ((ha.2 j (.inr (by omega))).symm.trans (hb.2 j (.inr (by omega))))
  · rw [ite_eq_left rfl, spec_ok]
    intro _ script ha hb
    obtain ⟨j, _, hj, differs⟩ := prefixDiff rfl
    exact differs ((ha.2 j (.inl (by omega))).symm.trans (hb.2 j (.inl (by omega))))

end Frames
