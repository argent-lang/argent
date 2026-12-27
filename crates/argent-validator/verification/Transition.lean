import Delegate
import Groups
import Rule5

open Aeneas Aeneas.Std Aeneas.Std.WP Validator

namespace Transition

private theorem position (g : Group) (i reads : Nat) (code : Slice delegate.Guard)
    (ok : approval g i reads code) : reads = g.first ∧ i ≠ g.first := by
  have h := Delegate.sound ⟨g.first :: g.rest, i, g.owners.filter (· == i), reads⟩ code
  rw [ok.1, spec_ok] at h
  obtain ⟨_, slot, distinct, _⟩ := h rfl ok.2
  have eq : g.first = reads := Option.some.inj slot
  exact ⟨eq.symm, fun e => distinct (eq.symm.trans e.symm)⟩

-- Try every entry of the authenticated actor. A delegate would have to
-- differ from itself. A solo entry has no room for the actual peer.
-- This leaves only the coordinated entry, where Rule 5 applies.
theorem leaderIntegrity (g : Transition.Group) (entry : Transition.Choice)
      (peer reads : Nat) (code : Slice delegate.Guard)
      (member : peer ∈ g.rest)
      (approved : Transition.approval g peer reads code)
      (ran : Transition.atZero g entry) :
      reads = g.first ∧ peer ≠ g.first ∧
      (∃ size guards body, entry = .coordinated size guards body) ∧
      ∀ i, i ≠ g.first → g.owners.count i = 0 := by
  obtain ⟨slot, different⟩ := position g peer reads code approved
  refine ⟨slot, different, ?_⟩
  cases entry with
  | delegate other body =>
    exact False.elim ((position g g.first other body ran).2 rfl)
  | solo guards =>
    obtain ⟨checked, passes⟩ := ran
    have h := Groups.sound .Alone guards 0 (g.rest.length + 1)
    rw [checked, spec_ok] at h
    have one : g.rest.length + 1 = 1 := h rfl passes
    have empty : g.rest = [] := List.length_eq_zero_iff.mp (by omega)
    simp [empty] at member
  | coordinated size guards body =>
    obtain ⟨_, _, checked, run⟩ := ran
    have all := Rule5.onlyLeader body g.owners g.first
    rw [checked, spec_ok] at all
    exact ⟨⟨size, guards, body, rfl⟩, all rfl run⟩

-- A concrete satisfiable instance, including acceptance by the two Rust
-- scans. Transaction inputs 7 and 11 belong to this covenant. Its two
-- continuations both name input 7. This is an example in the projection.
private def approvalCode : Slice delegate.Guard :=
  Slice.from [.BindActiveCovenant, .MinInputs 2#i64, .ActiveDiffersFromSlot 0#i64,
    .BindLeaderSlot 0#i64, .UseLeader, .AuthorizedCount 0#i64] (by scalar_tac)

private def closureCode : Slice rule5.Statement :=
  Slice.from [.BindCovenant true, .RequireEq .Covenant .Authorized] (by scalar_tac)

private theorem inc (x y : Usize) (step : x.val + 1 = y.val) :
    x + 1#usize = Result.ok y := by
  change UScalar.tryMk _ (x.val + (1#usize).val) = Result.ok y
  simp only [UScalar.tryMk, UScalar.tryMkOpt]
  split
  · apply congrArg Result.ok
    scalar_tac
  · rename_i h
    simp [step] at h
    scalar_tac

set_option maxHeartbeats 900000 in
theorem examplePasses :
    let g : Group := ⟨7, [11], [7, 7]⟩
    11 ∈ g.rest ∧ approval g 11 7 approvalCode ∧
      atZero g (.coordinated (some 2#i64) ⟨some 0#i64, some 2#i64⟩ closureCode) := by
  dsimp only
  refine ⟨by simp, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · unfold delegate.validate
    have s0 := inc 0#usize 1#usize (by simp)
    have s1 := inc 1#usize 2#usize (by simp)
    have s2 := inc 2#usize 3#usize (by simp)
    have s3 := inc 3#usize 4#usize (by simp)
    have s4 := inc 4#usize 5#usize (by simp)
    rw [delegate.validate_loop.eq_def]
    simp [approvalCode, Slice.index_usize, s0]
    rw [delegate.validate_loop.eq_def]
    simp [Slice.index_usize, s1]
    split
    case h_2 => rename_i h; exact False.elim (h rfl)
    rw [delegate.validate_loop.eq_def]
    simp [Slice.index_usize, s2]
    split
    case h_2 => rename_i h; exact False.elim (h rfl)
    rw [delegate.validate_loop.eq_def]
    simp [Slice.index_usize, s3]
    split
    case h_2 => rename_i h; exact False.elim (h rfl)
    rw [delegate.validate_loop.eq_def]
    simp [Slice.index_usize, s4]
    rw [delegate.validate_loop.eq_def]
    simp [Slice.index_usize]
    split
    · rfl
    · rename_i h; exact False.elim (h rfl)
  · simp [approvalCode, Delegate.runs, Delegate.different]
  · simp [groups.enforces]
    split
    · simp
    · rename_i h; exact False.elim (h rfl)
  · simp [Groups.passes, Groups.agrees]
  · unfold rule5.validate
    simp
    rw [rule5.validate_loop.eq_def]
    have next : 0#usize + 1#usize = Result.ok 1#usize := inc _ _ (by simp)
    simp [closureCode, Slice.index_usize, next]
    rw [rule5.validate_loop.eq_def]
    simp [Slice.index_usize]
  · simp [closureCode, Rule5.runs, Rule5.value]

end Transition
