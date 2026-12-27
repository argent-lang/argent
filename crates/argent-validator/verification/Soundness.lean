import Validator
import Expressions
import Peers
import Groups
import Delegate
import Frames
import Outputs

open Aeneas Aeneas.Std Aeneas.Std.WP Validator

namespace Rule5

-- Only these operands have a known value in the projection.
def value (total mine : Nat) (bound : Bool) : Count → Option Nat
  | .Covenant => if bound then some total else none
  | .Authorized => some mine
  | .Unknown => none

-- Overapproximation of successful execution. Unknowns impose no constraint.
-- At unsupported control flow we cannot even assume the suffix runs.
def runs (total mine : Nat) : Bool → List Statement → Prop
  | _, [] => True
  | _, .Unsupported :: _ => True
  | b, .Unrelated :: xs => runs total mine b xs
  | _, .BindCovenant active :: xs => runs total mine active xs
  | b, .RequireEq x y :: xs =>
    (match value total mine b x, value total mine b y with
     | some n, some m => n = m
     | _, _ => True) ∧ runs total mine b xs

private theorem scan (body : Slice Statement) (total mine : Nat)
    (xs : List Statement) (i : Usize) (b : Bool) (suffix : body.val.drop i.val = xs) :
    validate_loop body b i ⦃ yes => yes = true → runs total mine b xs → total = mine ⦄ := by
  induction xs generalizing b i with
  | nil =>
    have done : ¬ i < body.len := by
      change ¬ i.val < body.val.length
      simp at suffix
      omega
    rw [validate_loop.eq_1, ite_eq_right done]
    simp [spec_ok]
  | cons stmt xs ih =>
    have hi : i.val < body.val.length := by
      by_contra past
      rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt past)] at suffix
      contradiction
    rw [List.drop_eq_getElem_cons hi] at suffix
    obtain ⟨hs, ht⟩ := List.cons.inj suffix
    rw [validate_loop.eq_1, ite_eq_left (show i < body.len from hi)]
    apply spec_bind (Slice.index_usize_spec body i hi)
    intro s h
    have heq : s = stmt := h.trans hs
    rw [heq]
    have next (known : Bool) :
        (do let j ← i + 1#usize; validate_loop body known j)
          ⦃ yes => yes = true → runs total mine known xs → total = mine ⦄ := by
      have inc : i.val + (1#usize).val ≤ Usize.max := by
        have max : body.val.length ≤ Usize.max := by scalar_tac
        simp
        omega
      apply spec_bind (Usize.add_spec inc)
      intro j hj
      apply ih
      simpa [hj] using ht
    cases stmt with
    | Unsupported => simp [spec_ok]
    | BindCovenant active => exact next active
    | Unrelated => exact next b
    | RequireEq x y =>
      have more := spec_mono (next b) (P₁ := fun yes => yes = true →
        runs total mine b (.RequireEq x y :: xs) → total = mine)
        (fun _ claim accepted execution => claim accepted execution.2)
      cases x <;> cases y <;> cases b <;> first | exact more | (simp [spec_ok, runs, value]; tauto)

-- Aeneas' postcondition notation says the extracted function returns normally
-- and its result satisfies the predicate following the arrow.
theorem sound (body : Slice Statement) (total mine : Nat) :
    validate (.Ordinary true) body
      ⦃ yes => yes = true → runs total mine false body.val → total = mine ⦄ := by
  simp [validate]
  exact scan body total mine body.val (0#usize) false (by simp)

-- Each continuation contributes its authorizing input index once. This is
-- the earlier onlyLeader argument, using Lean's standard list count.
theorem onlyLeader (body : Slice Statement) (owners : List Nat) (leader : Nat) :
    validate (.Ordinary true) body
      ⦃ yes => yes = true → runs owners.length (owners.count leader) false body.val →
        ∀ i, i ≠ leader → owners.count i = 0 ⦄ := by
  apply spec_mono (sound body owners.length (owners.count leader))
  intro _ close accepted execution i different
  have all := List.count_eq_length.mp (close accepted execution).symm
  exact List.count_eq_zero_of_not_mem (fun h => different (all i h).symm)

end Rule5
-- Require all implementations from this run's extracted module.
open Lean in
run_cmd do
  let env ← getEnv
  let some id := env.getModuleIdx? `Validator | throwError "missing extraction"
  for fn in #[`Validator.validate, `Validator.validate_loop, `Validator.expression.equivalent,
      `Validator.peers.ordered,
      `Validator.groups.enforces,
      `Validator.delegate.validate, `Validator.delegate.validate_loop,
      `Validator.frames.separated, `Validator.frames.different, `Validator.frames.different_loop,
      `Validator.frames.first_conflict, `Validator.frames.pairwise_loop, `Validator.frames.conflict_after_loop, `Validator.outputs.enforces, `Validator.outputs.ordered, `Validator.outputs.ordered_at, `Validator.outputs.ordered_at_loop] do
    unless env.getModuleIdxFor? fn == some id && env.hasExposedBody fn do
      throwError m!"Missing generated body for {fn}"
  for decl in #[`Rule5.sound, `Rule5.onlyLeader, `Expressions.sound, `Peers.orderedSound, `Groups.sound, `Delegate.sound, `Frames.sound, `Frames.app, `Outputs.sound, `Outputs.orderedAtSound, `Outputs.orderedSound] do
    let axioms ← collectAxioms decl
    for ax in axioms do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError m!"Unexpected axiom {ax} in {decl}"
    logInfo m!"{decl} checked with axioms {axioms}"
