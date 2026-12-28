import ArgumentsSpec

open Aeneas Aeneas.Std Validator Statements TermRun
open Validator.check.values (Scope)

namespace Arguments

variable {S E Ty V : Type} {d : View S E Ty} {scope after : Scope}
  {src dst : Eval E V} {l r : S} {count : Usize} {args : List V}

private theorem transfer
    (ih : ∀ {i x y}, d.operand l i = .ok (some x) → d.term scope x y → Preserves src dst x y)
    (checked : Operands d scope l r count) {start : Usize}
    (run : From d dst r start args) (bound : start.val ≤ count.val) :
    start.val + args.length = count.val ∧ From d src l start args := by
  obtain ⟨leftEnd, rightEnd, pairs⟩ := checked
  induction run with
  | @stop i endAt =>
    have same : i = count := by
      apply UScalar.eq_of_val_eq
      apply Nat.le_antisymm bound
      apply Nat.le_of_not_gt
      intro earlier
      obtain ⟨_, _, _, right, _⟩ := pairs i earlier
      cases Result.ok_injective (endAt.symm.trans right)
    subst i
    exact ⟨rfl, .stop leftEnd⟩
  | @next e value tail i j read eval step rest recur =>
    have inside : i.val < count.val := by
      apply Nat.lt_of_le_of_ne bound
      intro eq
      cases UScalar.eq_of_val_eq eq
      cases Result.ok_injective (rightEnd.symm.trans read)
    obtain ⟨x, y, left, right, pair⟩ := pairs i inside
    cases Option.some.inj (Result.ok_injective (read.symm.trans right))
    obtain ⟨length, remaining⟩ := recur (by omega)
    exact ⟨by rw [List.length_cons]; omega, .next left (ih left pair value eval) step remaining⟩

/-- The target's first absent operand must be the checked endpoint.
All preceding values occur in the same order in the source. -/
theorem operands
    (ih : ∀ {i x y}, d.operand l i = .ok (some x) → d.term scope x y → Preserves src dst x y)
    (checked : Operands d scope l r count) (run : Read d dst r args) :
    args.length = count.val ∧ Read d src l args := by
  obtain ⟨size, source⟩ := transfer ih checked run (Nat.zero_le _)
  exact ⟨by simpa using size, source⟩

/-- Invert an evaluation of a statement with exactly one operand. -/
theorem unary {e : E} (first : d.operand r 0#usize = .ok (some e))
    (last : d.operand r 1#usize = .ok none) (run : Read d dst r args) :
    ∃ value, args = [value] ∧ dst e value := by
  cases run with
  | stop endAt => cases Result.ok_injective (endAt.symm.trans first)
  | @next x value tail _ j read eval step rest =>
    have one : j = 1#usize := UScalar.eq_of_val_eq step
    subst j
    cases Option.some.inj (Result.ok_injective (first.symm.trans read))
    cases rest with
    | stop => exact ⟨value, rfl, eval⟩
    | next more _ _ _ => cases Result.ok_injective (last.symm.trans more)

/-- A successful unmodified Sil initializer produces exactly the value
to bind at the checked source declaration. -/
theorem nominal {cast32 : V → Option V} {spelling : Bytes}
    (sem : Laws d dst cast32)
    (ih : ∀ {i x y}, d.operand l i = .ok (some x) → d.term scope x y → Preserves src dst x y)
    (left : d.command l = .ok (.Bind spelling 1#usize 1#usize))
    (right : d.command r = .ok (.Let true))
    (checked : NominalCast d l r scope after) (run : Read d dst r args) :
    ∃ out, args = [out] ∧ (∀ i, d.modifier r i = .ok none) ∧
      Bind d src cast32 l out ∧ Declaration d l r 0#usize scope after := by
  obtain ⟨label, site, x, wrapper, head, tag, y, call, nominal, builtin, raw, first,
    observed, kind, nameEq, arity, plain, child, pair, declared⟩ := checked
  obtain ⟨out, singleton, converted⟩ := unary first (sem.endpoint right) run
  obtain ⟨value, evaluated, cast⟩ := sem.target observed kind nameEq arity child
    (sem.positional observed kind child) converted
  cases sem.callee left call
  refine ⟨out, singleton, sem.modifiers right plain, ?_, declared⟩
  refine ⟨spelling, site, value, left, call, nominal, builtin, ?_, cast⟩
  exact From.next (j := 1#usize) raw (ih raw pair value evaluated) rfl (.stop (sem.endpoint left))

end Arguments
