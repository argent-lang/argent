import Validator

open Aeneas Aeneas.Std Aeneas.Std.WP Validator.outputs

namespace Outputs

/-!
## Rule 4, authorized output count

`mine` counts continuations authorized by the executing input. It excludes
genesis outputs and other inputs' continuations, even in the same covenant.

Read `allowed mine source` as the source-level promise about this count.
Read `passes mine guard` as what successful execution of one Sil guard tells
us. The adapter supplies only unconditional, top-level guards. A count with
another operand tells us nothing about our own outputs, hence `True`.

`Nat` means nonnegative integer. `.val` views a Rust integer as a mathematical
integer, so a malformed negative literal cannot wrap into a valid count.
-/

-- A single range can sit between any number of singleton handles. The symbol
-- ∃ means “there exists”. There must be a nonnegative length n in the declared
-- inclusive interval with exactly n outputs left after the singletons.
def allowed (mine : Nat) : Emits → Prop
  | .Exact n => (mine : Int) = n.val
  | .Range fixed lo hi =>
    0 ≤ fixed.val ∧ 0 ≤ lo.val ∧
    ∃ n : Nat, lo.val ≤ n ∧ (n : Int) ≤ hi.val ∧ (mine : Int) = fixed.val + n

def passes (mine : Nat) : Guard → Prop
  | .Equal true literal => (mine : Int) = literal.val
  | .Bounded true subtract lo hi =>
    -- Sil defines a local count and immediately checks it against both bounds.
    let localCount := (mine : Int) - subtract.val
    lo.val ≤ localCount ∧ localCount ≤ hi.val
  | _ => True

/-- For any source declaration and projected guard, the Rust checker returns
normally. If it says yes and the transaction passes this guard, its authorized
output count is allowed by the declaration. The two arrows mean “if … and …,
then …”. This says nothing yet about the scripts of those outputs. -/
theorem sound (source : Emits) (guard : Guard) (mine : Nat) :
    enforces source guard ⦃ yes => yes = true → passes mine guard → allowed mine source ⦄ := by
  cases source <;> cases guard <;> simp [enforces, spec_ok]
  case Exact.Equal n active literal =>
    cases active <;> simp [spec_ok, passes, allowed]
    grind
  case Range.Bounded fixed lo hi active subtract lower upper =>
    cases active
    · simp [spec_ok]
    split_ifs <;> simp_all [spec_ok, passes, allowed]
    intro accepted lowerBound upperBound
    refine ⟨((mine : Int) - fixed.val).toNat, ?_⟩
    omega

/-!
## Exact output slots

For fixed-size entries the adapter supplies one binding per emitted handle,
in declaration order. The ordinal is local to this input's authorization list,
not an index in the transaction's global output array.

`xs[j]` reads a slot at position j. The preceding hypothesis `j < xs.length`
makes that read well defined. This requires every ordinal exactly once, in
order, and every lookup to use the active input. It does not yet prove that
the entry passes these locals to the right successor checks.
-/

def covers (expected : Nat) (xs : List Slot) : Prop :=
  xs.length = expected ∧
  ∀ (j : Nat) (_ : j < xs.length), xs[j].active = true ∧ xs[j].ordinal.val = j

-- Starting at i, a successful scan validates each remaining position j.
private theorem scan (leader : Bool) (slots : Slice Slot) (i : Usize) :
    ordered_at_loop slots leader i ⦃ yes => yes = true →
      ∀ (j : Nat), i.val ≤ j → ∀ (_ : j < slots.val.length),
        slots.val[j].active = true ∧ slots.val[j].ordinal.val = j + (if leader then 1 else 0) ⦄ := by
  generalize hp : slots.val.length - i.val = k
  induction k generalizing i with
  | zero =>
    have done : ¬ i < slots.len := by
      change ¬i.val < slots.val.length
      omega
    rw [ordered_at_loop.eq_1, ite_eq_right done]
    simp only [spec_ok]
    intro _ j lower upper
    omega
  | succ k ih =>
    have hi : i.val < slots.val.length := by omega
    rw [ordered_at_loop.eq_1, ite_eq_left (show i < slots.len from hi)]
    apply spec_bind (Slice.index_usize_spec slots i hi)
    intro s hs
    have inc : i.val + (1#usize).val ≤ Usize.max := by
      have max : slots.val.length ≤ Usize.max := by scalar_tac
      simp
      omega
    apply spec_bind (Usize.add_spec inc)
    intro next hnext
    have choose : (if leader then Result.ok next else Result.ok i)
        ⦃ chosen => chosen.val = i.val + (if leader then 1 else 0) ⦄ := by
      cases leader <;> simp [spec_ok, hnext]
    apply spec_bind choose
    intro chosen hchosen
    split
    · split
      · simp [spec_ok]
      · rename_i active neq
        have ord : s.ordinal.val = chosen.val := by simpa using neq
        apply spec_mono (ih next (by simp at hnext; omega))
        intro _ tail accepted j lower upper
        by_cases h : j = i.val
        · subst j
          rw [← hs, active, ord, hchosen]
          simp
        · exact tail accepted j (by simp at hnext; omega) upper
    · simp [spec_ok]

-- Inputs reserve slot zero for the leader. Output slots start at zero.
theorem orderedAtSound (expected : Usize) (slots : Slice Slot) (leader : Bool) :
    ordered_at expected slots leader ⦃ yes => yes = true →
      slots.val.length = expected.val ∧
      ∀ (j : Nat) (_ : j < slots.val.length), slots.val[j].active = true ∧
        slots.val[j].ordinal.val = j + (if leader then 1 else 0) ⦄ := by
  simp only [ordered_at]
  split
  · simp [spec_ok]
  · rename_i h
    have same : slots.val.length = expected.val := by simpa using h
    apply spec_mono (scan leader slots (0#usize))
    intro _ remaining accepted
    exact ⟨same, fun j hj => remaining accepted j (Nat.zero_le j) hj⟩

/-- An accepted list covers the complete set of declared output slots. -/
theorem orderedSound (expected : Usize) (slots : Slice Slot) :
    ordered expected slots ⦃ yes => yes = true → covers expected.val slots.val ⦄ := by
  simpa [ordered, covers] using orderedAtSound expected slots false

end Outputs
