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

end Outputs
