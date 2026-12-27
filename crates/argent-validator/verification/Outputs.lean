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

def allowed (mine : Nat) : Emits → Prop
  | .Exact n => (mine : Int) = n.val

def passes (mine : Nat) : Guard → Prop
  | .Equal true literal => (mine : Int) = literal.val
  | .Equal false _ => True

/-- For any source declaration and projected guard, the Rust checker returns
normally. If it says yes and the transaction passes this guard, its authorized
output count is allowed by the declaration. The two arrows mean “if … and …,
then …”. This says nothing yet about the scripts of those outputs. -/
theorem sound (source : Emits) (guard : Guard) (mine : Nat) :
    enforces source guard ⦃ yes => yes = true → passes mine guard → allowed mine source ⦄ := by
  cases source
  cases guard with
  | Equal active literal =>
    cases active <;> simp [enforces, spec_ok, passes, allowed]
    grind

end Outputs
