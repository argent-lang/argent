import Validator

open Aeneas Aeneas.Std Aeneas.Std.WP Validator.groups

namespace Groups

/-! ## Positions of ordinary entries in the active covenant's input list

Imagine numbering only the inputs of this covenant, starting at zero.
`position` is the active input's number in that list. `size` includes the active
input itself. The consensus list contains each input index once, so knowing that
the active input equals the input at slot k tells us its position is k.

An `Option I64` is either `none` (no constraint) or `some n` (a Rust integer).
`agrees` compares that integer's mathematical value with a natural number.
-/

def agrees (n : Nat) : Option I64 → Prop
  | none => True
  | some i => i.val = n

/-- Conditions that a successful execution of the observed guards establishes. -/
def passes (position size : Nat) (g : Guards) : Prop :=
  agrees position g.slot ∧ agrees size g.count

/-- The source-language requirement. Even an empty range declares coordination.
A batchable entry needs slot zero only if this actor has a delegate and this
entry could authorize no outputs. A non-consuming leader must spend alone.
For a ranged group, this property checks position only. -/
def allowed (position size : Nat) : Inputs → Prop
  | .Batchable delegates zero => (delegates = true ∧ zero = true) → position = 0
  | .Alone => size = 1
  | .Coordinated expected => position = 0 ∧ agrees size expected

/-- Read the braces as a promise about the Rust return value. Whenever it is
true, successful execution implies the corresponding source requirement. -/
theorem sound (src : Inputs) (g : Guards) (position size : Nat) :
    enforces src g ⦃ yes => yes = true → passes position size g → allowed position size src ⦄ := by
  rcases g with ⟨slot, count⟩
  cases slot <;> simp [enforces, passes, agrees]
  case' some => split <;> simp
  all_goals
    cases src with
    | Batchable d z =>
      cases d <;> cases z <;> first
        | solve | simp [allowed, spec_ok]
        | simp [allowed, spec_ok]
          intro h _
          change (0 : Int) = position at h
          omega
    | Alone =>
      cases count <;> simp [spec_ok, allowed]
      split <;> simp [spec_ok]
      intros
      rename_i h
      change (1 : Int) = size at h
      omega
    | Coordinated expected =>
      cases expected <;> cases count <;> simp [spec_ok, allowed, agrees]
      all_goals try split <;> simp_all [spec_ok]
      all_goals
        intro h
        change (0 : Int) = position at h
        omega
end Groups
