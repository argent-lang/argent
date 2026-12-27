import Semantics

open Aeneas Aeneas.Std Aeneas.Std.WP Validator.groups

namespace Groups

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
