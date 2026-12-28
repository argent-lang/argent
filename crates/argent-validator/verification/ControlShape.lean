import StatementsSpec

open Aeneas Aeneas.Std Validator
open Validator.check.functions (Command)
open Validator.check.values (Scope)
open Statements (View Walk Head Declarations shape)

namespace ControlShape

variable {S E Ty : Type} {d : View S E Ty} {before after : Scope}
variable {s t : S} {l r : Command S}

theorem blockUsed {ls rs : List S} (walk : Walk d (.block ls rs) before after) :
    after.used.val = before.used.val := by
  cases walk
  rfl

/-- Each child block restores the active prefix before the next child starts. -/
theorem childrenUsed {ls rs : List (List S)} (walk : Walk d (.children ls rs) before after) :
    after.used.val = before.used.val := by
  induction ls generalizing rs before with
  | nil => cases walk; rfl
  | cons _ _ ih =>
    cases walk with
    | children first rest => exact (ih rest).trans (blockUsed first)

/-- The nominal binding call becomes a let with the same single declaration. -/
theorem headBinders (check : Head d s t l r before after) :
    (shape l).2.2.val = (shape r).2.2.val ∧ Declarations d s t 0 (shape l).2.2.val before after := by
  cases check with
  | ordinary same _ _ _ _ _ checked => exact ⟨by rw [same], checked⟩
  | nominal cast =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, decl⟩ := cast
    exact ⟨rfl, .next 0#usize decl .done⟩

private theorem span {start stop : Nat} (ds : Declarations d s t start stop before after) :
    start ≤ stop ∧ (start = stop → after = before) := by
  induction ds with
  | done => exact ⟨le_rfl, fun _ => rfl⟩
  | next _ _ _ ih => exact ⟨by omega, by intro eq; omega⟩

theorem noBinders (check : Head d s t l r before after) (none : (shape r).2.2.val = 0) :
    after = before := by
  obtain ⟨count, ds⟩ := headBinders check
  exact (span ds).2 (count.trans none).symm

private theorem isFor (cmd : Command S) : (∃ b, cmd = .For b) ↔ (shape cmd).1 = .For := by
  cases cmd <;> simp [shape]

theorem forHead (check : Head d s t l r before after) :
    (∃ b, l = .For b) ↔ (∃ b, r = .For b) := by
  rw [isFor, isFor]
  cases check with
  | ordinary same _ _ _ _ _ _ => rw [same]
  | nominal _ => simp [shape]

theorem headWrites (check : Head d s t l r before after) (kind : (shape r).1 = .Assign) :
    Statements.Writes d before s t := by
  cases check with
  | ordinary _ _ _ _ writes _ _ => exact writes
  | nominal _ => cases kind

end ControlShape
