import SilHead

open Aeneas Aeneas.Std Validator Statements ControlRun
open FrameRun (State)

namespace SilBranch

variable {S E Ty V T : Type} {d : View S E Ty} {m : Model S E Ty V T}
    {s : S} {rt : State Bytes V} {out : Exit Bytes V}

local notation "Exec" => Run d m.entry (right d m)
local notation "Hit" => Machine.action (right d m) s rt

/-- Recover the condition and the execution of the selected child. -/
theorem branch {yes : Slice S} {no : Option (Slice S)} {e : E}
    (cmd : d.command s = .ok (.If yes no))
    (operand : d.operand s 0#usize = .ok (some e))
    (run : Exec (.statement s) rt out) :
    ∃ b : Bool, m.valid s rt ∧ m.dst s rt e (m.ops.flag b) ∧
      Exec (.block (if b then yes.val else (no.map fun t => t.val).getD [])) rt out := by
  have effect : ∀ {eff}, Hit eff → ∃ b, eff = .branch b ∧ m.dst s rt e (m.ops.flag b) := by
    rintro eff ⟨_, _, _, _, seen, args, _, act⟩
    cases Result.ok_injective (cmd.symm.trans seen)
    change ActionRun.Act _ _ .If _ _ at act
    cases act with
    | plain prim => cases prim
    | branch =>
      cases args with
      | next seen value _ _ =>
        cases Option.some.inj (Result.ok_injective (operand.symm.trans seen))
        exact ⟨_, rfl, value⟩
  cases run with
  | child actual hit choice child =>
    cases Result.ok_injective (cmd.symm.trans actual)
    obtain ⟨b, rfl, value⟩ := effect hit
    cases choice with
    | yes => exact ⟨true, hit.1, value, by cases no <;> exact child⟩
    | no => exact ⟨false, hit.1, value, by cases no <;> exact child⟩
  | bind _ hit _ | write hit _ | finish hit | «repeat» _ hit _ =>
    obtain ⟨_, h, _⟩ := effect hit
    cases h

/-- Recover the execution of the nested block. -/
theorem block {body : Slice S} (cmd : d.command s = .ok (.Block body))
    (run : Exec (.statement s) rt out) :
    m.valid s rt ∧ Exec (.block body.val) rt out := by
  have effect : ∀ {eff}, Hit eff → eff = .block := by
    rintro eff ⟨_, _, _, _, seen, _, _, act⟩
    cases Result.ok_injective (cmd.symm.trans seen)
    change ActionRun.Act _ _ .Block _ _ at act
    cases act with
    | plain prim => cases prim
    | block => rfl
  cases run with
  | child actual hit choice child =>
    cases Result.ok_injective (cmd.symm.trans actual)
    have h := effect hit
    cases h
    cases choice
    exact ⟨hit.1, child⟩
  | bind _ hit _ | write hit _ | finish hit | «repeat» _ hit _ =>
    cases effect hit

end SilBranch
