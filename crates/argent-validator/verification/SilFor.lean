import SilHead

open Aeneas Aeneas.Std Validator Statements ControlRun
open FrameRun (State)

namespace SilHead

variable {S E Ty V T : Type} {d : View S E Ty} {m : Model S E Ty V T}
    {s : S} {rt : State Bytes V} {out : Exit Bytes V}

local notation "Exec" => Run d m.entry (right d m)
local notation "Hit" => Machine.action (right d m) s rt

private theorem operandAt {i j : Usize} {e : E} {v : V} {vs : List V}
    (read : d.operand s i = .ok (some e)) (advance : j.val = i.val + 1)
    (args : Arguments.From d (m.dst s rt) s i (v :: vs)) :
    m.dst s rt e v ∧ Arguments.From d (m.dst s rt) s j vs := by
  cases args with
  | next actual evaluated next rest =>
    cases Option.some.inj (Result.ok_injective (read.symm.trans actual))
    cases UScalar.eq_of_val_eq (next.trans advance.symm)
    exact ⟨evaluated, rest⟩

/-- A successful For statement runs the schedule computed from its three
operands in the incoming state. -/
theorem scheduledAction {body : Slice S} {start stop max : E}
    (cmd : d.command s = .ok (.For body))
    (startAt : d.operand s 0#usize = .ok (some start))
    (stopAt : d.operand s 1#usize = .ok (some stop))
    (maxAt : d.operand s 2#usize = .ok (some max))
    (run : Exec (.statement s) rt out) :
    ∃ lo hi bound ticks, m.dst s rt start lo ∧ m.dst s rt stop hi ∧ m.dst s rt max bound ∧
      m.ops.schedule lo hi bound ticks ∧ Hit (.loop ticks) ∧
      Exec (.loop s body.val ticks) rt out := by
  have action : ∀ {eff}, Hit eff → ∃ lo hi bound ticks, eff = .loop ticks ∧
      m.dst s rt start lo ∧ m.dst s rt stop hi ∧ m.dst s rt max bound ∧
      m.ops.schedule lo hi bound ticks := by
    rintro _ ⟨_, _, _, _, actual, operands, _, act⟩
    cases Result.ok_injective (cmd.symm.trans actual)
    change ActionRun.Act _ _ .For _ _ at act
    cases act with
    | plain prim => cases prim
    | loop schedule =>
      obtain ⟨lo, tail⟩ := operandAt startAt (j := 1#usize) rfl operands
      obtain ⟨hi, last⟩ := operandAt stopAt (j := 2#usize) rfl tail
      obtain ⟨bound, _⟩ := operandAt maxAt (j := 3#usize) rfl last
      exact ⟨_, _, _, _, rfl, lo, hi, bound, schedule⟩
  cases run with
  | «repeat» actual hit loop =>
    cases Result.ok_injective (cmd.symm.trans actual)
    obtain ⟨lo, hi, bound, ticks, eq, first, second, third, schedule⟩ := action hit
    cases eq
    exact ⟨lo, hi, bound, _, first, second, third, schedule, hit, loop⟩
  | child _ hit choice _ =>
    obtain ⟨_, _, _, _, eq, _⟩ := action hit
    cases choice <;> cases eq
  | bind _ hit _ | write hit _ | finish hit =>
    obtain ⟨_, _, _, _, eq, _⟩ := action hit
    cases eq

theorem scheduled {body : Slice S} {start stop max : E}
    (cmd : d.command s = .ok (.For body))
    (startAt : d.operand s 0#usize = .ok (some start))
    (stopAt : d.operand s 1#usize = .ok (some stop))
    (maxAt : d.operand s 2#usize = .ok (some max))
    (run : Exec (.statement s) rt out) :
    ∃ lo hi bound ticks, m.dst s rt start lo ∧ m.dst s rt stop hi ∧ m.dst s rt max bound ∧
      m.ops.schedule lo hi bound ticks ∧ Exec (.loop s body.val ticks) rt out := by
  obtain ⟨_, _, _, _, lo, hi, cap, plan, _, loop⟩ :=
    scheduledAction cmd startAt stopAt maxAt run
  exact ⟨_, _, _, _, lo, hi, cap, plan, loop⟩

/-- The single entry-mode loop binder writes its declared global symbol. -/
theorem loopBinding {binder} {field : Bytes} {v : V} {mid : State Bytes V}
    (entry : m.entry = true)
    (binderAt : d.binder s 0#usize = .ok (some binder))
    (install : FrameRun.TargetInstall d s m.entry 1 [(field, v)] rt mid) :
    mid = { rt with frame := Store.put rt.frame v (.symbol binder.name) } := by
  obtain ⟨keys, values⟩ := install
  rw [entry] at keys values
  have sameKeys : mid.keys = rt.keys := by
    cases keys with
    | next _ _ binderLayout tail =>
      obtain ⟨_, _, eq⟩ := binderLayout
      cases tail with
      | done => exact eq
      | next _ _ _ rest =>
        have := rest.forward
        omega
  have frame : mid.frame = Store.put rt.frame v (.symbol binder.name) := by
    cases values with
    | next i zero current tail =>
      have index : i = 0#usize := UScalar.eq_of_val_eq zero
      subst i
      obtain ⟨_, actual, _, installed⟩ := current
      cases Option.some.inj (Result.ok_injective (binderAt.symm.trans actual))
      cases tail
      exact installed
  cases mid
  cases rt
  simp only at sameKeys frame
  cases sameKeys
  cases frame
  rfl

end SilHead
