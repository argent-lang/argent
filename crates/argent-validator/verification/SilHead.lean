import ControlContextSpec
import LayoutRun

open Aeneas Aeneas.Std Validator Statements ControlRun
open check.functions (Command)
open ActionRun (Effect)
open FrameRun (State)

namespace SilHead

variable {S E Ty V T : Type} {d : View S E Ty} {m : Model S E Ty V T}
    {s : S} {rt : State Bytes V} {out : Exit Bytes V} {cmd : Command S} {x : E}

local notation "Exec" => Run d m.entry (right d m)
local notation "Hit" => Machine.action (right d m) s rt

/-- Eliminate the other execution rules by determining the effect of
the head before reasoning about the resulting stack. -/
private theorem bindOnly (read : d.command s = .ok cmd) (P : List (DeclareRun.Arg V) → Prop)
    (shapeOf : ∀ {eff}, Hit eff → ∃ args, eff = .bind args ∧ P args)
    (run : Exec (.statement s) rt out) :
    ∃ args next, P args ∧ out = .next next ∧
      FrameRun.TargetInstall d s m.entry (shape cmd).2.2.val args rt next := by
  cases run with
  | bind actual hit store =>
    cases Result.ok_injective (read.symm.trans actual)
    obtain ⟨_, h, p⟩ := shapeOf hit
    cases h
    exact ⟨_, _, p, rfl, store⟩
  | child _ hit choice _ =>
    obtain ⟨_, h, _⟩ := shapeOf hit
    cases choice <;> cases h
  | write hit _ | finish hit | «repeat» _ hit _ =>
    obtain ⟨_, h, _⟩ := shapeOf hit
    cases h

private theorem operand {args : List V} (read : d.operand s 0#usize = .ok (some x))
    (run : Arguments.Read d (m.dst s rt) s args) :
    ∃ v vs, args = v :: vs ∧ m.dst s rt x v := by
  cases run with
  | stop absent => cases Result.ok_injective (read.symm.trans absent)
  | next seen value _ _ =>
    cases Option.some.inj (Result.ok_injective (read.symm.trans seen))
    exact ⟨_, _, rfl, value⟩

private theorem noKeys {α : Type} {step : Usize → List α → List α → Prop}
    {n : Nat} {xs ys : List α} (run : LayoutRun.Steps step n n xs ys) :
    ys = xs := by
  cases run with
  | done => rfl
  | next _ _ _ tail => have := tail.forward; omega

private theorem noWrites {start stop entry f g}
    (store : DeclareRun.Target (V := V) d s entry start stop [] f g) : g = f := by
  cases store
  rfl

/-- A successful requirement witnesses a true operand in the old
store. No stack slot or global symbol is changed. -/
theorem required (read : d.command s = .ok .Require)
    (op : d.operand s 0#usize = .ok (some x))
    (run : Exec (.statement s) rt out) :
    m.dst s rt x (m.ops.flag true) ∧ out = .next rt := by
  have effect : ∀ {eff}, Hit eff → ∃ args, eff = .bind args ∧
      (args = [] ∧ m.dst s rt x (m.ops.flag true)) := by
    rintro eff ⟨_, cmd, args, info, seen, operands, _, act⟩
    cases Result.ok_injective (read.symm.trans seen)
    change ActionRun.Act _ _ .Require _ _ at act
    cases act with
    | plain prim => cases prim
    | require =>
      obtain ⟨_, _, eq, value⟩ := operand op operands
      cases eq
      exact ⟨[], rfl, rfl, value⟩
  obtain ⟨_, next, ⟨rfl, value⟩, rfl, keys, store⟩ := bindOnly read _ effect run
  have eq := noKeys keys
  have frames : next.frame = rt.frame := by
    exact noWrites store
  exact ⟨value, by cases next; cases rt; simp only at eq frames; cases eq; cases frames; rfl⟩

/-- The first entry operand initializes precisely the binder named by
the statement. Sil entry locals are stored by symbol. -/
theorem declared (entry : m.entry = true) (read : d.command s = .ok (.Let true))
    (op : d.operand s 0#usize = .ok (some x)) {binder}
    (binding : d.binder s 0#usize = .ok (some binder))
    (run : Exec (.statement s) rt out) :
    ∃ value, m.dst s rt x value ∧ out = .next
      { rt with frame := Store.put rt.frame value (.symbol binder.name) } := by
  have effect : ∀ {eff}, Hit eff → ∃ args, eff = .bind args ∧
      (∃ field v, args = [(field, v)] ∧ m.dst s rt x v) := by
    rintro eff ⟨_, cmd, args, info, seen, operands, _, act⟩
    cases Result.ok_injective (read.symm.trans seen)
    obtain ⟨v, vs, rfl, value⟩ := operand op operands
    change ActionRun.Act _ _ .Let _ _ at act
    cases act with
    | plain _ empty => cases empty rfl
    | init => exact ⟨_, rfl, _, _, rfl, value⟩
  obtain ⟨_, next, ⟨field, v, rfl, value⟩, rfl, keys, store⟩ := bindOnly read _ effect run
  rw [entry] at keys store
  have eq : next.keys = rt.keys := by
    change LayoutRun.Target d s true 0 1 _ _ at keys
    cases keys with
    | next _ _ hit tail =>
      obtain ⟨_, _, same⟩ := hit
      exact (noKeys tail).trans same
  cases store with
  | next i zero hit tail =>
    have ix : i = 0#usize := UScalar.eq_of_val_eq zero
    subst i
    obtain ⟨_, br, _, written⟩ := hit
    cases Option.some.inj (Result.ok_injective (binding.symm.trans br))
    have frames : next.frame = Store.put rt.frame v (.symbol binder.name) := (noWrites tail).trans written
    exact ⟨_, value, by cases next; cases rt; simp only at eq frames; cases eq; cases frames; rfl⟩

theorem live (run : Exec (.statement s) rt out) : m.valid s rt := by
  cases run with
  | bind _ hit _ | write hit _ | finish hit | child _ hit _ _
  | «repeat» _ hit _ => exact hit.1

/-- If an instruction always falls through, its observed effects and the
actual execution of the suffix can be recovered from a successful run. -/
theorem first {ss : List S} (P : State Bytes V → Prop)
    (normal : ∀ {result}, Exec (.statement s) rt result → ∃ r, result = .next r ∧ P r)
    (run : Exec (.sequence (s :: ss)) rt out) :
    ∃ r, P r ∧ Exec (.sequence ss) r out := by
  cases run with
  | step hit more =>
    obtain ⟨_, h, p⟩ := normal hit
    cases h
    exact ⟨_, p, more⟩
  | early hit =>
    obtain ⟨_, h, _⟩ := normal hit
    cases h

end SilHead
