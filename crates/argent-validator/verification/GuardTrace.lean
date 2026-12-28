import GuardTraceSpec
import EntryFrame
import LayoutRun

open Aeneas Aeneas.Std Validator Statements ControlRun
open FrameRun (State)

namespace GuardTrace

variable {S E Ty V T : Type} {d : View S E Ty} {m : Model S E Ty V T}

local notation "Exec" => Run d m.entry (Plain d m)

/-- The concrete statement steps from the initial state up to this body index. -/
private inductive Prefix (d : View S E Ty) (m : Model S E Ty V T)
    (body : Slice S) (initial : State Bytes V) : Nat → State Bytes V → Prop where
  | start : Prefix d m body initial 0 initial
  | next : Prefix d m body initial j before → (hj : j < body.val.length) →
      Step d m body.val[j] before after → Prefix d m body initial (j + 1) after

private theorem Prefix.empty {body initial j before}
    (entry : m.entry = true) (empty : EntryFrame.Empty initial)
    (run : Prefix d m body initial j before) : EntryFrame.Empty before := by
  induction run with
  | start => exact empty
  | next _ _ step ih => exact EntryFrame.stepEmpty entry ih step

/-- The executed prefix and remaining normal suffix meet at the same store. -/
private def At (d : View S E Ty) (m : Model S E Ty V T)
    (body : Slice S) (initial final : State Bytes V) (j : Nat) (before : State Bytes V) :
    Prop :=
  Prefix d m body initial j before ∧
    Run d m.entry (Plain d m) (.sequence (body.val.drop j)) before (.next final)

private theorem nextStep {body initial final j before}
    (atIndex : At d m body initial final j before) (hj : j < body.val.length) :
    ∃ after, Step d m body.val[j] before after ∧ At d m body initial final (j + 1) after := by
  obtain ⟨prefixRun, suffixRun⟩ := atIndex
  rw [List.drop_eq_getElem_cons hj] at suffixRun
  cases suffixRun with
  | step head tail => exact ⟨_, head, .next prefixRun hj head, tail⟩

private theorem requireEffect {s before effect} (cmd : d.command s = .ok .Require)
    (action : (Plain d m).action s before effect) : effect = .bind [] := by
  obtain ⟨_, _, _, _, readCmd, _, _, act⟩ := action
  cases Result.ok_injective (cmd.symm.trans readCmd)
  cases act with
  | require => rfl
  | plain kind => cases kind

private theorem requireUnchanged {s before after} (cmd : d.command s = .ok .Require)
    (step : Step d m s before after) : after = before := by
  cases step with
  | bind readCmd action install =>
    cases Result.ok_injective (cmd.symm.trans readCmd)
    have effect := requireEffect cmd action
    cases effect
    change FrameRun.TargetInstall d s m.entry 0 [] before after at install
    obtain ⟨keys, frame⟩ := install
    cases before
    cases after
    cases keys with
    | done =>
      cases frame
      rfl
    | next _ _ _ rest =>
      have ordered := rest.forward
      omega
  | write action _ => cases requireEffect cmd action
  | child _ action selected _ =>
    have effect := requireEffect cmd action
    cases effect
    cases selected
  | «repeat» _ action _ => cases requireEffect cmd action

variable {A : Type} {sil : ast.Sil A S E} {a : A} {count : Nat}

/-- Derive the reader's execution obligations from this normal whole-body run. -/
theorem execution {body initial final} (entry : m.entry = true)
    (empty : EntryFrame.Empty initial) (laws : Laws sil a d m count)
    (run : Exec (.sequence body.val) initial (.next final)) :
    Nonempty (ReaderOutputs.Execution sil a body count) := by
  let reached : Nat → Prop := fun j => ∃ before, At d m body initial final j before
  have advance (j : Nat) (hj : j < body.val.length) : reached j → reached (j + 1) := by
    rintro ⟨before, atIndex⟩
    obtain ⟨after, _, atNext⟩ := nextStep atIndex hj
    exact ⟨after, atNext⟩
  refine ⟨{
    reached := reached
    starts := ⟨initial, .start, by simpa using run⟩
    fallthrough := fun j hj h _ => advance j hj h
    preserves := fun j hj _ h _ => advance j hj h
    exactGuard := ?_
    rangeGuard := ?_
  }⟩
  · intro j hj literal h viewed
    obtain ⟨before, atIndex⟩ := h
    obtain ⟨_, step, _⟩ := nextStep atIndex hj
    exact laws.exact viewed step
  · intro j id subtract lo hi h viewed
    obtain ⟨before, atIndex⟩ := h
    obtain ⟨room, _, letView, initializer, lower, upper⟩ := viewed
    obtain ⟨bound, letStep, atLower⟩ := nextStep atIndex (by omega)
    obtain ⟨checked, lowerStep, atUpper⟩ := nextStep atLower (by omega)
    obtain ⟨_, upperStep, _⟩ := nextStep atUpper room
    obtain ⟨num, range⟩ := laws.range
    have stored := range.initialized (atIndex.1.empty entry empty) letView initializer letStep
    have lowerAccepted := range.lower lower stored lowerStep
    obtain ⟨_, _, _, lowerView, _, _, _⟩ := lower
    have unchanged := requireUnchanged (laws.requireCommand lowerView lowerStep) lowerStep
    exact ⟨lowerAccepted, range.upper upper (unchanged.symm ▸ stored) upperStep⟩

theorem sound : Sound := by
  intro A S E Ty V T sil a d m count body initial final entry empty laws run
  exact execution entry empty laws run

end GuardTrace
