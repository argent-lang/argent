import EntryFrameSpec

open Aeneas Aeneas.Std Validator ControlRun Statements
open FrameRun (State Related leave)

namespace EntryFrame

variable {S E Ty V T : Type} {d : View S E Ty}

private theorem keepsKeys {s : S} {start stop : Nat} {before after : List Bytes}
    (install : LayoutRun.Target d s true start stop before after) : after = before := by
  induction install with
  | done => rfl
  | next _ _ step _ ih =>
    obtain ⟨_, _, unchanged⟩ := step
    exact ih.trans (by simpa using unchanged)

private theorem keepsSlots {s : S} {start stop : Nat} {args : List (DeclareRun.Arg V)}
    {before after : BindingRun.Frame V}
    (install : DeclareRun.Target d s true start stop args before after) :
    after.slots = before.slots := by
  induction install with
  | done => rfl
  | next _ _ step _ ih =>
    obtain ⟨_, _, _, unchanged⟩ := step
    exact ih.trans (by rw [unchanged]; rfl)

private theorem leaveEmpty {saved body : State Bytes V} {names : List Bytes}
    (empty : Empty saved) : Empty (leave names saved body) :=
  ⟨empty.1, by simp [leave, empty.1]⟩

private def EmptyExit (out : Exit Bytes V) : Prop :=
  match out with
  | .next final => Empty final
  | .returned _ => True

private theorem closeEmpty {saved : State Bytes V} (names : List Bytes) (out : Exit Bytes V)
    (empty : Empty saved) : EmptyExit (close names saved out) := by
  cases out with
  | next body => exact leaveEmpty empty
  | returned _ => trivial

private theorem runEmpty {ops : ActionRun.Ops V T} {repr : Ty → T}
    {eval : Reader S Bytes E V} {valid : S → State Bytes V → Prop}
    {task : Task S V} {st : State Bytes V} {out : Exit Bytes V}
    (run : Run d true (target d true ops repr eval valid) task st out) :
    Empty st → EmptyExit out := by
  induction run with
  | bind _ _ install =>
    exact fun empty => ⟨(keepsKeys install.1).trans empty.1, (keepsSlots install.2).trans empty.2⟩
  | write _ write =>
    intro empty
    obtain ⟨label, _, _, rfl⟩ := write
    exact ⟨empty.1, by cases FrameRun.targetLocation _ label <;> simp [Store.put, empty.2]⟩
  | finish _ => exact fun _ => trivial
  | child _ _ _ _ ih => exact ih
  | «repeat» _ _ _ ih => exact ih
  | empty => exact id
  | step _ _ first rest => exact fun empty => rest (first empty)
  | early _ _ => exact fun _ => trivial
  | block _ _ _ => exact closeEmpty _ _
  | done => exact id
  | iter _ _ _ _ _ rest => exact fun empty => rest (leaveEmpty empty)
  | stop _ _ _ => exact fun _ => trivial

/-- At an entry, even nested blocks and loop iterations give back the
empty stack on normal exit. The next top-level name reads a global. -/
theorem stepEmpty {m : Model S E Ty V T} {s before after}
    (entry : m.entry = true) (empty : Empty before)
    (step : Run d m.entry (Plain d m) (.statement s) before (.next after)) :
    Empty after := by
  unfold Plain at step
  rw [entry] at step
  exact runEmpty step empty

theorem sequenceEmpty {m : Model S E Ty V T} {xs before after}
    (entry : m.entry = true) (empty : Empty before)
    (run : Run d m.entry (Plain d m) (.sequence xs) before (.next after)) :
    Empty after := by
  unfold Plain at run
  rw [entry] at run
  exact runEmpty run empty

private theorem scopeReady {env : check.access.Environment} {scope : check.values.Scope}
    (opened : check.values.Scope.entry env = .ok scope) :
    scope.used.val = 0 ∧ LayoutRun.ids scope = [] ∧ LayoutRun.labels scope = [] ∧
      BindingRun.Active scope := by
  rw [check.values.Scope.entry, check.values.Scope.new, bind_ok] at opened
  have actual := Result.ok_injective opened
  rw [← actual]
  exact ⟨rfl, rfl, rfl, ⟨Nat.zero_le _, fun i _ _ _ hi => (Nat.not_lt_zero i hi).elim⟩⟩

theorem sound : Sound := by
  intro S E Ty V T d m xs initial mid source env scope opened entry initialEmpty run
  obtain ⟨unused, ids, labels, active⟩ := scopeReady opened
  have targetEmpty := sequenceEmpty entry initialEmpty run
  constructor
  · intro related
    exact ⟨⟨related.ids.trans ids, by simpa [unused] using related.stores.leftLength⟩,
      related.stores.globals⟩
  · rintro ⟨sourceEmpty, globals⟩
    refine ⟨sourceEmpty.1.trans ids.symm, targetEmpty.1.trans labels.symm,
      ⟨active, by simp [sourceEmpty.2, unused], by simp [targetEmpty.2, unused], ?_, globals⟩⟩
    intro i inside
    omega

end EntryFrame
