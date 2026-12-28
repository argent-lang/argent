import EntryLetSpec
import LayoutRun

open Aeneas Aeneas.Std Validator ControlRun
open RouteStep (Invocation)
open EntryRun (Site)

namespace EntryLet

variable {a : Invocation} {c : Site a}

private theorem special {node l result i}
    (run : BindRun.Source c.bindings c.readers.bindings c.view c.call.domain c.scripts
      c.call.runtime.src node l result i) :
    EntryCases.Binding c.bindings c.readers.bindings node := by
  obtain ⟨_, _, _, _, _, ⟨custom, _, _, _, _, read, spelling, _⟩, _⟩ := run
  exact ⟨custom, read, spelling⟩

private theorem letAction {s x label l eff} (decl : Declares c s x label)
    (step : EntryTree.Action c.functions c.values c.bindings c.namesApi c.readers c.names
      c.key c.call c.scripts s l eff) :
    ∃ field value, eff = .bind [(field, value)] ∧ c.call.runtime.src s l x value := by
  cases step with
  | marker marker =>
    obtain ⟨_, _, cmd, _⟩ := marker
    rw [decl.command] at cmd
    simp at cmd
  | binding bound _ => exact False.elim (decl.ordinary (special (c := c) bound))
  | normal _ _ normal =>
    cases normal with
    | nominal cast =>
      obtain ⟨_, _, _, cmd, _⟩ := cast
      simp [decl.command] at cmd
    | normal cmd args _ act =>
      simp only [decl.command, Result.ok.injEq] at cmd
      cases cmd
      cases args with
      | stop none => simp [decl.operand] at none
      | next read eval _ _ =>
        simp only [decl.operand, Result.ok.injEq, Option.some.injEq] at read
        cases read
        simp only [Statements.shape] at act
        cases act with
        | init => exact ⟨_, _, rfl, eval⟩
        | plain _ empty _ => cases empty rfl

theorem sound : Sound := by
  constructor
  · intro a c s l post linked marked plain run
    rw [linked.view, linked.machine] at run
    have effect : ∀ {eff}, EntryTree.Action c.functions c.values c.bindings c.namesApi c.readers
        c.names c.key c.call c.scripts s l eff → eff = .bind [] := by
      intro eff step
      cases step with
      | marker => rfl
      | binding bound _ => exact False.elim (plain (special (c := c) bound))
      | normal missing _ _ => exact False.elim (missing marked)
    cases run with
    | bind cmd step install =>
      have empty := effect step
      cases empty
      obtain ⟨_, _, call, _⟩ := marked
      simp only [call, Result.ok.injEq] at cmd
      cases cmd
      obtain ⟨keys, frame⟩ := install
      change LayoutRun.Source c.view s 0 0 l.keys post.keys at keys
      cases l
      cases post
      cases frame
      cases keys with
      | done => rfl
      | next _ _ _ tail =>
        have := tail.forward
        omega
    | write step _ => cases effect step
    | child _ step branch _ => rw [effect step] at branch; cases branch
    | «repeat» _ step _ => cases effect step
  · intro a c s x label l post linked decl run
    rw [linked.view, linked.machine] at run
    cases run with
    | bind command step install =>
      cases Result.ok_injective (decl.command.symm.trans command)
      obtain ⟨field, value, bind, eval⟩ := letAction decl step
      cases bind
      refine ⟨value, eval, ?_⟩
      change FrameRun.SourceInstall c.view s 1 [(field, value)] l post at install
      cases post
      cases install.2 with
      | next i zero one tail =>
        cases tail
        have atZero : i = 0#usize := UScalar.eq_of_val_eq zero
        subst i
        obtain ⟨binder, _, read, _, resolved, applied⟩ := one
        obtain ⟨_, same, spelling, entry⟩ := decl.binder
        simp only [read, Result.ok.injEq, Option.some.injEq] at same
        cases same
        simp only [entry, Result.ok.injEq] at resolved
        cases resolved
        simp only [Store.sourceDeclare, Option.some.injEq] at applied
        simp [← applied, Store.put, spelling]
    | write step _ => obtain ⟨_, _, h, _⟩ := letAction decl step; cases h
    | child _ step branch _ =>
      obtain ⟨_, _, h, _⟩ := letAction decl step
      rw [h] at branch
      cases branch
    | «repeat» _ step _ => obtain ⟨_, _, h, _⟩ := letAction decl step; cases h

end EntryLet
