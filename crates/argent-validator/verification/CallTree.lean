import CallTreeSpec
import CallForms
import HelperRun

open Aeneas Aeneas.Std Validator
open Statements (Bytes)
open CheckedRun (Invocation)
open CallForms (Table Refines)

namespace CallTree

theorem Configured.calls {S E Ty V T : Type} {authored : Bytes → Prop}
    {src dst : Table V} {call : Invocation S E Ty V T}
    (setup : Configured authored src dst call) (h : Refines src dst) :
    CheckedRun.Calls call := by
  constructor
  · obtain ⟨op, lhs, rhs⟩ := setup.expressions
    rw [lhs, rhs]
    exact CallForms.expr_mono h
  · obtain ⟨op, binding, lhs, rhs⟩ := setup.statements
    rw [lhs, rhs]
    exact fun {k info args results} => CallForms.stmt_mono h k info args results

theorem finite_refines {V : Type} {src dst : Nat → Table V}
    (each : ∀ n, Refines (src n) (dst n)) : Refines (finite src) (finite dst) := by
  rintro label args results ⟨n, exec⟩
  exact ⟨n, each n exec⟩

theorem sound : Sound := by
  intro A B M F C Entry Input Output Auth Route S E Ty Id Err SourceEntry EntryModel K V T
    api values helpers a b model id contract levels globals functions terms semantics src dst
  have catalog := HelperLookup.actor functions terms
  have each : ∀ n, Refines (src n) (dst n) := by
    intro n
    induction n with
    | zero => exact fun {_ _ _} impossible => False.elim impossible
    | succ n ih =>
      intro label args results run
      exact HelperRun.step catalog (semantics.context n)
        (fun key => (semantics.nested n key).calls ih) run
  exact ⟨each, fun _ setup => setup.calls (finite_refines each)⟩

end CallTree
