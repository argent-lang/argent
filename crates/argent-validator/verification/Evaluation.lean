import EvaluationSpec
import AccessRun
import Usage
import BindingRun
import OrdinaryRun
import LogicRun
import DispatchRun
import Values

open Aeneas Aeneas.Std Validator Values
open check.values (Terms Names Scope)

namespace TermRun

variable {A Ty S E M K V : Type}
    {terms : Terms A Ty S E} {names : Names M K} {a : A} {model : M} {key : K}
    {scope : Scope} {domain : Domain V} {src dst : Eval E V}

/-- Child preservation includes the extra index operands selected by the access checker. -/
theorem accessOperands {R : E → E → Prop} {x y : E} {hit : check.access.Matched E}
    (ih : Children src dst R) (checked : AccessChildren terms a R x y hit) :
    AccessChildren terms a (Preserves src dst) x y hit := by
  refine ⟨fun l r pair => ih l r (checked.1 l r pair), ?_⟩
  intro ij member
  obtain ⟨l, r, left, right, paired⟩ := checked.2 ij member
  exact ⟨l, r, left, right, ih l r paired⟩

theorem fidelity {x y : E}
    (checked : Fidelity terms names a model key scope (ValuesSpec.Access terms.accessSyntaxInst a) x y)
    (sem : Laws terms names a model key scope domain src dst)
    {P : E → Prop} (closed : Usage.Closed terms a scope P) (live : P x)
    (leaves : Accesses terms a scope src dst P) :
    Preserves src dst x y := by
  induction checked with
  | step children _ layer ih =>
    have recur : Children src dst (fun l r => children l r ∧ P l) :=
      fun l r h => ih l r h.1 h.2
    cases Usage.restrict closed live layer with
    | ordinary left right site plain kind arity number payload pairs fallback =>
      obtain ⟨_, _, _, _, _, ops⟩ := sem.ordinary
      exact OrdinaryRun.ordinary ops recur left right site plain kind arity number payload pairs fallback
    | ident left lk right rk arity site binding ref fallback =>
      exact BindingRun.ident sem.bindings left lk right rk arity site binding ref fallback
    | ordinal left lk right rk arity value site bound fallback =>
      exact BindingRun.ordinal sem.bindings left lk right rk arity value site bound fallback
    | enumSelection left lk right enum index paired =>
      exact BindingRun.enumSelection sem.bindings recur left lk right enum index paired
    | actorField left lk right rk arity site actor field recv id size label ref fallback =>
      exact BindingRun.actorField sem.bindings left lk right rk arity site actor field recv id size label ref fallback
    | logical read kind op => exact LogicRun.logical sem.logic recur read kind op
    | coSpent read kind size spelling site allowed builtin op =>
      exact LogicRun.coSpent sem.logic recur read kind size spelling site allowed builtin op
    | dispatch read kind site method call =>
      refine DispatchRun.dispatch sem.dispatch recur ?_ read kind site method call
      rintro l r ⟨env, hit, here, access, args⟩
      exact leaves (mode := .consumedReceiver) here (by simp) access (accessOperands recur args)
    | access here access args => exact leaves (mode := .expression) here (fun _ => live) access (accessOperands recur args)

theorem evaluated {x y : E}
    (checked : Fidelity terms names a model key scope (ValuesSpec.Access terms.accessSyntaxInst a) x y)
    (sem : Laws terms names a model key scope domain src dst)
    {P : E → Prop} (closed : Usage.Closed terms a scope P) (live : P x)
    (entry : ∀ env, scope.environment = some env → AccessRun.Laws terms a env domain src dst P) :
    Preserves src dst x y := by
  apply fidelity checked sem closed live
  intro env mode l r hit atEntry present matched args
  exact AccessRun.access (mode := mode) (entry env atEntry) present matched args

theorem sound : Sound := by
  intro A Ty S E M K V terms names a model key scope domain src dst x y run laws P closed live entry
  exact evaluated (Values.soundWithAccess terms names a model key scope run) laws closed live entry

/-- No transaction-access premise is left for ordinary authored helpers. -/
theorem helper {x y : E}
    (noAccess : scope.environment = none)
    (checked : Fidelity terms names a model key scope (ValuesSpec.Access terms.accessSyntaxInst a) x y)
    (sem : Laws terms names a model key scope domain src dst) :
    Preserves src dst x y := by
  apply fidelity checked sem (P := fun _ => True) ⟨by intros; trivial, by intros; trivial⟩ trivial
  intro env mode l r hit current
  simp [noAccess] at current

end TermRun
