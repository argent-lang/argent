import AccessRunSpec
import UsageSpec
import BindingRunSpec
import OrdinaryRunSpec
import LogicRunSpec
import DispatchRunSpec

open Aeneas Aeneas.Std Validator Values
open check.values (Terms Names Scope)

namespace TermRun

variable {A Ty S E M K V : Type}
    (terms : Terms A Ty S E) (names : Names M K) (a : A) (model : M) (key : K)
    (scope : Scope) (domain : Domain V) (src dst : Eval E V)

/-- Local rules for a single program point. Primitive operations see the
same transaction. An application of a named function still needs the
separate proof for its body. Dispatch reads from a common service relation. -/
structure Laws : Prop where
  bindings : BindingRun.Laws terms names a model key scope domain src dst
  logic : LogicRun.Laws terms names a model key domain src dst
  dispatch : DispatchRun.Laws terms names a model key domain src dst
  ordinary : ∃ (T : Type) (leftType : check.values.Site → Ty → T) (rightType : Ty → T)
    (leftOp rightOp : OrdinaryRun.Action T V),
    OrdinaryRun.Laws terms names a model key scope src dst leftType rightType leftOp rightOp

/-- Entry-only subproblems. Each case gets the execution result for its
compared operands. Authored helpers have no environment, hence no such
premise is needed there. -/
def Accesses (P : E → Prop) : Prop :=
  ∀ {env mode x y hit}, scope.environment = some env → (mode = Values.AccessMode.expression → P x) →
    ValuesSpec.Access terms.accessSyntaxInst a mode env x y hit →
    AccessChildren terms a (Preserves src dst) x y hit → Preserves src dst x y

/-- Every successful Sil evaluation yields a permitted source value.
All entry-specific access rules use one transaction and one prelude. -/
def Sound : Prop :=
  ∀ {A Ty S E M K V : Type}
    (terms : Terms A Ty S E) (names : Names M K) (a : A) (model : M) (key : K)
    (scope : Scope) (domain : Domain V) (src dst : Eval E V) {x y : E},
    check.values.term.equivalent terms names a model key scope x y = .ok true →
    Laws terms names a model key scope domain src dst →
    ∀ {P : E → Prop}, Usage.Closed terms a scope P → P x →
    (∀ env, scope.environment = some env → AccessRun.Laws terms a env domain src dst P) →
    Preserves src dst x y

end TermRun
