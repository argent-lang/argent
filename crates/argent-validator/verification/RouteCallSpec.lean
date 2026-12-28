import RouteGuardSpec

open Aeneas Aeneas.Std Validator ControlRun TransitionsSpec
open check.transition (Syntax Location Range Matched)
open Statements (Bytes View)
open TermRun (Domain Eval)
open FrameRun (State Related)
open RouteSlot (Slot World)

open check.transition (Route Materialized)
open RouteGuard (code Readers)

namespace RouteCall

/-- Semantics supplied by the Sil output validation primitives.
The first operand names an existing output. The second supplies its
physical state. Remaining arguments select the template used to validate it. -/
structure Builtins (V : Type) where
  validates : Bytes → Lineage.Coin → V → List V → Prop

variable {A Ty S E K V T : Type} (api : Syntax A Ty S E) (a : A)
    (m : Model S E K V T) (dom : Domain V) (w : World V) (ops : Builtins V)

def Laws : Prop :=
  ∀ {ident vs results} {info : StatementInfo.Info T},
    ValidationPrimitive ident → info.callee = some ident → m.retained .Call info vs results →
    ∃ i : Nat, ∃ coin state tail, vs = dom.num i :: state :: tail ∧
      w.outputs[i]? = some coin ∧ ops.validates ident coin state tail

/-- Execution uses the operands at the checked validation site in their
actual order. The index is tied to the live group or array lookup,
and the very same state and template values go to the primitive. -/
def Applied (route : Route) (facts : Materialized) (wrapped : Bool)
    (source actual : Option E) (st : State Bytes V) : Prop :=
  ∃ i : Nat, ∃ coin s ident args index operand state tail,
    m.valid s st ∧ Slot dom w st.frame.globals route.location i ∧
    w.outputs[i]? = some coin ∧
    Validation api a facts.proof ident args ∧ At args 0 index ∧ At args 1 operand ∧
    OutputIndex api a index route.location ∧
    CheckedOperand api a route facts wrapped operand source actual ∧
    List.Forall₂ (m.dst s st) args.val (dom.num i :: state :: tail) ∧
    m.dst s st operand state ∧ ops.validates ident coin state tail

def Sound : Prop :=
  ∀ {A Ty S E K V T : Type} {api : Syntax A Ty S E} {a : A}
    {d : View S E K} {m : Model S E K V T} {dom : Domain V} {w : World V} {ops : Builtins V}
    {ys : Slice S} {i : Nat} {route facts wrapped source matchResult st out},
    Readers api a d →
    (∀ {s}, m.valid s st → RouteSlot.Laws api a dom w st.frame.globals (m.dst s st)) →
    Laws m dom w ops →
    Invocation api a route facts ys i wrapped source matchResult →
    Run d m.entry (right d m) (.sequence (code ys i matchResult.next.val)) st out →
    out = .next st ∧ Applied api a m dom w ops route facts wrapped source matchResult.source st

end RouteCall
