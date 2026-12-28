import CallFormsSpec
import ParamRunSpec
import ScopeReachSpec
import DispatchLinkSpec

open Aeneas Aeneas.Std Validator TermRun ControlRun
open FrameRun (State)
open Statements (Bytes)
open check.values (Terms)

namespace RetainedCall

variable {A F C Entry Input Output Auth Route S E Ty V T : Type}
    (program : ast.Program A F C Entry Input Output Auth Route S E) (a : A)
    (view : Statements.View S E Ty) (runtime : ControlRun.Model S E Ty V T)
    (globals : Bytes → Option V)

/-- The function reads its own parameters and installs the evaluated
arguments at their declared positions in a fresh frame. -/
def Parameters (fn : F) (args : List V) (initial : State Bytes V) : Prop :=
  ∃ count, program.params_len a fn = .ok count ∧ args.length = count.val ∧
    initial.keys.length = count.val ∧
    (∀ i : Usize, i.val < count.val → ∃ label ty,
      program.param a fn i = .ok (some (label, ty)) ∧ initial.keys[i.val]? = some label) ∧
    initial.frame = ⟨args, globals⟩

/-- Execute the selected node's body in function mode, with the runtime's
evaluator and primitive operations. -/
structure Execution (fn : F) (args results : List V) (body : Slice S)
    (initial : State Bytes V) : Prop where
  bodyRead : program.body a fn = .ok body
  parameters : Parameters program a globals fn args initial
  returned : Run view false (Plain view { runtime with entry := false })
    (.sequence body.val) initial (.returned results)

/-- A named call chooses a position in a retained contract before binding
arguments and executing the body at that position. -/
def Invocation (contract : C) (label : Bytes) (args results : List V) : Prop :=
  ∃ fs, ∃ i : Nat, ∃ fn body initial,
    program.funcs a contract = .ok fs ∧ fs.val[i]? = some fn ∧
    program.func_name a fn = .ok label ∧
    Execution program a view runtime globals fn args results body initial

/-- The ordinary expression inversion, independent of any relation to
the source evaluator. -/
def Inverts {B : Type} (terms : Terms B Ty S E) (b : B) (dst : Eval E V)
    (repr : Ty → T) (ops : OrdinaryRun.Action T V) : Prop :=
  ∀ {e h result}, Values.head terms b e = .ok h → dst e result →
    ∃ sym trace, OrdinaryRun.Retained terms b repr e h sym ∧
      OrdinaryRun.Reads terms b dst e h.arity trace ∧
      ops h.kind h.arity h.number sym trace result

end RetainedCall
