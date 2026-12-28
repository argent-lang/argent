import ValueGateSpec
import FrameRunSpec

open Aeneas Aeneas.Std Validator
open FrameRun (State)
open Statements (Bytes)

namespace ParamRun

variable {A M F C Entry Input Output Auth Route S E Id Err SourceEntry EntryModel Key V : Type}
variable (helpers : check.values.Helpers M S Id Err SourceEntry EntryModel Key)
variable (syntaxApi : check.functions.Syntax A F C Entry Input Output Auth Route S E)

/-- A resolved parameter identity belongs to just one declaration position. -/
def Distinct (model : M) (key : Key) (count : Usize) : Prop :=
  ∀ {i j : Usize} {id}, i.val < count.val → j.val < count.val →
    helpers.parameter model key i = .ok (some id) →
    helpers.parameter model key j = .ok (some id) → i = j

/-- At a helper call, the source declaration supplies the parameter count.
Each position binds its argument under the resolver's ID. -/
structure Source (model : M) (key : Key) (count : Usize)
    (args : List V) (globals : Bytes → Option V) (state : State Usize V) : Prop where
  arity : args.length = count.val
  length : state.keys.length = count.val
  parameter : ∀ i : Usize, i.val < count.val → ∃ id,
    helpers.parameter model key i = .ok (some id) ∧ state.keys[i.val]? = some id
  frame : state.frame = ⟨args, globals⟩

/-- Sil reads the retained function's arity and binds the arguments under
its own parameter names, preserving declaration order even for shadowing. -/
structure Target (a : A) (target : F) (count : Usize)
    (args : List V) (globals : Bytes → Option V) (state : State Bytes V) : Prop where
  countRead : syntaxApi.astProgramInst.params_len a target = .ok count
  arity : args.length = count.val
  length : state.keys.length = count.val
  parameter : ∀ i : Usize, i.val < count.val → ∃ label ty,
    syntaxApi.astProgramInst.param a target i = .ok (some (label, ty)) ∧
    state.keys[i.val]? = some label
  frame : state.frame = ⟨args, globals⟩

end ParamRun
