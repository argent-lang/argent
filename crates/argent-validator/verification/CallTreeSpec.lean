import CallFormsSpec
import HelperRunSpec

open Aeneas Aeneas.Std Validator
open Statements (Bytes)
open CheckedRun (Invocation)
open CallForms (Table Refines)

namespace CallTree

/-- Depth zero permits no authored call. At depth n+1 the callee may use
the depth n interpreter. Independent branches can reuse that budget. -/
def layer {V : Type} (run : Nat → Table V) : Nat → Table V
  | 0 => fun _ _ _ => False
  | n+1 => run n

def finite {V : Type} (run : Nat → Table V) : Table V :=
  fun label args results => ∃ n, run n label args results

/-- The language primitives and the interpretation of result annotations
are shared. Named calls invoke their own side's interpreter. -/
structure Configured {S E Ty V T : Type} (authored : Bytes → Prop)
    (src dst : Table V) (call : Invocation S E Ty V T) : Prop where
  expressions : ∃ op, call.sourceOps = CallForms.expr authored op src ∧
    call.targetOps = CallForms.expr authored op dst
  statements : ∃ op binding, call.runtime.ops.apply = CallForms.stmt authored op binding src ∧
    call.runtime.retained = CallForms.stmt authored op binding dst

variable {A B M F C Entry Input Output Auth Route S E Ty Id Err SourceEntry EntryModel K V T : Type}
    (api : check.functions.Syntax A F C Entry Input Output Auth Route S E)
    (values : check.values.Values B F Ty S E)
    (helpers : check.values.Helpers M S Id Err SourceEntry EntryModel K)
    (a : A) (b : B) (model : M) (id : Id) (contract : C)
    (levels : Nat → K → Invocation S E Ty V T) (globals : Bytes → Option V)

def sources : Nat → Table V :=
  layer fun n => HelperRun.Source api values helpers a b model id (levels n) globals

def targets : Nat → Table V :=
  layer fun n => HelperRun.Target api values helpers a b model id contract (levels n) globals

/-- Local execution laws apply at every depth. In particular, a call
from a helper uses the next smaller table. No field requires the two
tables to agree on any call. -/
structure Interpreters : Prop where
  context : ∀ n, HelperRun.Context api values helpers a b model id contract (levels n) globals
  nested : ∀ n key, Configured (HelperRun.Authored helpers model id)
    (sources api values helpers a b model id levels globals n)
    (targets api values helpers a b model id contract levels globals n) (levels n key)

/-- Every finite Sil call has a source execution with the same name,
arguments and list of results, within the same depth bound. The second
conclusion supplies the call laws of any enclosing statement or block. -/
def Sound : Prop :=
  ∀ {A B M F C Entry Input Output Auth Route S E Ty Id Err SourceEntry EntryModel K V T : Type}
    (api : check.functions.Syntax A F C Entry Input Output Auth Route S E)
    (values : check.values.Values B F Ty S E)
    (helpers : check.values.Helpers M S Id Err SourceEntry EntryModel K)
    (a : A) (b : B) (model : M) (id : Id) (contract : C)
    (levels : Nat → K → Invocation S E Ty V T) (globals : Bytes → Option V),
    check.functions.actor api helpers.functionsFunctionsInst a model id contract = .ok (.Ok ()) →
    check.values.actor api values helpers a b model id contract = .ok (.Ok ()) →
    Interpreters api values helpers a b model id contract levels globals →
    let src := sources api values helpers a b model id levels globals
    let dst := targets api values helpers a b model id contract levels globals
    (∀ n, Refines (src n) (dst n)) ∧
    ∀ call : Invocation S E Ty V T,
      Configured (HelperRun.Authored helpers model id) (finite src) (finite dst) call →
      CheckedRun.Calls call

end CallTree
