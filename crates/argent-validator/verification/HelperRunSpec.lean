import CheckedRunSpec
import ParamRunSpec
import HelperLookupSpec

open Aeneas Aeneas.Std Validator ControlRun
open check.functions (Declaration)
open Statements (Bytes)

namespace HelperRun

variable {A B M F C Entry Input Output Auth Route S E Ty Id Err SourceEntry EntryModel K V T : Type}
    (api : check.functions.Syntax A F C Entry Input Output Auth Route S E)
    (values : check.values.Values B F Ty S E)
    (helpers : check.values.Helpers M S Id Err SourceEntry EntryModel K)
    (a : A) (b : B) (model : M) (id : Id) (contract : C)

/-- Resolve a label at an authored declaration. This identifies a callable
and its reader key. It says nothing about the location of the Sil body. -/
structure Resolved (label : Bytes) (i : Usize) (decl : Declaration S) (key : K) : Prop where
  position : ∃ count, helpers.functionsFunctionsInst.count model id = .ok (.Ok count) ∧
    i.val < count.val
  declaration : helpers.functionsFunctionsInst.function model id i = .ok (.Ok decl)
  named : decl.name = label
  callable : helpers.helper model id i = .ok (.Ok key)

def Authored (label : Bytes) : Prop :=
  ∃ i decl key, Resolved helpers model id label i decl key

/-- A procedure may reach its end or return the empty list. A value
function must supply the declared number of results. -/
def Returns {J : Type} (count : Usize) (out : Exit J V) (results : List V) : Prop :=
  results.length = count.val ∧
    match out with
    | .next _ => results = []
    | .returned vs => results = vs

variable (calls : K → CheckedRun.Invocation S E Ty V T) (globals : Bytes → Option V)

local notation "viewAt" => Preservation.view api values helpers.NamesInst a b model

/-- The two interpreters are indexed by the same resolved call. The
source executes the authored body, binding IDs from the resolver. -/
def Source (label : Bytes) (args results : List V) : Prop :=
  ∃ i decl key initial out,
    Resolved helpers model id label i decl key ∧
    ParamRun.Source helpers model key decl.params args globals initial ∧
    Run (viewAt key) (calls key).runtime.entry (left (viewAt key) (calls key).runtime)
      (.block decl.body.val) initial out ∧ Returns decl.returns out results

/-- Sil independently selects a visible body by label and installs arguments
using its own parameter list. No checked index or frame is supplied. -/
def Target (label : Bytes) (args results : List V) : Prop :=
  ∃ i decl key fs, ∃ j : Usize, ∃ f arity returns body initial out,
    Resolved helpers model id label i decl key ∧
    api.astProgramInst.funcs a contract = .ok fs ∧ fs.val[j.val]? = some f ∧
    api.astProgramInst.func_name a f = .ok label ∧
    api.signature a f = .ok (0#usize, false, returns) ∧
    api.astProgramInst.body a f = .ok body ∧
    ParamRun.Target api a f arity args globals initial ∧
    Run (viewAt key) (calls key).runtime.entry (Plain (viewAt key) (calls key).runtime)
      (.block body.val) initial out ∧ Returns returns out results

/-- A checked body needs its local laws and live invariants at reachable
program points. Calls inside this body are treated separately. -/
structure Context : Prop where
  distinct : ∀ {label i decl key}, Resolved helpers model id label i decl key →
    ParamRun.Distinct helpers model key decl.params
  localRules : ∀ {fs i decl f key scope body final},
    api.astProgramInst.funcs a contract = .ok fs →
    HelperLookup.Verified api values helpers a b model id fs i decl f key scope →
    api.astProgramInst.body a f = .ok body →
    Statements.Walk (viewAt key) (.block decl.body.val body.val) scope final →
    CheckedRun.Local helpers.NamesInst b model key (calls key) api values a
      (.block decl.body.val body.val) scope final
  live : ∀ {fs i decl f key scope body args initial out},
    api.astProgramInst.funcs a contract = .ok fs →
    HelperLookup.Verified api values helpers a b model id fs i decl f key scope →
    api.astProgramInst.body a f = .ok body →
    ParamRun.Target api a f decl.params args globals initial →
    Run (viewAt key) (calls key).runtime.entry (Plain (viewAt key) (calls key).runtime)
      (.block body.val) initial out →
    Live (viewAt key) (calls key).runtime (.block body.val) initial out

end HelperRun
