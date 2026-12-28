import FunctionSpec
import ValueGateSpec

open Aeneas Aeneas.Std Validator
open Validator.check.functions (Declaration)
open Validator.check.values (Scope)

namespace HelperLookup

section

variable {A V M F C Entry Input Output Auth Route S E Ty Id Err SourceEntry EntryModel Key : Type}
    (syntaxApi : check.functions.Syntax A F C Entry Input Output Auth Route S E)
    (values : check.values.Values V F Ty S E)
    (helpers : check.values.Helpers M S Id Err SourceEntry EntryModel Key)
    (a : A) (v : V) (model : M) (id : Id)

/-- Both checks concern the same declaration, retained function and body.
Uniqueness ranges over the full contract, including generated functions. -/
structure Verified (functions : Slice F) (i : Usize) (source : Declaration S)
    (target : F) (key : Key) (scope : Scope) : Prop where
  function : Functions.FunctionVerified syntaxApi a source functions i target
  helper : ValueGate.HelperVerified syntaxApi values helpers a v model id functions i source target key scope
  unique : ∀ {j : Usize} {other}, functions.val[j.val]? = some other →
    syntaxApi.astProgramInst.func_name a other = .ok source.name → j = i ∧ other = target
  body : ∃ retained after, syntaxApi.astProgramInst.body a target = .ok retained ∧
    check.functions.block syntaxApi a source.body retained = .ok true ∧
    check.values.statements.block syntaxApi values helpers.NamesInst a v model key
      scope source.body retained = .ok (true, after) ∧
    Statements.Walk (Preservation.view syntaxApi values helpers.NamesInst a v model key)
      (.block source.body.val retained.val) scope after

/-- Every index in the reader's authored prefix identifies a unique helper. -/
def ActorVerified (contract : C) : Prop :=
  ∃ count functions,
    helpers.functionsFunctionsInst.count model id = .ok (.Ok count) ∧
    syntaxApi.astProgramInst.funcs a contract = .ok functions ∧
    count.val ≤ functions.val.length ∧
    ∀ i : Usize, i.val < count.val → ∃ source target key scope,
      Verified syntaxApi values helpers a v model id functions i source target key scope

end

structure Sound : Prop where
  actor {A V M F C Entry Input Output Auth Route S E Ty Id Err SourceEntry EntryModel Key : Type}
    {syntaxApi : check.functions.Syntax A F C Entry Input Output Auth Route S E}
    {values : check.values.Values V F Ty S E}
    {helpers : check.values.Helpers M S Id Err SourceEntry EntryModel Key}
    {a : A} {v : V} {model : M} {id : Id} {contract : C}
    (functions : check.functions.actor syntaxApi helpers.functionsFunctionsInst a model id contract = .ok (.Ok ()))
    (terms : check.values.actor syntaxApi values helpers a v model id contract = .ok (.Ok ())) :
    ActorVerified syntaxApi values helpers a v model id contract
  lookup {A V M F C Entry Input Output Auth Route S E Ty Id Err SourceEntry EntryModel Key : Type}
    {syntaxApi : check.functions.Syntax A F C Entry Input Output Auth Route S E}
    {values : check.values.Values V F Ty S E}
    {helpers : check.values.Helpers M S Id Err SourceEntry EntryModel Key}
    {a : A} {v : V} {model : M} {id : Id} {contract : C}
    {count i j : Usize} {source : Declaration S} {functions : Slice F} {target : F}
    (verified : ActorVerified syntaxApi values helpers a v model id contract)
    (size : helpers.functionsFunctionsInst.count model id = .ok (.Ok count)) (inside : i.val < count.val)
    (declaration : helpers.functionsFunctionsInst.function model id i = .ok (.Ok source))
    (funcs : syntaxApi.astProgramInst.funcs a contract = .ok functions)
    (found : functions.val[j.val]? = some target)
    (named : syntaxApi.astProgramInst.func_name a target = .ok source.name) :
    j = i ∧ ∃ key scope, Verified syntaxApi values helpers a v model id functions i source target key scope

end HelperLookup
