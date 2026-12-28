import HelperLookupSpec
import Functions
import ValueGate

open Aeneas Aeneas.Std Validator
open Validator.check.functions (Declaration)
open Validator.check.values (Scope)

namespace HelperLookup

variable {A V M F C Entry Input Output Auth Route S E Ty Id Err SourceEntry EntryModel Key : Type}
    {syntaxApi : check.functions.Syntax A F C Entry Input Output Auth Route S E}
    {values : check.values.Values V F Ty S E}
    {helpers : check.values.Helpers M S Id Err SourceEntry EntryModel Key}
    {a : A} {v : V} {model : M} {id : Id} {contract : C}

/-- The result of each shared reader is fixed, so the count, slice,
declaration, retained function and body witnesses agree in both checks. -/
theorem combine
    (functions : Functions.ActorVerified syntaxApi helpers.functionsFunctionsInst a model id contract)
    (terms : ValueGate.ActorVerified syntaxApi values helpers a v model id contract) :
    ActorVerified syntaxApi values helpers a v model id contract := by
  obtain ⟨count, items, size, funcs, enough, declarations⟩ := functions
  obtain ⟨_, _, size', funcs', _, aligned⟩ := terms
  cases core.result.Result.Ok.inj (Result.ok_injective (size.symm.trans size'))
  cases Result.ok_injective (funcs.symm.trans funcs')
  refine ⟨count, items, size, funcs, enough, ?_⟩
  intro i inside
  obtain ⟨source, target, read, decl⟩ := declarations i inside
  obtain ⟨_, _, key, scope, helper⟩ := aligned i inside
  cases core.result.Result.Ok.inj (Result.ok_injective (read.symm.trans helper.declaration))
  cases Option.some.inj (decl.position.symm.trans helper.position)
  refine ⟨source, target, key, scope, decl, helper, ?_, ?_⟩
  · intro j other found named
    have same : j = i := by
      by_contra different
      obtain ⟨_, label, row, readName, distinct⟩ :=
        decl.unique j (List.getElem?_eq_some_iff.mp found).1 different
      cases Option.some.inj (found.symm.trans row)
      exact distinct (Result.ok_injective (readName.symm.trans named))
    subst j
    exact ⟨rfl, Option.some.inj (found.symm.trans decl.position)⟩
  · obtain ⟨body, readBody, checked⟩ := decl.body
    obtain ⟨_, after, actual, accepted, walk⟩ := helper.body
    cases Result.ok_injective (readBody.symm.trans actual)
    exact ⟨body, after, readBody, checked, accepted, walk⟩

theorem actor
    (functions : check.functions.actor syntaxApi helpers.functionsFunctionsInst a model id contract = .ok (.Ok ()))
    (terms : check.values.actor syntaxApi values helpers a v model id contract = .ok (.Ok ())) :
    ActorVerified syntaxApi values helpers a v model id contract :=
  combine (Functions.actorVerification syntaxApi helpers.functionsFunctionsInst a model id contract functions)
    (ValueGate.actor_sound syntaxApi values helpers a v model id contract terms)

/-- A lookup by the declaration's resolved name selects the checked
function at the original index, even when the search spans the entire contract. -/
theorem lookup {count i j : Usize} {source : Declaration S} {functions : Slice F} {target : F}
    (verified : ActorVerified syntaxApi values helpers a v model id contract)
    (size : helpers.functionsFunctionsInst.count model id = .ok (.Ok count)) (inside : i.val < count.val)
    (declaration : helpers.functionsFunctionsInst.function model id i = .ok (.Ok source))
    (funcs : syntaxApi.astProgramInst.funcs a contract = .ok functions)
    (found : functions.val[j.val]? = some target)
    (named : syntaxApi.astProgramInst.func_name a target = .ok source.name) :
    j = i ∧ ∃ key scope, Verified syntaxApi values helpers a v model id functions i source target key scope := by
  obtain ⟨_, _, size', funcs', _, checked⟩ := verified
  cases core.result.Result.Ok.inj (Result.ok_injective (size.symm.trans size'))
  cases Result.ok_injective (funcs.symm.trans funcs')
  obtain ⟨_, _, key, scope, pair⟩ := checked i inside
  cases core.result.Result.Ok.inj (Result.ok_injective (declaration.symm.trans pair.helper.declaration))
  obtain ⟨same, rfl⟩ := pair.unique found named
  exact ⟨same, key, scope, pair⟩

theorem sound : Sound where
  actor := actor
  lookup := lookup

end HelperLookup
