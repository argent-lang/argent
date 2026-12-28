import HelperRunSpec
import CheckedRun
import HelperLookup
import ParamRun

open Aeneas Aeneas.Std Validator ControlRun
open Statements (Bytes)

namespace HelperRun

variable {A B M F C Entry Input Output Auth Route S E Ty Id Err SourceEntry EntryModel K V T : Type}
    {api : check.functions.Syntax A F C Entry Input Output Auth Route S E}
    {values : check.values.Values B F Ty S E}
    {helpers : check.values.Helpers M S Id Err SourceEntry EntryModel K}
    {a : A} {b : B} {model : M} {id : Id} {contract : C}
    {calls : K → CheckedRun.Invocation S E Ty V T} {globals : Bytes → Option V}

/-- A label cannot select a different function. After installing the
actual arguments, replay the checked block and read its exact results. -/
theorem step (catalog : HelperLookup.ActorVerified api values helpers a b model id contract)
    (ctx : Context api values helpers a b model id contract calls globals)
    (nested : ∀ key, CheckedRun.Calls (calls key))
    {label args results}
    (run : Target api values helpers a b model id contract calls globals label args results) :
    Source api values helpers a b model id calls globals label args results := by
  obtain ⟨i, decl, key, fs, j, f, arity, returns, body, initial, out,
    resolved, funcs, index, named, signature, bodyRead, params, executed, returned⟩ := run
  obtain ⟨count, size, bound⟩ := resolved.position
  rw [← resolved.named] at named
  obtain ⟨_, selected, scope, verified⟩ :=
    HelperLookup.lookup catalog size bound resolved.declaration funcs index named
  cases core.result.Result.Ok.inj (Result.ok_injective
    (resolved.callable.symm.trans verified.helper.callable))
  cases Result.ok_injective (params.countRead.symm.trans verified.helper.arity)
  have same := Result.ok_injective (signature.symm.trans verified.function.signature)
  cases same
  obtain ⟨_, final, actual, _, _, walk⟩ := verified.body
  cases Result.ok_injective (bodyRead.symm.trans actual)
  have localLaws := ctx.localRules funcs verified bodyRead walk
  obtain ⟨lhs, bind, related⟩ :=
    ParamRun.install verified.helper.parameters (ctx.distinct resolved) params
  obtain ⟨result, source, aligned⟩ :=
    CheckedRun.block walk ⟨localLaws, nested _⟩ related executed
      (ctx.live funcs verified bodyRead params executed)
  exact ⟨i, decl, _, lhs, result, resolved, bind, source, by cases aligned <;> exact returned⟩

end HelperRun
