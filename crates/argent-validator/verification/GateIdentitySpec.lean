import ReaderSpec
import CompleteSpec

open Aeneas Aeneas.Std Validator

namespace GateIdentity

/-- The two gates agree on the resolved entry and the unique retained function
position for this source declaration. -/
def Sound : Prop :=
  ∀ {A Segment F C Entry Input Output Auth Route Stmt Expr M Id Err Resolved Binding : Type}
    {syntaxApi : check.successor.Syntax A Segment F C Entry Input Output Auth Route Stmt Expr}
    {dispatch : check.bus.Dispatch M Auth Id Err Entry Resolved}
    {bounds : ast.Bounds Resolved} {routes : check.successor.ResolvedRoutes Resolved Route Id Binding}
    {a : A} {model : M} {id : Id} {sil : C} {entries : Slice Entry} {j : Usize} {decl : Entry}
    {checked : Resolved → F → Prop},
    let api := syntaxApi.astProgramInst
    Gate.EntryVerified syntaxApi dispatch bounds routes a model id sil entries j →
    entries.val[j.val]? = some decl →
    CompleteSpec.Entry dispatch.ModelInst model (api.SourceInst.entry_name a)
      (api.funcs a) (api.entrypoint a) (api.func_name a) checked id j decl sil →
    ∃ (resolved : Resolved) (target : F) (authored : Slice Auth),
      dispatch.ModelInst.resolved model id j = .ok (.Ok resolved) ∧
      dispatch.ModelInst.entry_id model resolved = .ok (id, j) ∧
      dispatch.authored model resolved = .ok (some authored) ∧
      Gate.ChecksPassed syntaxApi dispatch bounds routes a model id sil entries
        decl resolved authored target ∧
      checked resolved target ∧
      ∃ (entryName : Slice U8) (funcs : Slice F) (position : Usize),
        api.SourceInst.entry_name a decl = .ok entryName ∧ api.funcs a sil = .ok funcs ∧
        Gate.UniqueTarget api a funcs entryName position target ∧
        CompleteSpec.UniqueTarget (api.entrypoint a) (api.func_name a)
          funcs entryName position.val target

end GateIdentity
