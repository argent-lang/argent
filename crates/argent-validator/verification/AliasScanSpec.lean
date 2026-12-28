import Validator

open Aeneas Aeneas.Std Validator
open check.prelude.templates (Alias TemplatePlan)

namespace AliasScan

/-- The declaration at this alias position names the checked local and
reads the protected constant. The exclusivity check uses the whole body. -/
structure At {A S E : Type*} (sil : ast.Sil A S E) (a : A)
    (body : Slice S) (pos : Usize) (item : Alias) : Prop where
  initializer : ∃ init, check.prelude.local sil a body pos item.local.deref = .ok (some init) ∧
    ast.named sil a init item.constant.deref = .ok true
  noOtherWrite : check.prelude.no_other_write sil a body pos item.local.deref = .ok true
  unchanged : check.prelude.unchanged sil a body pos item.constant.deref = .ok true

def Sound : Prop :=
  ∀ {A F C Entry Input Output Auth Route S E : Type}
    {api : check.prelude.Syntax A F C Entry Input Output Auth Route S E}
    {a : A} {contract : C} {func : F} {body : Slice S}
    {start stop : Usize} {plan : TemplatePlan} {j : Nat} {item : Alias},
    api.astProgramInst.body a func = .ok body →
    check.prelude.templates.local_aliases api a contract func start plan = .ok (some stop) →
    plan.fixed.val[j]? = some item →
    ∃ pos : Usize, pos.val = start.val + j ∧
      At api.astProgramInst.SourceInst.SilInst a body pos item

end AliasScan
