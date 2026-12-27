import Validator

open Aeneas Aeneas.Std Aeneas.Std.WP Validator

namespace Functions

section
variable {A F C Entry Input Output Auth Route S E : Type*}
variable (syntaxApi : check.functions.Syntax A F C Entry Input Output Auth Route S E)

/-- Facts tying one authored declaration to its retained function at the
same position. The signature covers the attributes, parameter and return
counts, and tuple-return flag exposed by the function gate. -/
structure FunctionVerified (a : A) (source : check.functions.Declaration S)
    (functions : Slice F) (index : Usize) (target : F) : Prop where
  position : functions.val[index.val]? = some target
  helper : syntaxApi.astProgramInst.entrypoint a target = .ok false
  targetName : syntaxApi.astProgramInst.func_name a target = .ok source.name
  parameters : syntaxApi.astProgramInst.params_len a target = .ok source.params
  signature : syntaxApi.signature a target = .ok (0#usize, false, source.returns)
  unique : ∀ j : Usize, j.val < functions.val.length → j ≠ index →
    ∃ other otherName, functions.val[j.val]? = some other ∧
      syntaxApi.astProgramInst.func_name a other = .ok otherName ∧ otherName ≠ source.name
  body : ∃ retainedBody, syntaxApi.astProgramInst.body a target = .ok retainedBody ∧
    check.functions.block syntaxApi a source.body retainedBody = .ok true

variable {M Id Err SourceEntry EntryModel : Type*}
variable (view : check.functions.Functions M S Id Err SourceEntry EntryModel)

/-- The reader's entire authored range is present at the start of the
retained contract. Every position in it has a verified pair. -/
def ActorVerified (a : A) (model : M) (id : Id) (sil : C) : Prop :=
  ∃ count functions,
    view.count model id = .ok (.Ok count) ∧
    syntaxApi.astProgramInst.funcs a sil = .ok functions ∧
    count.val ≤ functions.val.length ∧
    ∀ i : Usize, i.val < count.val →
      ∃ source target, view.function model id i = .ok (.Ok source) ∧
        FunctionVerified syntaxApi a source functions i target

end

end Functions
