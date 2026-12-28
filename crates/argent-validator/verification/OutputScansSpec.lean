import OutputEnvSpec
import ReaderSpec

open Aeneas Aeneas.Std Validator
open check.current (Handle)

namespace OutputScans

/-- The source output slice and current declarations have the same length and names
at corresponding positions. -/
def Names {A Entry Input Output Auth Route S E : Type}
    (api : ast.Source A Entry Input Output Auth Route S E) (a : A)
    (handles : Slice Output) (decls : List Handle) : Prop :=
  handles.val.length = decls.length ∧
    ∀ (i : Nat) (decl : Handle) (node : Output), decls[i]? = some decl → handles.val[i]? = some node →
      ∀ stem kind, api.output a node = .ok (stem, kind) → stem.val = decl.name.val

/-- All declarations in a fixed list have a successfully scanned singleton binding. -/
def Fixed : Prop :=
  ∀ {A Entry Input Output Auth Route S E : Type}
    {api : ast.Source A Entry Input Output Auth Route S E} {a : A}
    {entry body handles decls slots},
    api.emits a entry = .ok (.Outputs handles) →
    check.outputs.slots api a entry body = .ok (some slots) →
    Names api a handles decls →
    Current.RangeLayout decls id decls.length →
    OutputEnv.Scans api.SilInst a body decls

/-- A mixed list uses both singleton scans and the count scan at the range position. -/
def Mixed : Prop :=
  ∀ {A Entry Input Output Auth Route S E : Type}
    {api : ast.Source A Entry Input Output Auth Route S E} {a : A}
    {body handles decls range},
    ReaderOutputs.MixedSlots (check.outputs.OutputSlots.Insts.ValidatorCheckMixedReadSlot api)
      { a, body, handles } handles.len range →
    Names api a handles decls →
    Current.RangeLayout decls id range.val →
    (∀ (decl : Handle), decls[range.val]? = some decl →
      ∃ label pos init, Current.Generated decl.name "_output_count" label ∧
        ast.binding api.SilInst a body label .Int = .ok (some (pos, init))) →
    OutputEnv.Scans api.SilInst a body decls

end OutputScans
