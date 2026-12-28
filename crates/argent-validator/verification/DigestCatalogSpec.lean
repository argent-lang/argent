import DigestDeclSpec
import PackedPayloadSpec

open Aeneas Aeneas.Std Validator Inventory

namespace DigestCatalog

variable {A Obs Observed Spawn Out F C Entry Input Output Auth Route PS PE Ty S E D H : Type*}
    (api : check.inventory.Syntax A Obs Observed Spawn Out F C Entry Input Output Auth Route PS PE Ty S E)
    (a : A) (layout : check.helpers.DigestLayout D H) (d : D)

local notation "reader" => api.helpersRangeSourceInst.SyntaxInst

/-- A call selects a single slot. Its body returns the hash of the fields
in the layout selected by that very name, starting at the parameter. -/
def Resolved (fs : Slice F) (label : Slice U8) : Prop :=
  ∃ (i : Nat) (f : F) (state : H) (result : PE) (path : Slice (alloc.vec.Vec U8)),
    fs.val[i]? = some f ∧
    (∀ j g, fs.val[j]? = some g → (program api).func_name a g = .ok label → j = i) ∧
    DigestDeclSpec.Declaration reader a layout d f label state result path ∧
    PackedPayload.Hash (program api).SourceInst.SilInst layout a d state
      [DigestDeclSpec.parameterName label] result

def Checked (contract : C) : Prop :=
  ∃ fs, (program api).funcs a contract = .ok fs ∧
    ∀ entry (call : Call), CallSite api a contract fs entry call → DigestName call.1 →
      entry = true ∧ call.2 = 1#usize ∧ Resolved api a layout d fs call.1

end DigestCatalog
