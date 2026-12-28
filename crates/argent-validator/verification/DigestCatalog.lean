import DigestCatalogSpec
import DigestDecl
import PackedPayload

open Aeneas Aeneas.Std Validator Inventory

namespace DigestCatalog

variable {A Obs Observed Spawn Out F C Entry Input Output Auth Route PS PE Ty S E D H : Type*}
    (api : check.inventory.Syntax A Obs Observed Spawn Out F C Entry Input Output Auth Route PS PE Ty S E)
    (a : A) (layout : check.helpers.DigestLayout D H) (d : D)

/-- The inventory and the digest checker inspect the same retained contract.
The former resolves each call. The latter checks its exact function slot. -/
theorem checked (contract : C) (entries : Slice Entry)
    (authored dispatch : Slice (alloc.vec.Vec U8))
    (inventory : check.inventory.check api a contract entries authored dispatch = .ok true)
    (helpers : check.helpers.check_digests api.helpersRangeSourceInst.SyntaxInst layout a d contract =
      .ok true) :
    Checked api a layout d contract := by
  obtain ⟨fs, read, _, calls⟩ := (Inventory.sound api a contract entries authored dispatch inventory).inventory
  refine ⟨fs, read, ?_⟩
  intro entry call site reserved
  obtain ⟨inEntry, unary, i, ⟨f, slot, named, _⟩, unique⟩ := calls entry call site reserved
  obtain ⟨state, result, path, decl, checkedBody⟩ :=
    DigestDecl.check_digests_sound api.helpersRangeSourceInst.SyntaxInst a layout d
      helpers read slot named reserved
  have packed := PackedPayload.digestPayloadSound checkedBody
  rw [decl.root] at packed
  refine ⟨inEntry, unary, i, f, state, result, path, slot, ?_, decl, packed⟩
  intro j g found label
  exact Classical.byContradiction fun diff => unique j g diff found label

end DigestCatalog
