import CurrentSpec

open Aeneas Aeneas.Std Validator
open outputs (Slot)

namespace ScanSlots

/-- The slot at this result position came from the corresponding
forward or reverse handle read. -/
def Read {R : Type*} (readerApi : check.mixed.ReadSlot R) (reader : R)
    (handles : Usize) (fromEnd : Bool) (j : Nat) (slot : Slot) : Prop :=
  ∃ index : Usize, index.val = (if fromEnd then handles.val - 1 - j else j) ∧
    readerApi.slot reader index fromEnd = .ok (some slot)

def Sound : Prop :=
  ∀ {R : Type*} {readerApi : check.mixed.ReadSlot R} {reader : R}
    {handles count : Usize} {fromEnd : Bool} {results : alloc.vec.Vec Slot},
    results.val.length = count.val →
    check.mixed.collect readerApi reader handles count fromEnd = .ok results →
    ∀ j : Nat, j < count.val →
      ∃ slot, results.val[j]? = some slot ∧ Read readerApi reader handles fromEnd j slot

/-- The output reader obtained the initializer from the exact generated
name for this source handle. -/
def OutputBinding {A Entry Input Output Auth Route S E : Type*}
    (api : ast.Source A Entry Input Output Auth Route S E) (a : A)
    (body : Slice S) (handles : Slice Output) (index : Usize) (fromEnd : Bool) (slot : Slot) : Prop :=
  ∃ (node : Output) (handle suffix : Slice U8) (kind : ast.Cardinality)
    (localName : alloc.vec.Vec U8) (pos : Usize) (init : E),
    handles.val[index.val]? = some node ∧ api.output a node = .ok (handle, kind) ∧
    suffix.val = Current.bytes "_output_idx" ∧ ast.generated handle suffix = .ok localName ∧
    ast.binding api.SilInst a body localName.deref .Int = .ok (some (pos, init)) ∧
    check.mixed.lookup api.SilInst a init fromEnd false = .ok (some slot)

end ScanSlots
