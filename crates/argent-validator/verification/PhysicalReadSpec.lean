import PhysicalSpanSpec

open Lineage (Actor Bytes Fields Plan)
open PhysicalSpan (Field)

namespace PhysicalRead

/-- Byte position of the field's payload within the physical state span. -/
def offset (layout : List Field) (i : Nat) (field : Field) : Nat :=
  PhysicalSpan.width (layout.take i) + (PhysicalSpan.pushHeader field.packed_len.val).length

/-- The input reader takes the fixed payload substring of each generated
field. It uses the header length without inspecting the header bytes. -/
def fields (layout : List Field) (state : Bytes) : Fields := fun i => do
  let field ← layout[i]?
  if PhysicalSpan.generated field then
    some ((state.drop (offset layout i field)).take field.packed_len.val)
  else none

/-- In the redeem script, state offsets start immediately after the frame prefix. -/
def scriptFields (p : Plan) (actor : Actor) (layout : List Field) (script : Bytes) : Fields :=
  fields layout (script.drop (p.frame actor).pre.length)

def Sound : Prop :=
  ∀ {layout : List Field} {state : Bytes} {actual : Fields},
    PhysicalSpan.decode layout state = some actual → fields layout state = actual

end PhysicalRead
