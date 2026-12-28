import WirePairSpec

open Aeneas Aeneas.Std Validator
open check.codec (Method)

namespace FrameSelector

/-- The first push byte determines the number of length bytes following it.
The adapter supplies this shape. No comparison of method IDs is assumed. -/
def Header (m : Method) : Prop :=
  ∃ op tail, m.push_header.val = op :: tail ∧ op ≠ 0#u8 ∧ op.val ≤ 78 ∧
    tail.length = (if op.val ≤ 75 then 0 else if op.val = 76 then 1 else if op.val = 77 then 2 else 4)

/-- A successful read and a service frame on the selected script agree
on the entire push header and the 32-byte selector. The application
still supplies the interpretation of a shared selector. -/
def Sound : Prop :=
  ∀ {V : Type} {wire : WireValue.Codec V} {caller server : Method} {script bus args result},
    Header caller → Header server →
    WireReader.Observed wire caller script args result → WirePair.Frame server script bus →
    caller.push_header.val = server.push_header.val ∧
      caller.method_id.val = server.method_id.val

end FrameSelector
