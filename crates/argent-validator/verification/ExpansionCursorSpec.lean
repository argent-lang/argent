import Validator

open Aeneas Aeneas.Std Validator
open check.prelude.expansion (Expansion)

namespace ExpansionCursor

/-- One digest check and one local declaration for each unpacked field.
Widths here count retained statements, not payload bytes. -/
def width : List Expansion → Nat
  | [] => 0
  | x :: xs => 1 + x.fields.val.length + width xs

/-- Success consumes exactly the expected number of statements. This
includes an empty list and rules out a jump into an earlier section. -/
def Sound : Prop :=
  ∀ {A F C Entry Input Output Auth Route S E : Type}
    {api : check.prelude.Syntax A F C Entry Input Output Auth Route S E}
    {a contract func start sources witnesses stop},
    check.prelude.expansion.expansion api a contract func start sources witnesses = .ok (some stop) →
    stop.val = start.val + width sources.val

end ExpansionCursor
