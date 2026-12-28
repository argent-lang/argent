import StatementsSpec
import TermRunSpec

open Aeneas Aeneas.Std Validator Statements TermRun
open Validator.check.values (Scope)

namespace Arguments

variable {S E Ty V : Type} (d : View S E Ty)

/-- Read operands in order until the first absent operand. A failed read,
an unevaluated operand or an overflowing successor gives no result. -/
inductive From (eval : Eval E V) (stmt : S) : Usize → List V → Prop where
  | stop : d.operand stmt i = .ok none → From eval stmt i []
  | next {i j : Usize} : d.operand stmt i = .ok (some e) → eval e value →
      j.val = i.val + 1 → From eval stmt j tail → From eval stmt i (value :: tail)

def Read (eval : Eval E V) (stmt : S) (args : List V) : Prop :=
  From d eval stmt 0#usize args

/-- The value to bind in a unary source call to either nominal builtin.
The argument is evaluated before applying the partial byte[32] conversion. -/
def Bind (src : Eval E V) (cast32 : V → Option V) (stmt : S) (out : V) : Prop :=
  ∃ spelling site arg, d.command stmt = .ok (.Bind spelling 1#usize 1#usize) ∧
    d.call stmt = .ok (some (spelling, site)) ∧
    (spelling = check.values.COV_ID ∨ spelling = check.values.P2SH) ∧
    d.binding site .Call = .ok .Builtin ∧ Read d src stmt [arg] ∧ cast32 arg = some out

/-- The nominal rewrite reads just the first operand and modifier.
The command reader reports the end of the operands and the same callee
as the call reader. Variable modifiers are contiguous, and call operands
are positional. A successful retained byte[32] call converts its child. -/
structure Laws (dst : Eval E V) (cast32 : V → Option V) : Prop where
  endpoint : ∀ {stmt cmd}, d.command stmt = .ok cmd → d.operand stmt (shape cmd).2.1 = .ok none
  callee : ∀ {stmt spelling n m label site}, d.command stmt = .ok (.Bind spelling n m) →
    d.call stmt = .ok (some (label, site)) → spelling = label
  modifiers : ∀ {stmt}, d.command stmt = .ok (.Let true) →
    d.modifier stmt 0#usize = .ok none → ∀ i, d.modifier stmt i = .ok none
  positional : ∀ {e h i label arg}, d.head e = .ok h → h.kind = .Call →
    d.child e i = .ok (some (label, arg)) → label.val = []
  target : ∀ {e h label child out}, d.head e = .ok h → h.kind = .Call →
    h.name = check.values.BYTE32 → h.arity = 1#usize →
    d.child e 0#usize = .ok (some (label, child)) → label.val = [] → dst e out →
    ∃ arg, dst child arg ∧ cast32 arg = some out

end Arguments
