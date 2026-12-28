import AccessSpec
import HelperSpec

open Aeneas Aeneas.Std Validator AccessSpec
open check.access (Matched Range)
open check.terms (Tree)

namespace RangeUse

variable {A T F C Entry Input Output Auth Route S E : Type}

/-- A successful helper call evaluates its arguments and executes a
visible function in this contract. This law is common to all ranges. -/
def Calls (api : check.helpers.Syntax A F C Entry Input Output Auth Route S E)
    (tree : Tree A T S E) (a : A) (contract : C) (eval : E → Int → Prop) : Prop :=
  ∀ {e x y q},
    Named tree a e .Call 2#usize (bytes check.helpers.RANGE_INDEX) →
    Child tree a e 0#usize x → Child tree a e 1#usize y → eval e q →
    ∃ (fs : Slice F) (j : Nat) (f : F) (k c : Int),
      api.astProgramInst.funcs a contract = .ok fs ∧ fs.val[j]? = some f ∧
      api.astProgramInst.func_name a f = .ok check.helpers.RANGE_INDEX ∧
      eval x k ∧ eval y c ∧ HelperSpec.invoke api a f k c = some q

/-- Local Sil rules at an index site. A successful call reads both operands
and invokes a function of that name in the calling contract. The rules give
no bounds for either the operands or the returned value. -/
structure Evaluation
    (api : check.helpers.Syntax A F C Entry Input Output Auth Route S E)
    (tree : Tree A T S E) (a : A) (contract : C)
    (r : Range) (count : Int) (eval : E → Int → Prop) : Prop where
  literal : ∀ {e k n}, Literal tree a e n → eval e k → k = n
  bound : ∀ {e c}, Named tree a e .Ident 0#usize (bytes r.count.slice) → eval e c → c = count
  call : Calls api tree a contract eval

/-- The retained index operand that the parent compares to the source
evaluates to the actual relative index. No successful read escapes the range. -/
def Sound : Prop :=
  ∀ {A Obs Observed Spawn Out F C Entry Input Output Auth Route T S E : Type}
    (source : check.helpers.RangeSource A Obs Observed Spawn Out F C Entry Input Output Auth Route S E)
    (tree : Tree A T S E) (a : A) (entries : Slice Entry) (contract : C)
    {r : Range} {index relative : E} {hit : Matched E} {count q : Int} {eval : E → Int → Prop},
    check.helpers.check source a entries contract = .ok true →
    CheckedIndex tree a r index relative hit →
    r.minimum.val ≤ count →
    Evaluation source.SyntaxInst tree a contract r count eval →
    eval relative q →
    0 ≤ q ∧ q < count ∧ ∃ retained, hit.pair = some (index, retained) ∧ eval retained q

end RangeUse
