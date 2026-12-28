import TermRunSpec
import RangeUseSpec

open Aeneas Aeneas.Std Validator TermRun

namespace IndexRun

/-- One contract and one range checker run for all reads at this point. -/
def Catalog {A T S E V : Type} (tree : check.terms.Tree A T S E) (a : A)
    (domain : Domain V) (dst : Eval E V) : Prop :=
  ∃ (Obs Observed Spawn Out F C Entry Input Output Auth Route : Type)
    (source : check.helpers.RangeSource A Obs Observed Spawn Out F C Entry Input Output Auth Route S E)
    (entries : Slice Entry) (contract : C),
    check.helpers.check source a entries contract = .ok true ∧
    RangeUse.Calls source.SyntaxInst tree a contract (fun e i => dst e (domain.num i))

/-- The relative index read by Sil is an in-range value of the source
operand. This is shared by cached reads, slots and dispatch receivers. -/
def Bounded {A T S E V : Type} (tree : check.terms.Tree A T S E) (a : A)
    (domain : Domain V) (src dst : Eval E V) (r : check.access.Range) (count : Int) : Prop :=
  ∀ {index relative hit q}, AccessSpec.CheckedIndex tree a r index relative hit →
    (∀ x y, hit.pair = some (x, y) → Preserves src dst x y) →
    dst relative (domain.num q) → 0 ≤ q ∧ q < count ∧ src index (domain.num q)

end IndexRun
