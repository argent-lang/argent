import IndexRunSpec
import RangeUse

open Aeneas Aeneas.Std Validator TermRun

namespace IndexRun

theorem bounded {A Obs Observed Spawn Out F C Entry Input Output Auth Route T S E V : Type}
    {source : check.helpers.RangeSource A Obs Observed Spawn Out F C Entry Input Output Auth Route S E}
    {tree : check.terms.Tree A T S E} {a : A} {entries : Slice Entry} {contract : C}
    {domain : Domain V} {src dst : Eval E V} {r : check.access.Range} {count : Int}
    (checked : check.helpers.check source a entries contract = .ok true)
    (minimum : r.minimum.val ≤ count)
    (sem : RangeUse.Evaluation source.SyntaxInst tree a contract r count
      (fun e i => dst e (domain.num i))) :
    Bounded tree a domain src dst r count := by
  intro i relative hit q access compare run
  obtain ⟨lo, hi, arg, pair, actual⟩ :=
    RangeUse.sound source tree a entries contract checked access minimum sem run
  exact ⟨lo, hi, compare i arg pair _ actual⟩

end IndexRun
