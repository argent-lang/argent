import SpanRunSpec

open Aeneas Aeneas.Std Validator Statements ControlRun
open FrameRun (State Related)
open SpanRun (At Steps Sequence)

namespace SpanFocus

/-- A source index and the corresponding retained cursor need not be
equal. Empty markers and multi-statement operations both occur. The
prefixes and remainders meet at one pair of related stores. -/
def Sound : Prop :=
  ∀ {Node Static S E Ty V : Type} {d : View S E Ty} {entry : Bool}
    {sil : Machine S Bytes V} {step : SpanRun.Action Node V}
    {scope : Static → check.values.Scope}
    {checkStep : Node → Usize → Static → Usize → Static → Usize → Prop}
    {xs : Slice Node} {ys : Slice S} {initial final} {n : Nat} {node st rt out},
    Steps d entry sil step scope checkStep xs.val ys.val 0#usize initial 0#usize →
    BodySpec.Partition xs.val ys.val.length checkStep
      0#usize initial 0#usize xs.len final ys.len →
    xs.val[n]? = some node → Related (scope initial) st rt →
    Run d entry sil (.sequence ys.val) rt (.next out) →
    ∃ i : Usize, ∃ before lo after hi l r post,
      i.val = n ∧
      At xs.val ys.val.length checkStep 0#usize initial 0#usize i before lo ∧
      checkStep node i before lo after hi ∧ BodySpec.Span ys.val.length lo hi ∧
      Sequence step (xs.val.take n) st (.next l) ∧
      Run d entry sil (.sequence (ys.val.take lo.val)) rt (.next r) ∧
      Related (scope before) l r ∧
      Sequence step (xs.val.drop n) l (.next post) ∧
      Run d entry sil (.sequence (ys.val.drop lo.val)) r (.next out) ∧
      Related (scope final) post out

end SpanFocus
