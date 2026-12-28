import SpanFocusSpec
import SpanRun

open Aeneas Aeneas.Std Validator Statements ControlRun
open SpanRun (At part)

namespace SpanFocus

/-- Keep both segments of the original walk. Rechecking a shorter list
could change the checker context, including which locals are in scope. -/
private theorem cut {N X : Type} {xs : List N} {len : Nat}
    {checkStep : N → Usize → X → Usize → X → Usize → Prop}
    {start origin first i initial a j final b node} {n : Nat}
    (walk : BodySpec.Partition xs len checkStep i initial a j final b)
    (reached : At xs len checkStep start origin first i initial a)
    (within : i.val ≤ n ∧ n < j.val) (read : xs[n]? = some node) :
    ∃ pos : Usize, ∃ before lo after hi,
      pos.val = n ∧ At xs len checkStep start origin first pos before lo ∧
      checkStep node pos before lo after hi ∧ BodySpec.Span len lo hi ∧
      BodySpec.Partition xs len checkStep i initial a pos before lo ∧
      BodySpec.Partition xs len checkStep pos before lo j final b := by
  induction walk with
  | done => omega
  | @visit k next stop current mid last l r endPos x found inc checked rest ih =>
    by_cases here : k.val = n
    · subst n
      cases Option.some.inj (found.symm.trans read)
      exact ⟨k, current, l, mid, r, rfl, reached, checked.1, checked.2,
        .done .., .visit found inc checked rest⟩
    · obtain ⟨pos, before, lo, after, hi, index, atPos, hit, span, pre, tail⟩ :=
        ih (.next reached found inc checked.1 checked.2) ⟨by omega, within.2⟩
      exact ⟨pos, before, lo, after, hi, index, atPos, hit, span, .visit found inc checked pre, tail⟩

private theorem remaining {X : Type} (xs : Slice X) (i : Usize) :
    part xs.val i xs.len = xs.val.drop i.val := by
  unfold part
  apply List.take_of_length_le
  simp

theorem sound : Sound := by
  intro Node Static S E Ty V d entry sil step scope checkStep xs ys initial final n node st rt out
    steps walk read aligned run
  obtain ⟨i, before, lo, after, hi, index, atPos, hit, span, pre, tail⟩ :=
    cut walk (.here (start := 0#usize) (initial := initial) (cursor := 0#usize))
      ⟨Nat.zero_le _, (List.getElem?_eq_some_iff.mp read).1⟩ read
  obtain ⟨_, _, left⟩ := SpanRun.partition steps .here pre
  obtain ⟨_, _, right⟩ := SpanRun.partition steps atPos tail
  rw [remaining, remaining, index] at right
  simp [part, index] at left
  rw [← List.take_append_drop lo.val ys.val] at run
  rcases SpanRun.split run with ⟨r, prefixRun, suffixRun⟩ | ⟨_, impossible, _⟩
  · obtain ⟨_, prefixSource, same⟩ := left aligned prefixRun
    cases same with
    | next link =>
      obtain ⟨_, suffixSource, last⟩ := right link suffixRun
      cases last with
      | next finish =>
        exact ⟨i, before, lo, after, hi, _, r, _, index, atPos, hit, span,
          prefixSource, prefixRun, link, suffixSource, suffixRun, finish⟩
  · cases impossible

end SpanFocus
