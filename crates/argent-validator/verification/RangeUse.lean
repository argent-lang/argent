import RangeUseSpec
import Access
import Helpers

open Aeneas Aeneas.Std Validator AccessSpec

namespace RangeUse

theorem sound : Sound := by
  intro A Obs Observed Spawn Out F C Entry Input Output Auth Route T S E
    source tree a entries contract r index relative hit count q eval accepted checked minimum sem run
  rcases checked with ⟨n, guaranteed, literal, pair, _⟩ |
    ⟨arg, size, _, called, first, second, binding, pair, _⟩
  · obtain rfl := sem.literal literal run
    have bounds := Access.guaranteed_in_range guaranteed minimum
    exact ⟨bounds.1, bounds.2, relative, pair, run⟩
  · have label : bytes check.helpers.RANGE_INDEX = spelling "gen__checked_range_index" := by
      rw [check.helpers.RANGE_INDEX]
      rfl
    obtain ⟨fs, j, f, k, c, read, slot, named, x, y, value⟩ :=
      sem.call (label ▸ called) first second run
    obtain rfl := sem.bound binding y
    have checkedFn := Helpers.selected a source entries contract accepted read slot named
    rw [Helpers.invocation source.SyntaxInst a checkedFn k c] at value
    split at value
    next bounds =>
      obtain rfl := Option.some.inj value
      exact ⟨bounds.1, bounds.2, arg, pair, x⟩
    next => contradiction

end RangeUse
