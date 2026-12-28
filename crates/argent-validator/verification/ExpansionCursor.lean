import ExpansionCursorSpec
import ReaderProof

open Aeneas Aeneas.Std Validator ReaderProof
open check.prelude.expansion (Expansion ExpansionWitness)

namespace ExpansionCursor

variable {A F C Entry Input Output Auth Route S E : Type}
    {api : check.prelude.Syntax A F C Entry Input Output Auth Route S E}
    {a : A} {contract : C} {func : F} {start stop : Usize}

private theorem increment {i next : Usize} (h : (i + 1#usize : Result Usize) = .ok next) :
    next.val = i.val + 1 := by
  have added := UScalar.add_equiv i 1#usize
  rw [h] at added
  exact added.2.1

/-- Each accepted iteration advances both the field and statement positions. -/
private theorem unpack {start : Usize} {x : Expansion} {size offset i : Usize} {body : Slice S}
    (inside : i.val ≤ x.fields.val.length)
    (ok : check.prelude.expansion.unpack_loop api a contract func start x size body offset i =
      .ok (some stop)) :
    stop.val + i.val = start.val + x.fields.val.length := by
  rw [check.prelude.expansion.unpack_loop.eq_def] at ok
  dsimp only at ok
  split at ok
  · rename_i room
    obtain ⟨_, _, ok⟩ := bindOk ok
    obtain ⟨_ | ⟨len, ty⟩, _, ok⟩ := bindOk ok <;> try solve | simp at ok
    obtain ⟨_, _, ok⟩ := bindOk ok
    split at ok
    · simp at ok
    obtain ⟨_, _, ok⟩ := bindOk ok
    obtain ⟨_ | init, _, ok⟩ := bindOk ok <;> try solve | simp at ok
    obtain ⟨_, _, ok⟩ := bindOk ok
    obtain ⟨_, _, ok⟩ := bindOk ok
    iterate 3
      obtain ⟨test, _, ok⟩ := bindOk ok
      cases test <;> try solve | simp at ok
    obtain ⟨next, step, ok⟩ := bindOk ok
    obtain ⟨j, add, more⟩ := bindOk ok
    have within : i.val < x.fields.val.length := room
    have index := increment add
    have count := unpack (x := x) (i := j) (by omega) more
    rw [index, increment step] at count
    omega
  · rename_i done
    have endIndex : ¬ i.val < x.fields.val.length := done
    split at ok
    · cases Option.some.inj (Result.ok_injective ok)
      omega
    · simp at ok
termination_by x.fields.val.length - i.val
decreasing_by rw [increment add]; omega

private theorem one {x : Expansion} {w : ExpansionWitness}
    (ok : check.prelude.expansion.one api a contract func start x w = .ok (some stop)) :
    stop.val = start.val + 1 + x.fields.val.length := by
  unfold check.prelude.expansion.one at ok
  obtain ⟨_, _, ok⟩ := bindOk ok
  -- Each rejected check returns none before the cursor is advanced.
  iterate 13
    obtain ⟨test, _, ok⟩ := bindOk ok
    cases test <;> try solve | simp at ok
  obtain ⟨next, step, ok⟩ := bindOk ok
  unfold check.prelude.expansion.unpack at ok
  obtain ⟨_, _, ok⟩ := bindOk ok
  have count := unpack (Nat.zero_le _) ok
  simpa [increment step] using count

private theorem loop {start : Usize} {xs : Slice Expansion} {ws : Slice ExpansionWitness} {i : Usize}
    (ok : check.prelude.expansion.expansion_loop api a contract func start xs ws i =
      .ok (some stop)) :
    stop.val = start.val + width (xs.val.drop i.val) := by
  rw [check.prelude.expansion.expansion_loop.eq_def] at ok
  dsimp only at ok
  split at ok
  · obtain ⟨x, read, ok⟩ := bindOk ok
    obtain ⟨_, _, ok⟩ := bindOk ok
    obtain ⟨_ | next, scanned, ok⟩ := bindOk ok <;> try solve | simp at ok
    obtain ⟨j, add, rest⟩ := bindOk ok
    obtain ⟨inside, item⟩ := List.getElem?_eq_some_iff.mp (sliceIndex read)
    rw [loop rest, increment add, one scanned, List.drop_eq_getElem_cons inside, item, width]
    omega
  · rename_i done
    have outside : ¬ i.val < xs.val.length := done
    cases Option.some.inj (Result.ok_injective ok)
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt outside), width, Nat.add_zero]
termination_by xs.val.length - i.val
decreasing_by rw [increment add]; omega

theorem sound : Sound := by
  intro A F C Entry Input Output Auth Route S E api a contract func start sources witnesses stop ok
  unfold check.prelude.expansion.expansion at ok
  obtain ⟨_, _, ok⟩ := bindOk ok
  dsimp only at ok
  split at ok
  · simp at ok
  split at ok
  · simp at ok
  simpa using loop ok

end ExpansionCursor
