import ConsumeShapeSpec
import ReaderProof

open Aeneas Aeneas.Std Validator ReaderProof
open Selection (Build)

namespace ConsumeShape

variable {b : Build} {xs : Slice b.Input} {chosen : Usize}

private theorem scanned {r i : Usize} (previous : r = xs.len ∨ r.val < i.val)
    (loop : check.peers.unique_range_loop b.api.SourceInst b.reader xs r i = .ok (chosen, xs.len)) :
    (r = xs.len → i.val ≤ chosen.val) ∧ (r ≠ xs.len → chosen = r) ∧ chosen.val ≤ xs.val.length ∧
    ∀ j input, i.val ≤ j → xs.val[j]? = some input →
      ∃ handle, b.api.SourceInst.input b.reader input =
        .ok (handle, if j = chosen.val then .Range else .One) := by
  rw [check.peers.unique_range_loop.eq_def] at loop
  by_cases inside : i.val < xs.val.length
  · rw [ite_eq_left (show i < xs.len from inside)] at loop
    obtain ⟨input, found, loop⟩ := bindOk loop
    have indexed := sliceIndex found
    obtain ⟨flag, isRange, loop⟩ := bindOk loop
    unfold check.peers.is_range at isRange
    obtain ⟨⟨handle, card⟩, read, equal⟩ := bindOk isRange
    have next {n : Usize} (add : (i + 1#usize) = Result.ok n) : n.val = i.val + 1 := by
      have inc := UScalar.add_equiv i (1#usize)
      rw [add] at inc
      exact inc.2.1
    cases card <;> simp [ast.Cardinality.Insts.CoreCmpPartialEqCardinality.eq,
      ast.Cardinality.read_discriminant] at equal <;> subst flag <;> simp only [Bool.false_eq_true, ite_false, ite_true] at loop
    · obtain ⟨n, add, later⟩ := bindOk loop
      have valEq := next add
      obtain ⟨ahead, kept, size, rest⟩ :=
        scanned (r := r) (i := n) (by rcases previous with h | h; exact .inl h; exact .inr (by omega)) later
      have different : i.val ≠ chosen.val := by
        by_cases absent : r = xs.len
        · have := ahead absent
          omega
        · have earlier := previous.resolve_left absent
          rw [kept absent]
          omega
      refine ⟨fun h => by have := ahead h; omega, kept, size, ?_⟩
      intro j elt le hit
      by_cases same : j = i.val
      · subst j
        cases Option.some.inj (hit.symm.trans indexed)
        exact ⟨handle, by simpa [different] using read⟩
      · exact rest _ _ (by omega) hit
    · have ne : i ≠ xs.len := fun eq => by rw [eq] at inside; exact (Nat.lt_irrefl _) inside
      by_cases free : r = xs.len
      · subst r
        simp at loop
        obtain ⟨n, add, later⟩ := bindOk loop
        have valEq := next add
        obtain ⟨_, eq, size, rest⟩ := scanned (i := n) (r := i) (.inr (by omega)) later
        have actual := eq ne
        subst chosen
        refine ⟨fun _ => Nat.le_refl _, fun h => (h rfl).elim, size, ?_⟩
        intro j elt le hit
        by_cases same : j = i.val
        · subst j
          cases Option.some.inj (hit.symm.trans indexed)
          exact ⟨handle, by simpa using read⟩
        · exact rest _ _ (by omega) hit
      · simp [free, ne] at loop
  · rw [ite_eq_right (show ¬ i < xs.len from inside)] at loop
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective loop)
    have len : xs.len.val = xs.val.length := rfl
    refine ⟨fun eq => by rw [eq], fun _ => rfl, ?_, ?_⟩
    · rcases previous with eq | lt
      · rw [eq]; exact Nat.le_refl _
      · omega
    · intro j input le hit
      rw [List.getElem?_eq_none (by omega)] at hit
      contradiction
termination_by xs.val.length - i.val
decreasing_by all_goals omega

theorem sound : Sound := by
  intro b t entries resolved k readers origin coordinated
  obtain ⟨kind, xs, inputs, nonempty⟩ := coordinated
  have accepted := origin.gate.peers
  rw [readers.program] at accepted
  have leader : ast.Kind.Insts.CoreCmpPartialEqKind.eq .Leader .Delegate = .ok false := by
    simp [ast.Kind.Insts.CoreCmpPartialEqKind.eq, ast.Kind.read_discriminant]
  have notEmpty : core.slice.Slice.is_empty xs = .ok false := by
    simp [core.slice.Slice.is_empty, Slice.length, nonempty]
  unfold check.peers.check at accepted
  simp only [inputs, kind, leader, notEmpty, bind_ok, Bool.false_eq_true, ↓reduceIte] at accepted
  obtain ⟨_, _, accepted⟩ := bindOk accepted
  obtain ⟨bind, _, accepted⟩ := bindOk accepted
  cases bind with
  | none => simp at accepted
  | some pair =>
    obtain ⟨_, _⟩ := pair
    simp only [lift, bind_ok] at accepted
    obtain ⟨operand, _, accepted⟩ := bindOk accepted
    cases operand
    case' some => obtain ⟨_, _, accepted⟩ := bindOk accepted
    all_goals
      obtain ⟨range, read, accepted⟩ := bindOk accepted
      cases range with
      | none => simp at accepted
      | some r =>
        have selected := read
        unfold check.peers.unique_range at read
        obtain ⟨⟨chosen, stop⟩, loop, result⟩ := bindOk read
        change (if stop = xs.len then Result.ok (some chosen) else Result.ok none) = Result.ok (some r) at result
        split at result
        · rename_i finished
          subst stop
          cases Option.some.inj (Result.ok_injective result)
          obtain ⟨_, _, size, shape⟩ := scanned (b := b) (.inl rfl) loop
          refine ⟨xs, ?_⟩
          rcases Nat.lt_or_eq_of_le size with inside | last
          · exact .inr ⟨_, kind, inputs, inside, selected, fun j item => shape j item (by simp)⟩
          · refine .inl ⟨kind, inputs, nonempty, ?_⟩
            intro j item hit
            obtain ⟨handle, named⟩ := shape j item (by simp) hit
            have room := (List.getElem_of_getElem? hit).choose
            exact ⟨handle, by simpa [last, room.ne] using named⟩
        · simp at result

end ConsumeShape
