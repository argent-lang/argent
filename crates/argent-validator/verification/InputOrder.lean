import InputOrderSpec

open LedgerProjection

namespace InputOrder

theorem mem_iff {α : Type} {inputs : List (Option α)} {i : Nat} :
    i ∈ indices inputs ↔ ∃ value, inputs[i]?.join = some value := by
  induction inputs generalizing i with
  | nil => simp [indices]
  | cons slot rest ih =>
    cases slot <;> cases i <;> simp [indices, ← ih]

theorem increasing {α : Type} (inputs : List (Option α)) :
    (indices inputs).Pairwise (· < ·) := by
  induction inputs with
  | nil => exact .nil
  | cons slot rest ih =>
    have shifted : ((indices rest).map Nat.succ).Pairwise (· < ·) :=
      List.Pairwise.map Nat.succ (fun _ _ ordered => Nat.succ_lt_succ ordered) ih
    cases slot with
    | none => exact shifted
    | some _ =>
      refine .cons ?_ shifted
      intro i found
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp found
      exact Nat.succ_pos p

theorem sound : Sound := by
  intro t i coin spent
  have tracked : i ∈ indices t.inputs := mem_iff.mpr ⟨coin, spent⟩
  obtain ⟨p, found⟩ := List.mem_iff_getElem?.mp tracked
  have distinct : (indices t.inputs).Nodup := (increasing t.inputs).imp Nat.ne_of_lt
  refine ⟨p, found, ?_⟩
  intro q matched
  obtain ⟨inside, _⟩ := List.getElem_of_getElem? matched
  exact (distinct.getElem?_inj inside).mp (matched.trans found.symm)

private theorem lookup_lt {α : Type} {inputs : List (Option α)} {p q i j : Nat}
    (first : (indices inputs)[p]? = some i) (second : (indices inputs)[q]? = some j)
    (order : p < q) : i < j := by
  obtain ⟨left, sameLeft⟩ := List.getElem_of_getElem? first
  obtain ⟨right, sameRight⟩ := List.getElem_of_getElem? second
  have ordered := (List.pairwise_iff_getElem.mp (increasing inputs)) p q left right order
  simpa only [sameLeft, sameRight] using ordered

/-- Relative position zero is the first tracked input by absolute index. -/
theorem first_iff {t : Transaction} {i : Nat} :
    (indices t.inputs)[0]? = some i ↔
      (∃ coin, spentAt t i = some coin) ∧ ∀ {j : Nat}, j < i → spentAt t j = none := by
  constructor
  · intro first
    refine ⟨mem_iff.mp (List.mem_of_getElem? first), ?_⟩
    intro j earlier
    cases atJ : spentAt t j with
    | none => rfl
    | some coin =>
      obtain ⟨p, atP, _⟩ := sound atJ
      cases p with
      | zero =>
        have same := Option.some.inj (atP.symm.trans first)
        omega
      | succ p =>
        have ordered := lookup_lt first atP (Nat.succ_pos p)
        omega
  · rintro ⟨⟨coin, spent⟩, earlier⟩
    obtain ⟨p, atP, _⟩ := sound spent
    cases p with
    | zero => exact atP
    | succ p =>
      obtain ⟨inside, _⟩ := List.getElem_of_getElem? atP
      have nonempty : 0 < (indices t.inputs).length := by omega
      have head := List.getElem?_eq_getElem nonempty
      have ordered := lookup_lt head atP (Nat.succ_pos p)
      obtain ⟨_, tracked⟩ := mem_iff.mp (List.mem_of_getElem? head)
      change spentAt t _ = _ at tracked
      rw [earlier ordered] at tracked
      contradiction

end InputOrder
