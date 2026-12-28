import Semantics

open Aeneas Aeneas.Std Aeneas.Std.WP Validator

namespace Matching

universe u v w x y
variable {D I O Auth Route : Type*}
variable {A : Type u} {F : Type v} {C : Type w} {S : Type x} {E : Type y}

-- Before a duplicate is found, the accumulator describes the whole prefix.
private def TracksMatches (matchingIndex : Nat → Prop) (found : Option Usize) (stop : Nat) : Prop :=
  ∀ j, found.map (fun index => index.val) = some j ↔ j < stop ∧ matchingIndex j

private theorem skipNonmatch {matchingIndex : Nat → Prop} {found : Option Usize} {i : Nat}
    (tracks : TracksMatches matchingIndex found i) (miss : ¬ matchingIndex i) :
    TracksMatches matchingIndex found (i + 1) := by
  intro j
  rw [tracks]
  constructor
  · exact fun ⟨hj, hm⟩ => ⟨by omega, hm⟩
  · intro ⟨hj, hm⟩
    have hne : j ≠ i := fun h => miss (h ▸ hm)
    exact ⟨by omega, hm⟩

private theorem firstMatch {matchingIndex : Nat → Prop} {i : Usize}
    (tracks : TracksMatches matchingIndex none i.val) (hit : matchingIndex i.val) :
    TracksMatches matchingIndex (some i) (i.val + 1) := by
  intro j
  simp only [Option.map_some, Option.some.injEq]
  constructor
  · rintro rfl
    exact ⟨by omega, hit⟩
  · intro ⟨hj, hm⟩
    have noEarlier : ¬ j < i.val := by
      intro earlier
      have bad := (tracks j).mpr ⟨earlier, hm⟩
      simp at bad
    omega

private theorem duplicate {matchingIndex : Nat → Prop} {found i : Usize}
    (tracks : TracksMatches matchingIndex (some found) i.val) (hit : matchingIndex i.val) :
    ∀ j, ¬ SoleMatch matchingIndex j := by
  obtain ⟨earlier, hitEarlier⟩ := (tracks found.val).mp rfl
  intro j ⟨_, sole⟩
  have h1 := sole found.val hitEarlier
  have h2 := sole i.val hit
  omega

private theorem sameBytes (a b : Slice U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b
      ⦃ yes => yes = true ↔ a = b ⦄ := by
  apply core.slice.cmp.PartialEqSlice.eq_homo_spec
  intro x y
  simp [spec_ok]

private theorem scanUnique (api : ast.Program A F C D I O Auth Route S E) (a : A)
    (isEntry : F → Bool) (funcName : F → Slice U8)
    (hEntry : ∀ f, api.entrypoint a f = .ok (isEntry f))
    (hName : ∀ f, api.func_name a f = .ok (funcName f))
    (wanted : Slice U8) (funcs : Slice F) (found : Option Usize) (i : Usize)
    (tracks : TracksMatches (MatchesAt isEntry funcName wanted funcs) found i.val) :
    check.matching.unique_loop api a wanted funcs found i
      ⦃ result => ∀ j, result.map (fun index => index.val) = some j ↔
        SoleMatch (MatchesAt isEntry funcName wanted funcs) j ⦄ := by
  generalize hp : funcs.val.length - i.val = remaining
  induction remaining generalizing i found with
  | zero =>
    have done : ¬ i < funcs.len := by
      change ¬i.val < funcs.val.length
      omega
    rw [check.matching.unique_loop.eq_def, ite_eq_right done, spec_ok]
    intro j
    constructor
    · intro present
      refine ⟨((tracks j).mp present).2, ?_⟩
      intro k hk
      have bound : k < funcs.val.length := by
        obtain ⟨bound, _⟩ := hk
        exact bound
      have other := (tracks k).mpr ⟨by omega, hk⟩
      exact Option.some.inj (other.symm.trans present)
    · intro ⟨hit, _⟩
      have bound : j < funcs.val.length := by
        obtain ⟨bound, _⟩ := hit
        exact bound
      exact (tracks j).mpr ⟨by omega, hit⟩
  | succ remaining ih =>
    have hi : i.val < funcs.val.length := by omega
    rw [check.matching.unique_loop.eq_def, ite_eq_left (show i < funcs.len from hi)]
    apply spec_bind (Slice.index_usize_spec funcs i hi)
    intro f hf
    simp only [hEntry, hName, bind_ok]
    have atIndex : MatchesAt isEntry funcName wanted funcs i.val ↔
        isEntry f = true ∧ funcName f = wanted := by
      simp [MatchesAt, hi, hf]
    have inc : i.val + (1#usize).val ≤ Usize.max := by
      have max : funcs.val.length ≤ Usize.max := by scalar_tac
      simp
      omega
    split
    · rename_i entry
      apply spec_bind (sameBytes (funcName f) wanted)
      intro equal bytes
      split
      · rename_i yes
        have hit := atIndex.mpr ⟨entry, bytes.mp yes⟩
        cases found with
        | none =>
          apply spec_bind (Usize.add_spec inc)
          intro next hnext
          simp at hnext
          apply ih (tracks := hnext ▸ firstMatch tracks hit)
          omega
        | some prev =>
          rw [spec_ok]
          intro j
          simp [duplicate tracks hit j]
      · rename_i no
        have miss : ¬ MatchesAt isEntry funcName wanted funcs i.val :=
          fun hit => no (bytes.mpr (atIndex.mp hit).2)
        apply spec_bind (Usize.add_spec inc)
        intro next hnext
        simp at hnext
        apply ih (tracks := hnext ▸ skipNonmatch tracks miss)
        omega
    · rename_i noEntry
      have miss : ¬ MatchesAt isEntry funcName wanted funcs i.val :=
        fun hit => noEntry (atIndex.mp hit).1
      apply spec_bind (Usize.add_spec inc)
      intro next hnext
      simp at hnext
      apply ih (tracks := hnext ▸ skipNonmatch tracks miss)
      omega

/-- With a stable reader, the generated scan returns an index exactly when
that index identifies the sole entrypoint with the requested name. The
postcondition also characterizes rejection when there are zero or multiple
matches. -/
theorem uniqueSpec (api : ast.Program A F C D I O Auth Route S E) (a : A) (contract : C)
    (funcs : Slice F) (isEntry : F → Bool) (funcName : F → Slice U8)
    (hFuncs : api.funcs a contract = .ok funcs)
    (hEntry : ∀ f, api.entrypoint a f = .ok (isEntry f))
    (hName : ∀ f, api.func_name a f = .ok (funcName f))
    (wanted : Slice U8) :
    check.matching.unique api a contract wanted ⦃ result =>
      ∀ j, result.map (fun index => index.val) = some j ↔
        SoleMatch (MatchesAt isEntry funcName wanted funcs) j ⦄ := by
  unfold check.matching.unique
  simp only [hFuncs, bind_ok]
  apply scanUnique api a isEntry funcName hEntry hName
  intro j
  simp

private theorem scanCount (api : ast.Program A F C D I O Auth Route S E) (a : A) (isEntry : F → Bool)
    (hEntry : ∀ f, api.entrypoint a f = .ok (isEntry f))
    (funcs : Slice F) (total i : Usize) (bounded : total.val ≤ i.val) :
    check.matching.count_loop api a funcs total i ⦃ result =>
      result.val = total.val + (funcs.val.drop i.val).countP isEntry ⦄ := by
  generalize hp : funcs.val.length - i.val = remaining
  induction remaining generalizing total i with
  | zero =>
    have done : ¬ i < funcs.len := by
      change ¬i.val < funcs.val.length
      omega
    rw [check.matching.count_loop.eq_1, ite_eq_right done, spec_ok,
      List.drop_eq_nil_of_le (by omega)]
    simp
  | succ remaining ih =>
    have hi : i.val < funcs.val.length := by omega
    have max : funcs.val.length ≤ Usize.max := by scalar_tac
    rw [check.matching.count_loop.eq_1, ite_eq_left (show i < funcs.len from hi)]
    apply spec_bind (Slice.index_usize_spec funcs i hi)
    intro f hf
    simp only [hEntry, bind_ok]
    have updated : (if isEntry f then total + 1#usize else Result.ok total)
        ⦃ nextTotal => nextTotal.val = total.val + (if isEntry f then 1 else 0) ⦄ := by
      split
      · have fits : total.val + (1#usize).val ≤ Usize.max := by simp; omega
        simpa using Usize.add_spec fits
      · simp [spec_ok]
    apply spec_bind updated
    intro nextTotal hTotal
    have inc : i.val + (1#usize).val ≤ Usize.max := by simp; omega
    apply spec_bind (Usize.add_spec inc)
    intro next hnext
    simp at hnext
    have nextBounded : nextTotal.val ≤ next.val := by
      split at hTotal <;> omega
    apply spec_mono (ih nextTotal next nextBounded (by omega))
    intro result hResult
    rw [List.drop_eq_getElem_cons hi, List.countP_cons, ← hf, hResult, hTotal, hnext]
    omega

/-- The generated counter equals the number of entrypoint declarations. -/
theorem countSpec (api : ast.Program A F C D I O Auth Route S E) (a : A) (contract : C)
    (funcs : Slice F) (isEntry : F → Bool)
    (hFuncs : api.funcs a contract = .ok funcs)
    (hEntry : ∀ f, api.entrypoint a f = .ok (isEntry f)) :
    check.matching.count api a contract ⦃ result => result.val = funcs.val.countP isEntry ⦄ := by
  unfold check.matching.count
  simp only [hFuncs, bind_ok]
  simpa using scanCount api a isEntry hEntry funcs 0#usize 0#usize (Nat.le_refl _)

end Matching
