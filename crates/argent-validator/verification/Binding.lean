import Semantics

open Aeneas Aeneas.Std Aeneas.Std.WP Validator

namespace Binding

variable {A S E : Type*}

private theorem bindOk {m : Result α} {f : α → Result β} {y : β}
    (h : Aeneas.Std.bind m f = .ok y) : ∃ x, m = .ok x ∧ f x = .ok y := by
  cases m <;> simp_all

private theorem specReturn {m : Result α} {p : α → Prop} (h : m ⦃ x => p x ⦄) :
    ∃ x, m = .ok x ∧ p x := by
  cases m <;> simp_all

private theorem byteEq (left right : Slice U8)
    (h : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 left right = .ok true) :
    left = right := by
  have spec := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 left right
    (fun _ _ => by simp [spec_ok])
  rw [h] at spec
  exact ((spec_ok _).mp spec).mp rfl

private theorem typeEq (left right : ast.Ty) (h : ast.same_type left right = .ok true) :
    left = right := by
  cases left <;> cases right <;> simp_all [ast.same_type]
  scalar_tac

variable (api : ast.Sil A S E) (a : A) (body : Slice S) (id : Slice U8) (ty : ast.Ty)

private def Scanned (stop : Nat) (found : Option Usize) : Prop :=
  (∀ p, found = some p → ∃ s init, body.val[p.val]? = some s ∧
    api.stmt a s = .ok (.Let id ty (some init))) ∧
  ∀ j s, j < stop → body.val[j]? = some s →
    (∀ p, found = some p → j ≠ p.val) → ast.preserves api a s id = .ok true

private theorem scan (i : Usize) (found : Option Usize) (position : Usize)
    (prior : Scanned api a body id ty i.val found)
    (h : ast.binding_position_loop api a body id ty found i = .ok (some position)) :
    ∃ init, Matches api a body id ty position init := by
  rw [ast.binding_position_loop.eq_def] at h
  by_cases hi : i.val < body.val.length
  · rw [ite_eq_left (show i < body.len from hi)] at h
    obtain ⟨s, index, elem⟩ := specReturn (Slice.index_usize_spec body i hi)
    have atIndex : body.val[i.val]? = some s := by
      simp [List.getElem?_eq_getElem hi, elem]
    have room : i.val + (1#usize).val ≤ Usize.max := by
      have bound : body.val.length ≤ Usize.max := by scalar_tac
      simp
      omega
    obtain ⟨next, add, nextVal⟩ := specReturn (Usize.add_spec room)
    rw [index, bind_ok] at h
    obtain ⟨safe, preserved, h⟩ := bindOk h
    cases safe with
    | true =>
      simp only [ite_true, add, bind_ok] at h
      apply scan next found position _ h
      refine ⟨prior.1, ?_⟩
      intro j t inPrefix atJ other
      by_cases hj : j < i.val
      · exact prior.2 j t hj atJ other
      · have : j = i.val := by simp at nextVal; omega
        subst j
        have : t = s := Option.some.inj (atJ.symm.trans atIndex)
        subst t
        exact preserved
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h
      obtain ⟨view, read, h⟩ := bindOk h
      cases view <;> simp only [Result.ok.injEq, reduceCtorEq] at h
      rename_i bytes actual value
      cases value <;> simp only [Result.ok.injEq, reduceCtorEq] at h
      rename_i init
      obtain ⟨nameMatches, comparedName, h⟩ := bindOk h
      cases nameMatches <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, Result.ok.injEq, reduceCtorEq] at h
      have nameEq := byteEq bytes id comparedName
      obtain ⟨typeMatches, comparedType, h⟩ := bindOk h
      cases typeMatches <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, Result.ok.injEq, reduceCtorEq] at h
      have tyEq := typeEq actual ty comparedType
      cases found <;> simp [core.option.Option.is_some, add, bind_ok] at h
      apply scan next (some i) position _ h
      constructor
      · intro p hp
        have := Option.some.inj hp
        subst p bytes actual
        exact ⟨s, init, atIndex, read⟩
      · intro j t inPrefix atJ other
        have hj := other i rfl
        apply prior.2 j t _ atJ (by simp)
        simp at nextVal
        omega
  · rw [ite_eq_right (show ¬ i < body.len from hi), Result.ok.injEq] at h
    have foundEq := h
    obtain ⟨s, init, atIndex, read⟩ := prior.1 position foundEq
    refine ⟨init, ⟨s, atIndex, read⟩, ?_⟩
    intro j t atJ other
    have hj : j < body.val.length := by
      by_contra past
      have missing := List.getElem?_eq_none (l := body.val) (i := j) (by omega)
      rw [missing] at atJ
      contradiction
    exact prior.2 j t (by omega) atJ (by simpa [foundEq] using other)
termination_by body.val.length - i.val
decreasing_by all_goals simp at nextVal; omega

/-- A successful call returning a binding identifies the top-level let and
its initializer. All other statements pass the preservation check. The
claim uses the same statement-reader function throughout, as required by
the Rust reader contract. -/
theorem sound (position : Usize) (init : E)
    (h : ast.binding api a body id ty = .ok (some (position, init))) :
    Matches api a body id ty position init := by
  unfold ast.binding at h
  obtain ⟨found, searched, h⟩ := bindOk h
  cases found with
  | none => simp only [Result.ok.injEq, reduceCtorEq] at h
  | some p =>
    obtain ⟨value, ⟨s, atIndex, read⟩, rest⟩ :=
      scan api a body id ty 0#usize none p (by simp [Scanned]) searched
    have hi : p.val < body.val.length := by
      by_contra past
      rw [List.getElem?_eq_none (by omega)] at atIndex
      contradiction
    obtain ⟨stmt, indexed, elem⟩ := specReturn (Slice.index_usize_spec body p hi)
    have stmtEq : stmt = s := by
      simpa only [List.getElem?_eq_getElem hi, ← elem, Option.some.injEq] using atIndex
    have readAt : api.stmt a stmt = .ok (.Let id ty (some value)) := stmtEq ▸ read
    simp only [indexed, bind_ok, readAt, Result.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨s, atIndex, read⟩, rest⟩

end Binding
