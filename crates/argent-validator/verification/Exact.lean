import Semantics

open Aeneas Aeneas.Std Aeneas.Std.WP Validator

namespace Exact

private theorem sameBytes (a b : Slice U8) :
    check.outputs.equal a b ⦃ yes => yes = true ↔ a = b ⦄ := by
  unfold check.outputs.equal
  apply core.slice.cmp.PartialEqSlice.eq_homo_spec
  intro x y
  simp [spec_ok]

universe u v w
variable {A : Type u} {S : Type v} {E : Type w}

set_option maxHeartbeats 1000000 in
/-- Any reader returning stable statement and expression views gives the
entire syntax above when the recognizer returns an active exact guard.
The caller establishes that execution reaches this statement. -/
theorem sound (api : ast.Sil A S E) (a : A) (s : S)
    (stmt : S → ast.Stmt S E) (expr : E → ast.Expr E)
    (hs : ∀ t, api.stmt a t = .ok (stmt t))
    (he : ∀ x, api.expr a x = .ok (expr x)) :
    check.outputs.exact api a s ⦃ guard => ∀ n, guard = some (.Equal true n) →
      Matches stmt expr s n ⦄ := by
  unfold check.outputs.exact
  simp only [hs, he, bind_ok]
  -- Each of these shape tests rejects all but one constructor.
  split <;> simp [spec_ok]
  rename_i condition hrequire
  split <;> try simp [spec_ok]
  rename_i left right hbinary
  split <;> try simp [spec_ok]
  split <;> try simp [spec_ok]
  rename_i fnBytes args hcall
  split <;> try simp [spec_ok]
  rename_i harity
  have oneArg : args.val.length = 1 := by simpa using harity
  -- The slice comparison checks every byte of the callee name.
  simp only [lift, bind_ok]
  apply spec_bind (sameBytes fnBytes _)
  intro equalBytes bytesEq
  split <;> try simp [spec_ok]
  rename_i matchingName
  split <;> try simp [spec_ok]
  rename_i literal hright
  apply spec_bind (Slice.index_usize_spec args 0#usize (by scalar_tac))
  intro index atZero
  split <;> simp [spec_ok]
  rename_i hindex
  refine ⟨condition, left, right, fnBytes, args, index,
    hrequire, hbinary, hcall, ?_, ?_, hindex, hright⟩
  · rw [bytesEq.mp matchingName]
    rfl
  -- A slice of length one is determined by its element at index zero.
  · apply List.ext_getElem
    · simpa using oneArg
    · intro j hj _
      have : j = 0 := by omega
      subst j
      exact atZero.symm

end Exact
