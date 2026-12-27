import EvidenceSpec
import ReaderProof

open Aeneas Aeneas.Std ReaderProof Validator.check.evidence

namespace ProofSource

private theorem present {i : Input} (h : available i = .ok true) : Present i := by
  unfold available at h
  split at h <;> try (solve | simp at h)
  rename_i auth
  split at h <;> try (solve | simp at h)
  rename_i positive
  refine ⟨auth, by scalar_tac, ?_⟩
  cases hs : i.range_start <;> cases hp : i.proof_position <;> simp [hs, hp] at h ⊢
  rename_i start pos
  cases ho : i.observed_group <;> simp [ho] at h ⊢
  · split at h <;> try (solve | simp at h)
    obtain ⟨n, sub, h⟩ := bindOk h
    simp at h
    subst n
    obtain ⟨_, x, eq⟩ := specReturn (Usize.sub_spec (x := pos) (y := 1#usize) (by scalar_tac))
    have := (congrArg UScalar.val (Result.ok_injective (sub.symm.trans x))).trans eq.1
    scalar_tac
  · rw [h]

private theorem actorProof {owner id : Usize} {p : Evidence}
    (h : actor owner id p = .ok true) : Permitted owner (.Actor id) p := by
  unfold actor at h
  split at h
  · subst id
    cases p <;> simp at h
    exact .current
  rename_i different
  cases p <;> simp at h
  · subst_vars
    exact .witness _ different
  · split at h <;> try (solve | simp at h)
    split at h <;> try (solve | simp at h)
    subst_vars
    exact .reuse _ _ different (present h)

private theorem observedProof {owner group : Usize} {b : Option Binding} {p : Evidence}
    (h : observed group b p = .ok true) : Permitted owner (.Observed group b) p := by
  unfold observed at h
  cases p <;> simp only [Result.ok.injEq, Bool.false_eq_true] at h
  · exact .observed _ _
  rename_i other i
  cases b <;> simp at h
  rename_i first
  cases hv : i.observed_group <;> simp [hv] at h
  split at h <;> try (solve | simp at h)
  subst_vars
  obtain ⟨ok, sameRead, rest⟩ := bindOk h
  cases ok <;> simp at rest
  have equal : first = other := by
    cases first <;> cases other <;> simp_all [same]
  subst other
  exact .observedInput _ _ _ hv (present rest)

/-- Every accepted choice has one of the source-level explanations. -/
theorem sound (owner : Usize) (target : Destination) (p : Evidence)
    (h : check owner target p = .ok true) : Permitted owner target p := by
  cases target <;> unfold check at h
  · exact actorProof h
  · cases p <;> simp [lift, core.cmp.impls.PartialEqUsize.eq] at h
    rename_i left right
    have eq : left = right := by scalar_tac
    subst right
    exact .selector _
  · exact observedProof h
  · cases p <;> simp at h
    exact .spawned

end ProofSource
