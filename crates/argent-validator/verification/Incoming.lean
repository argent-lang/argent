import IncomingSpec
import ReaderProof

open Aeneas Aeneas.Std Validator ReaderProof
open check.prelude

namespace Incoming

/-- Follow a successful scan through the requested index. -/
private theorem covered {count : Usize} {scan : Usize → Result Bool} {fact : Usize → Prop}
    (step : ∀ i, i.val < count.val → scan i = .ok true →
      fact i ∧ ∃ next : Usize, next.val = i.val + 1 ∧ scan next = .ok true)
    (i : Usize) {target : Usize} (before : i.val ≤ target.val) (inside : target.val < count.val)
    (accepted : scan i = .ok true) : fact target := by
  obtain ⟨here, next, advance, tail⟩ := step i (by omega) accepted
  by_cases same : i.val = target.val
  · cases UScalar.eq_of_val_eq same
    exact here
  · exact covered step next (by omega) inside tail
termination_by count.val - i.val
decreasing_by omega

private theorem nextIndex {i next : Usize} (added : i + 1#usize = Result.ok next) :
    next.val = i.val + 1 := by
  have sum := UScalar.add_equiv i (1#usize)
  rw [added] at sum
  simpa using sum.2.1

variable {A F C Entry Input Output Auth Route S E : Type*}
    {program : ast.Program A F C Entry Input Output Auth Route S E} {a : A}
    {body : Slice S} {stop : Usize}

private theorem fields {contract : C}
    (accepted : incoming_fields program a contract body stop = .ok true) :
    ∃ count, program.fields_len a contract = .ok count ∧
    ∀ i : Usize, i.val < count.val → ∃ label, program.field a contract i = .ok (some label) ∧
      unchanged program.SourceInst.SilInst a body stop label = .ok true := by
  have first := accepted
  rw [incoming_fields, incoming_fields_loop.eq_def] at first
  obtain ⟨count, countRead, _⟩ := bindOk first
  refine ⟨count, countRead, fun i inside => covered (scan := incoming_fields_loop program a contract body stop)
    (fact := fun j => ∃ label, program.field a contract j = .ok (some label) ∧
      unchanged program.SourceInst.SilInst a body stop label = .ok true) ?_ 0#usize (by simp) inside accepted⟩
  intro j below run
  rw [incoming_fields_loop.eq_def, countRead, bind_ok, ite_eq_left (show j < count from below)] at run
  obtain ⟨found, read, run⟩ := bindOk run
  rcases found with _ | label
  · simp at run
  obtain ⟨passed, keep, run⟩ := bindOk run
  cases passed with
  | false => simp at run
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨next, added, tail⟩ := bindOk run
    exact ⟨⟨label, read, keep⟩, next, nextIndex added, tail⟩

private theorem params {fn : F}
    (accepted : incoming_params program a fn body stop = .ok true) :
    ∃ count, program.params_len a fn = .ok count ∧
    ∀ i : Usize, i.val < count.val → ∃ label ty, program.param a fn i = .ok (some (label, ty)) ∧
      unchanged program.SourceInst.SilInst a body stop label = .ok true := by
  have first := accepted
  rw [incoming_params, incoming_params_loop.eq_def] at first
  obtain ⟨count, countRead, _⟩ := bindOk first
  refine ⟨count, countRead, fun i inside => covered (scan := incoming_params_loop program a fn body stop)
    (fact := fun j => ∃ label ty, program.param a fn j = .ok (some (label, ty)) ∧
      unchanged program.SourceInst.SilInst a body stop label = .ok true) ?_ 0#usize (by simp) inside accepted⟩
  intro j below run
  rw [incoming_params_loop.eq_def, countRead, bind_ok, ite_eq_left (show j < count from below)] at run
  obtain ⟨found, read, run⟩ := bindOk run
  rcases found with _ | ⟨label, ty⟩
  · simp at run
  obtain ⟨passed, keep, run⟩ := bindOk run
  cases passed with
  | false => simp at run
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨next, added, tail⟩ := bindOk run
    exact ⟨⟨label, ty, read, keep⟩, next, nextIndex added, tail⟩

theorem sound : Sound := by
  intro A F C Entry Input Output Auth Route S E program a contract fn body stop accepted
  dsimp only [incoming] at accepted
  split at accepted
  · rename_i inside
    obtain ⟨passed, paramRun, accepted⟩ := bindOk accepted
    cases passed with
    | false => simp at accepted
    | true => exact ⟨by simpa [Slice.len] using inside, fields accepted, params paramRun⟩
  · simp at accepted

theorem Checked.scan {A F C Entry Input Output Auth Route S E : Type*}
    {api : ast.Program A F C Entry Input Output Auth Route S E}
    {a contract fn body stop label}
    (checked : Checked api a contract fn body stop)
    (declared : Declared api a contract fn label) :
    unchanged api.SourceInst.SilInst a body stop label = .ok true := by
  rcases declared with ⟨_, len, i, lt, found⟩ | ⟨_, len, i, _, lt, found⟩
  · obtain ⟨_, count, all⟩ := checked.fields
    cases Result.ok_injective (len.symm.trans count)
    obtain ⟨_, read, stable⟩ := all i lt
    cases Option.some.inj (Result.ok_injective (found.symm.trans read))
    exact stable
  · obtain ⟨_, count, all⟩ := checked.params
    cases Result.ok_injective (len.symm.trans count)
    obtain ⟨_, _, read, stable⟩ := all i lt
    cases Option.some.inj (Result.ok_injective (found.symm.trans read))
    exact stable

end Incoming
