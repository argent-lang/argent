import AliasScanSpec
import ReaderProof

open Aeneas Aeneas.Std Validator ReaderProof
open check.prelude.templates (Alias)

namespace AliasScan

variable {A F C Entry Input Output Auth Route S E : Type*}
    {api : check.prelude.Syntax A F C Entry Input Output Auth Route S E}
    {a : A} {contract : C} {func : F} {body : Slice S}

local notation "sil" => api.astProgramInst.SourceInst.SilInst

private theorem thenOk {test tail : Result Bool}
    (h : (do let b ← test; if b then tail else .ok false) = .ok true) :
    test = .ok true ∧ tail = .ok true := by
  obtain ⟨b, read, h⟩ := bindOk h
  cases b <;> simp_all

private theorem advanced {i next : Usize}
    (read : (i + 1#usize : Result Usize) = .ok next) : next.val = i.val + 1 := by
  have arithmetic := UScalar.add_equiv i (1#usize)
  rw [read] at arithmetic
  simpa using arithmetic.2.1

private theorem unique {pos : Usize} {label : Slice U8}
    (bodyRead : api.astProgramInst.body a func = .ok body)
    (hit : check.prelude.unique_local api a contract func pos label = .ok true) :
    check.prelude.no_other_write sil a body pos label = .ok true := by
  unfold check.prelude.unique_local at hit
  obtain ⟨_, tail⟩ := thenOk hit
  obtain ⟨_, tail⟩ := thenOk tail
  obtain ⟨_, tail⟩ := thenOk tail
  rwa [bodyRead, bind_ok] at tail

theorem checkedAt {pos width : Usize} {item : Alias}
    (bodyRead : api.astProgramInst.body a func = .ok body)
    (hit : check.prelude.templates.alias api a contract func pos item width false = .ok true) :
    At sil a body pos item ∧ ∃ expected, check.prelude.constant api.astProgramInst a contract
      item.constant.deref (some width) expected = .ok true := by
  unfold check.prelude.templates.alias at hit
  rw [bodyRead, bind_ok] at hit
  obtain ⟨init, read, hit⟩ := bindOk hit
  cases init with
  | none => simp at hit
  | some value =>
    simp only [Bool.false_eq_true, ite_false] at hit
    obtain ⟨_, _, tail⟩ := bindOk hit
    obtain ⟨_, _, tail⟩ := bindOk tail
    obtain ⟨_, _, tail⟩ := bindOk tail
    obtain ⟨_, tail⟩ := thenOk tail
    obtain ⟨named, tail⟩ := thenOk tail
    obtain ⟨exclusive, tail⟩ := thenOk tail
    obtain ⟨provider, tail⟩ := thenOk tail
    obtain ⟨_, tail⟩ := thenOk tail
    obtain ⟨_, stable⟩ := thenOk tail
    exact ⟨⟨⟨value, read, named⟩, unique bodyRead exclusive, stable⟩, _, provider⟩

private theorem scan {xs : Slice Alias} {width stop : Usize} {j : Nat} {item : Alias}
    (cursor i : Usize) (lower : i.val ≤ j) (found : xs.val[j]? = some item)
    (accepted : check.prelude.templates.aliases_loop api a contract func cursor xs width false i =
      .ok (some stop)) :
    ∃ pos : Usize, pos.val = cursor.val + (j - i.val) ∧
      check.prelude.templates.alias api a contract func pos item width false = .ok true := by
  have upper := (List.getElem?_eq_some_iff.mp found).1
  have live : i < xs.len := show i.val < xs.val.length by omega
  rw [check.prelude.templates.aliases_loop.eq_def, ite_eq_left live] at accepted
  obtain ⟨current, indexed, accepted⟩ := bindOk accepted
  obtain ⟨ok, read, accepted⟩ := bindOk accepted
  cases ok with
  | false => simp at accepted
  | true =>
    by_cases same : i.val = j
    · have here : xs.val[i.val]? = some item := by simpa only [same] using found
      cases Option.some.inj ((sliceIndex indexed).symm.trans here)
      exact ⟨cursor, by omega, read⟩
    · simp only [ite_true] at accepted
      obtain ⟨nextCursor, advanceCursor, accepted⟩ := bindOk accepted
      obtain ⟨next, advanceIndex, accepted⟩ := bindOk accepted
      have cursorStep := advanced advanceCursor
      have indexStep := advanced advanceIndex
      obtain ⟨pos, eq, checked⟩ := scan nextCursor next (by omega) found accepted
      exact ⟨pos, by omega, checked⟩
termination_by j - i.val
decreasing_by omega

/-- Invert the accepted fixed-alias segment independently of the optional
current-covenant length aliases that follow it. -/
theorem sound : Sound := by
  intro A F C Entry Input Output Auth Route S E api a contract func body start stop plan j item
    bodyRead accepted found
  unfold check.prelude.templates.local_aliases at accepted
  obtain ⟨fixed, fixedRead, accepted⟩ := bindOk accepted
  cases fixed with
  | none => simp at accepted
  | some fixedStop =>
    obtain ⟨pos, eq, checked⟩ := scan (xs := plan.fixed.deref) start 0#usize
      (by simp) (by simpa [alloc.vec.Vec.deref] using found) fixedRead
    exact ⟨pos, by simpa using eq, (checkedAt bodyRead checked).1⟩

/-- Invert a successful alias scan by absolute statement position. This
direction needs no assumption about the length of the supplied alias list. -/
private theorem byPosition {xs : Slice Alias} {width cursor i stop : Usize}
    {cast : Bool} {j : Nat} (lower : cursor.val ≤ j) (upper : j < stop.val)
    (accepted : check.prelude.templates.aliases_loop api a contract func cursor xs width cast i =
      .ok (some stop)) :
    ∃ pos item, pos.val = j ∧
      check.prelude.templates.alias api a contract func pos item width cast = .ok true := by
  rw [check.prelude.templates.aliases_loop.eq_def] at accepted
  dsimp only at accepted
  split at accepted
  · obtain ⟨item, _, accepted⟩ := bindOk accepted
    obtain ⟨ok, hit, accepted⟩ := bindOk accepted
    cases ok <;> try solve | simp at accepted
    by_cases here : cursor.val = j
    · exact ⟨cursor, item, here, hit⟩
    obtain ⟨next, step, accepted⟩ := bindOk accepted
    obtain ⟨_, _, accepted⟩ := bindOk accepted
    exact byPosition (cursor := next) (by rw [advanced step]; omega) upper accepted
  · cases Option.some.inj (Result.ok_injective accepted)
    omega
termination_by j - cursor.val
decreasing_by rw [advanced step]; omega

/-- Every position between the shared boundaries is checked, either as
a fixed script or as an integer length alias following the scripts. -/
theorem covered {start stop : Usize} {plan : check.prelude.templates.TemplatePlan} {j : Nat}
    (lower : start.val ≤ j) (upper : j < stop.val)
    (hit : check.prelude.templates.local_aliases api a contract func start plan = .ok (some stop)) :
    ∃ pos item width cast, pos.val = j ∧
      check.prelude.templates.alias api a contract func pos item width cast = .ok true := by
  unfold check.prelude.templates.local_aliases at hit
  obtain ⟨_ | mid, first, hit⟩ := bindOk hit <;> try solve | simp at hit
  by_cases fixed : j < mid.val
  · obtain ⟨_, _, atPos, ok⟩ := byPosition lower fixed first
    exact ⟨_, _, _, false, atPos, ok⟩
  obtain ⟨lengths, _, hit⟩ := bindOk hit
  cases lengths
  · cases Option.some.inj (Result.ok_injective hit)
    exact (fixed upper).elim
  · obtain ⟨_, _, hit⟩ := bindOk hit
    obtain ⟨_, _, atPos, ok⟩ := byPosition (Nat.le_of_not_lt fixed) upper hit
    exact ⟨_, _, _, true, atPos, ok⟩

end AliasScan
