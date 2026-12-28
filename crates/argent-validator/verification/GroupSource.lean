import GroupSourceSpec
import Delegation
import ReaderProof

open Aeneas Aeneas.Std Aeneas.Std.WP Validator ReaderProof

namespace GroupSource

private theorem addOne {i j : Usize} (add : (i + 1#usize : Result Usize) = .ok j) :
    j.val = i.val + 1 := by
  have arithmetic := UScalar.add_equiv i (1#usize)
  rw [add] at arithmetic
  exact arithmetic.2.1

variable {A B Decl Input Output Auth Route S E : Type}
  {api : ast.Source A Decl Input Output Auth Route S E} {a : A}

private theorem delegateLoop {entries : Slice Decl} {other : Decl} {xs : List Decl} {i : Usize}
    {seen : Bool} (suffix : entries.val.drop i.val = xs) (member : other ∈ xs)
    (kind : api.kind a other = .ok .Delegate)
    (run : check.groups.has_delegate_loop api a entries i = .ok seen) : seen = true := by
  induction xs generalizing i with
  | nil => simp at member
  | cons current rest ih =>
    have inside : i.val < entries.val.length := by
      by_contra outside
      rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt outside)] at suffix
      contradiction
    rw [List.drop_eq_getElem_cons inside] at suffix
    obtain ⟨atHead, tail⟩ := List.cons.inj suffix
    rw [check.groups.has_delegate_loop.eq_1, ite_eq_left (show i < entries.len from inside)] at run
    obtain ⟨item, read, run⟩ := bindOk run
    have found := sliceIndex read
    rw [List.getElem?_eq_getElem inside, atHead] at found
    cases Option.some.inj found
    obtain ⟨actual, readKind, run⟩ := bindOk run
    obtain ⟨yes, compared, run⟩ := bindOk run
    cases yes with
    | true => simpa using (Result.ok_injective run).symm
    | false =>
      simp only [Bool.false_eq_true, ite_false] at run
      obtain ⟨next, advance, later⟩ := bindOk run
      refine ih (by simpa [addOne advance] using tail) ?_ later
      rcases List.mem_cons.mp member with same | member
      · subst other
        have same := Result.ok_injective (readKind.symm.trans kind)
        subst actual
        simp [ast.Kind.Insts.CoreCmpPartialEqKind.eq, ast.Kind.read_discriminant] at compared
      · exact member

/-- A successful scan reports true when the actual entry list contains a delegate. -/
theorem hasDelegate {entries : Slice Decl} {seen : Bool}
    (run : check.groups.has_delegate api a entries = .ok seen)
    (witness : ∃ other ∈ entries.val, api.kind a other = .ok .Delegate) : seen = true := by
  obtain ⟨_, member, kind⟩ := witness
  exact delegateLoop (by simp) member kind run

private theorem sizeFits {total : Usize}
    (fits : ¬ total > IScalar.hcast .Usize core.num.I64.MAX) :
    (UScalar.hcast .I64 total).val = total.val := by
  have maxValue : core.num.I64.MAX.val = 9223372036854775807 := by
    simp [core.num.I64.MAX, I64.rMax]
  have nonnegative : 0 ≤ core.num.I64.MAX.val := by rw [maxValue]; decide
  have limit : (IScalar.hcast .Usize core.num.I64.MAX).val ≤ core.num.I64.MAX.val.toNat := by
    rw [IScalar.hcast_val_eq, Int.toNat_emod nonnegative (by positivity)]
    exact Nat.mod_le _ _
  have bounded : total.val ≤ (IScalar.hcast .Usize core.num.I64.MAX).val :=
    Nat.le_of_not_gt fits
  have inBounds : (total.val : Int) ≤ IScalar.max .I64 := by
    rw [IScalar.max_IScalarTy_I64_eq, I64.max_eq]
    omega
  have cast := (spec_ok _).mp (UScalar.hcast_inBounds_spec .I64 total inBounds)
  exact cast

private theorem consuming {boundsApi : ast.Bounds B} {entry : Decl} {bounds : B}
    {entries : Slice Decl} {isLeader : Bool} {position size : Nat} {source : groups.Inputs}
    {consumes : Slice Input}
    (reads : api.inputs a entry = .ok consumes) (nonempty : consumes.val ≠ [])
    (required : check.groups.required api boundsApi a entry bounds entries isLeader =
      .ok (some source)) (allowed : Groups.allowed position size source) :
    position = 0 ∧ (check.groups.has_range api a consumes = .ok false →
      size = consumes.val.length + 1) := by
  simp [check.groups.required, reads, Slice.length, nonempty] at required
  obtain ⟨ranged, rangeRead, required⟩ := bindOk required
  cases ranged with
  | true =>
    have same : groups.Inputs.Coordinated none = source := by simpa using required
    subst source
    exact ⟨allowed.1, fun fixed => by simp [rangeRead] at fixed⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at required
    obtain ⟨total, added, required⟩ := bindOk required
    simp only [lift, bind_ok] at required
    split at required
    · simp at required
    · rename_i fits
      have same := Option.some.inj (Result.ok_injective required)
      subst source
      refine ⟨allowed.1, fun _ => ?_⟩
      have checked : (UScalar.hcast .I64 total).val = size := allowed.2
      have actual : total.val = consumes.val.length + 1 := addOne added
      rw [sizeFits fits] at checked
      omega

theorem sound : Sound := by
  intro A B Decl Input Output Auth Route S E api boundsApi a entry bounds entries isLeader
    position size source required allowed member
  have readback := required
  unfold check.groups.required at readback
  obtain ⟨consumes, inputRead, _⟩ := bindOk readback
  have actual {xs : Slice Input} (reads : api.inputs a entry = .ok xs) : xs = consumes :=
    Result.ok_injective (reads.symm.trans inputRead)
  by_cases empty : consumes.val = []
  · have alone (leader : isLeader = true) : size = 1 := by
      have read : check.groups.required api boundsApi a entry bounds entries isLeader =
          .ok (some .Alone) := by
        simp [check.groups.required, inputRead, Slice.length, empty, leader]
      have same := Option.some.inj (Result.ok_injective (required.symm.trans read))
      subst source
      exact allowed
    refine ⟨?_, fun _ leader _ => alone leader, ?_, consumes, inputRead⟩
    · intro xs reads nonempty
      cases actual reads
      exact (nonempty empty).elim
    · intro emits delegates emitRead zero
      cases leader : isLeader with
      | true => have one := alone leader; omega
      | false =>
        simp [check.groups.required, inputRead, Slice.length, empty, leader, emitRead] at required
        obtain ⟨seen, scan, required⟩ := bindOk required
        have present := hasDelegate scan delegates
        subst seen
        rw [Delegation.classifiesZero emits zero, bind_ok] at required
        have same := Option.some.inj (Result.ok_injective required)
        subst source
        exact allowed ⟨rfl, rfl⟩
  · have coordinated := consuming inputRead empty required allowed
    refine ⟨?_, ?_, fun _ _ _ => coordinated.1, consumes, inputRead⟩
    · intro xs reads _
      cases actual reads
      exact coordinated
    · intro xs reads _ noConsumes
      cases actual reads
      exact (empty noConsumes).elim

end GroupSource
