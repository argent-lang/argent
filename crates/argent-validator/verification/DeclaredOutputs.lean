import DeclaredOutputsSpec
import Current
import ReaderOutputs

open Aeneas Aeneas.Std Aeneas.Std.WP Validator ReaderProof
open check.current (Handle)

namespace DeclaredOutputs

variable {A B Decl Input Output Auth Route S E : Type}
  {api : ast.Source A Decl Input Output Auth Route S E} {boundsApi : ast.Bounds B}
  {a : A} {entry : Decl} {bounds : B} {handles : Slice Output} {decls : List Handle}

private theorem present {range i : Nat} {decl : Handle}
    (layout : Current.RangeLayout decls id range) (read : decls[i]? = some decl) :
    decl.range.isSome = true ↔ i = range := by
  by_cases atRange : i = range
  · obtain ⟨_, present, _, _⟩ := by simpa only [ite_eq_left atRange, id_eq] using layout.2 i decl read
    simp [atRange, present]
  · have absent := by simpa only [ite_eq_right atRange, id_eq] using layout.2 i decl read
    simp [atRange, absent]

theorem canonicalRange {decls : List Handle} {range : Nat}
    (layout : Current.RangeLayout decls id range) : rangeIndex decls = range := by
  unfold rangeIndex
  by_cases inside : range < decls.length
  · apply (List.findIdx_eq inside).mpr
    refine ⟨(present layout (List.getElem?_eq_getElem inside)).mpr rfl, ?_⟩
    intro i before
    have absent := (present layout (List.getElem?_eq_getElem (by omega : i < decls.length))).not.mpr
      (Nat.ne_of_lt before)
    simpa using absent
  · have atEnd : range = decls.length := by have := layout.1; omega
    rw [atEnd]
    apply List.findIdx_eq_length.mpr
    intro decl member
    obtain ⟨i, hi, atIndex⟩ := List.mem_iff_getElem.mp member
    have reads : decls[i]? = some decl := (List.getElem?_eq_getElem hi).trans (congrArg some atIndex)
    have absent := (present layout reads).not.mpr (by omega : i ≠ range)
    simpa using absent

private theorem rangePosition {range : Nat} {found : Usize}
    (aligned : Aligned api a handles decls) (layout : Current.RangeLayout decls id range)
    (accepted : check.outputs.range_position api a handles = .ok (some found)) :
    found.val = range := by
  have len := aligned.names.1
  have room := layout.1
  unfold check.outputs.range_position at accepted
  suffices scan : ∀ (i carry : Usize), i.val ≤ handles.val.length →
      carry.val = (if range < i.val then range else handles.val.length) →
      check.outputs.range_position_loop api a handles carry i = .ok (some found) →
      found.val = range by
    exact scan 0#usize handles.len (by simp) (by simp) accepted
  intro i carry inside carried walked
  generalize distance : handles.val.length - i.val = fuel
  induction fuel generalizing i carry with
  | zero =>
    have endVal : i.val = handles.val.length := by omega
    rw [check.outputs.range_position_loop.eq_1, ite_eq_right (show ¬ i < handles.len from by
      change ¬ i.val < handles.val.length
      omega)] at walked
    have same := congrArg UScalar.val (Option.some.inj (Result.ok_injective walked))
    rw [endVal] at carried
    split at carried <;> omega
  | succ fuel ih =>
    have hi : i.val < handles.val.length := by omega
    rw [check.outputs.range_position_loop.eq_1, ite_eq_left (show i < handles.len from hi)]
      at walked
    obtain ⟨node, nodeAt, walked⟩ := bindOk walked
    obtain ⟨⟨stem, kind⟩, read, walked⟩ := bindOk walked
    have insideDecls : i.val < decls.length := by omega
    have declAt := List.getElem?_eq_getElem insideDecls
    have hit : kind = .Range ↔ i.val = range :=
      (aligned.cardinality i.val _ node stem kind declAt (sliceIndex nodeAt) read).trans
        (present layout declAt)
    cases kind with
    | One =>
      have notHere : i.val ≠ range := fun same => ast.Cardinality.noConfusion (hit.mpr same)
      have compared : ast.Cardinality.Insts.CoreCmpPartialEqCardinality.eq .One .Range =
          .ok false := by simp [ast.Cardinality.Insts.CoreCmpPartialEqCardinality.eq,
            ast.Cardinality.read_discriminant]
      obtain ⟨isRange, classification, walked⟩ := bindOk walked
      have : isRange = false := Result.ok_injective (classification.symm.trans compared)
      subst isRange
      simp only [Bool.false_eq_true, ite_false] at walked
      obtain ⟨next, added, rest⟩ := bindOk walked
      have add := UScalar.add_equiv i (1#usize)
      rw [added] at add
      have nextVal : next.val = i.val + 1 := by simpa using add.2.1
      have foundEarlier : range < next.val ↔ range < i.val := by omega
      exact ih next carry (by omega) (by simpa only [foundEarlier] using carried) rest (by omega)
    | Range =>
      have here : i.val = range := hit.mp rfl
      have old : carry = handles.len := UScalar.eq_of_val_eq (by simpa [here] using carried)
      have compared : ast.Cardinality.Insts.CoreCmpPartialEqCardinality.eq .Range .Range =
          .ok true := by simp [ast.Cardinality.Insts.CoreCmpPartialEqCardinality.eq,
            ast.Cardinality.read_discriminant]
      obtain ⟨isRange, classification, walked⟩ := bindOk walked
      have : isRange = true := Result.ok_injective (classification.symm.trans compared)
      subst isRange
      simp only [ite_true, old, bne_self_eq_false, Bool.false_eq_true, ite_false] at walked
      obtain ⟨next, added, rest⟩ := bindOk walked
      have add := UScalar.add_equiv i (1#usize)
      rw [added] at add
      have nextVal : next.val = i.val + 1 := by simpa using add.2.1
      have foundEarlier : range < next.val := by omega
      exact ih next i (by omega) (by simp [foundEarlier, here]) rest (by omega)

private theorem countCast {size : Usize}
    (nonnegative : 0 ≤ (UScalar.hcast .I64 size).val)
    (roundTrip : IScalar.hcast .Usize (UScalar.hcast .I64 size) = size) :
    (UScalar.hcast .I64 size).val = (size.val : Int) := by
  have back := congrArg UScalar.val roundTrip
  rw [IScalar.hcast_val_eq, Int.toNat_emod nonnegative (by positivity)] at back
  have narrow : size.val ≤ (UScalar.hcast .I64 size).val.toNat := by
    rw [← back]
    exact Nat.mod_le _ _
  have maxVal : (UScalar.hcast .I64 size).val ≤ IScalar.max .I64 := by
    have upper := IScalar.hmax (UScalar.hcast .I64 size)
    change _ < 9223372036854775808 at upper
    rw [IScalar.max_IScalarTy_I64_eq, I64.max_eq]
    omega
  have fit : (size.val : Int) ≤ IScalar.max .I64 := by omega
  simpa only [lift, spec_ok] using UScalar.hcast_inBounds_spec .I64 size fit

private theorem ready {range : Nat} {source : outputs.Emits}
    (emitted : api.emits a entry = .ok (.Outputs handles))
    (aligned : Aligned api a handles decls) (layout : Current.RangeLayout decls id range)
    (accepted : check.outputs.declared api boundsApi a entry bounds = .ok (some source)) :
    OutputReady.Source api boundsApi a entry bounds decls := by
  refine ⟨handles, emitted, aligned.names, ?_⟩
  have read := accepted
  unfold check.outputs.declared at accepted
  simp only [emitted, bind_ok, lift] at accepted
  split at accepted
  · simp at accepted
  rename_i nonnegative
  split at accepted
  · simp at accepted
  rename_i castBack
  change ¬ (UScalar.hcast .I64 handles.len).val < 0 at nonnegative
  have countVal := countCast (size := handles.len) (Int.le_of_not_gt nonnegative)
    (by simpa only [bne_iff_ne, not_not] using castBack)
  have len := aligned.names.1
  obtain ⟨scanned, rangeRead, accepted⟩ := bindOk accepted
  cases scanned with
  | none => simp at accepted
  | some found =>
    have foundIndex := rangePosition aligned layout rangeRead
    dsimp only at accepted
    split at accepted
    · rename_i sentinel
      have endIndex : range = decls.length := by
        rw [sentinel, Slice.len_val] at foundIndex
        exact foundIndex.symm.trans len
      have equal := Option.some.inj (Result.ok_injective accepted)
      subst source
      exact Or.inl ⟨_, read, by simpa [len] using countVal, endIndex ▸ layout⟩
    · obtain ⟨_, _, accepted⟩ := bindOk accepted
      obtain ⟨⟨_, _⟩, _, accepted⟩ := bindOk accepted
      obtain ⟨resolved, _, accepted⟩ := bindOk accepted
      cases resolved with
      | none => simp at accepted
      | some resolved =>
        obtain ⟨stem, lo, hi⟩ := resolved
        dsimp only at accepted
        obtain ⟨sameName, _, accepted⟩ := bindOk accepted
        split at accepted
        · obtain ⟨fixed, subtracted, accepted⟩ := bindOk accepted
          have diff := IScalar.sub_equiv (UScalar.hcast .I64 handles.len) (1#i64)
          rw [subtracted] at diff
          have fixedVal : fixed.val = (decls.length : Int) - 1 := by
            simpa [countVal, len] using diff.2.1
          have equal := Option.some.inj (Result.ok_injective accepted)
          subst source
          exact Or.inr ⟨fixed, lo, hi, found, read, fixedVal, rangeRead, foundIndex ▸ layout⟩
        · simp at accepted

/-- A successful current-output check validates the order at the index
computed from the modeled declarations. -/
theorem order {sil : ast.Sil A S E} {cur : check.current.Current} {body : Slice S}
    {start stop : Usize}
    (current : check.current.check_outputs sil a cur body start = .ok (some stop)) :
    Current.RangeLayout cur.outputs.val id (rangeIndex cur.outputs.val) := by
  obtain ⟨_, _, _, layout, _⟩ := Current.outputsSound sil a cur body start stop current
  exact (canonicalRange layout).symm ▸ layout

theorem sound : Sound := by
  intro A B Decl Input Output Auth Route S E api boundsApi a entry bounds cur body start stop
    handles emitted aligned leader accepted current
  obtain ⟨source, _, declared, _, _⟩ :=
    ReaderOutputs.acceptedGuards a api boundsApi entry bounds body leader accepted
  have layout := order current
  exact ⟨ready emitted aligned layout declared, layout⟩

end DeclaredOutputs
