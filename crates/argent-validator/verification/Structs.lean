import StructsSpec
import ReaderProof

open Aeneas Aeneas.Std Aeneas.Std.WP ReaderProof
open Validator.check.structs StructsSpec

namespace Structs

private theorem increment {i j : Usize} (h : (i + 1#usize : Result Usize) = .ok j) :
    j.val = i.val + 1 := by
  have arithmetic := UScalar.add_equiv i (1#usize)
  rw [h] at arithmetic
  simpa using arithmetic.2.1

private theorem difference {i j k : Usize} (h : (i - j : Result Usize) = .ok k) :
    k.val = i.val - j.val := by
  have arithmetic := UScalar.sub_equiv i j
  rw [h] at arithmetic
  have equation := arithmetic.2.1
  omega

private theorem vecIndex {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize] at h
  exact sliceIndex h

private theorem inside {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : i < xs.length :=
  (List.getElem?_eq_some_iff.mp h).choose

private theorem pushed {v out : alloc.vec.Vec α} {x : α}
    (h : v.push x = .ok out) : out.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  simp only at h
  split at h
  · simpa [List.concat_eq_append] using congrArg (fun v : alloc.vec.Vec α => v.val)
      (Result.ok_injective h).symm
  · simp at h

private theorem compared (a b : Slice U8) :
    same_name a b = .ok (decide (a.val = b.val)) := by
  have specification := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a b
    (fun _ _ => by simp [spec_ok])
  obtain ⟨value, read, equal⟩ := specReturn specification
  change same_name a b = .ok value at read
  rw [read]
  have contents : a = b ↔ a.val = b.val :=
    ⟨congrArg Slice.val, Slice.ext a b⟩
  cases value <;> simp_all

private theorem nameEq {a b : Slice U8} (h : same_name a b = .ok true) : a.val = b.val := by
  rw [compared] at h
  simpa using h

private theorem nameNe {a b : Slice U8} (h : same_name a b = .ok false) : a.val ≠ b.val := by
  rw [compared] at h
  simpa using h

private theorem vecName {a b : alloc.vec.Vec U8}
    (h : same_name a.deref b.deref = .ok true) : a = b :=
  alloc.vec.Vec.ext _ _ (by simpa [alloc.vec.Vec.deref, Slice.from_val] using (
    nameEq (a := a.deref) (b := b.deref) h))

private theorem dimEq {a b : Dim} (h : same_dim a b = .ok true) : a = b := by
  cases a <;> cases b <;> simp_all [same_dim]

private theorem arrayEq {a b : Option Dim} (h : same_array a b = .ok true) : a = b := by
  cases a <;> cases b <;> simp_all [same_array]
  exact dimEq h

private theorem optNameEq {a b : Option (alloc.vec.Vec U8)}
    (h : same_optional_name a b = .ok true) : a = b := by
  cases a <;> cases b <;> simp_all [same_optional_name]
  exact vecName h

-- Invert a successful branch and retain the value tested by the guard.
local macro "takeTrue " h:ident " as " fact:ident : tactic =>
  `(tactic| (
    obtain ⟨tested, $fact, tail⟩ := bindOk $h
    cases tested <;> first
    | solve | simp at tail
    | simp only [ite_true] at tail
      have $h := tail))

local macro "takeFalse " h:ident " as " fact:ident : tactic =>
  `(tactic| (
    obtain ⟨tested, $fact, tail⟩ := bindOk $h
    cases tested <;> first
    | solve | simp at tail
    | simp only [Bool.false_eq_true, ite_false] at tail
      have $h := tail))

private theorem pass {p : Prop} [Decidable p] {value failure : α} {rest : Result α}
    (distinct : failure ≠ value) (h : (if p then .ok failure else rest) = .ok value) :
    ¬ p ∧ rest = .ok value := by
  by_cases hp : p <;> simp_all

private theorem boolPass {b : Bool} {rest : Result Bool}
    (h : (if b then rest else .ok false) = .ok true) : b = true ∧ rest = .ok true := by
  cases b <;> simp_all

/-- The loop's inputs may change as it advances. This isolates the arithmetic
used to show that it visits any requested index in its range. -/
private theorem coverRange (stop : Nat) (accept : σ → Usize → Prop) (covered : Nat → Prop)
    (step : ∀ state i, i.val < stop → accept state i →
      covered i.val ∧ ∃ nextState next, next.val = i.val + 1 ∧ accept nextState next)
    (state : σ) (i : Usize) (k : Nat) (le : i.val ≤ k) (lt : k < stop)
    (h : accept state i) : covered k := by
  obtain ⟨current, nextState, next, advance, rest⟩ := step state i (by omega) h
  by_cases same : i.val = k
  · exact same ▸ current
  · exact coverRange stop accept covered step nextState next k (by omega) lt rest
termination_by stop - i.val
decreasing_by omega

private theorem coverLoop (stop : Nat) (loop : Usize → Result α) (out : α)
    (covered : Nat → Prop)
    (step : ∀ i, i.val < stop → loop i = .ok out →
      covered i.val ∧ ∃ next, next.val = i.val + 1 ∧ loop next = .ok out)
    (h : loop 0#usize = .ok out) : ∀ k, k < stop → covered k := by
  intro k bound
  apply coverRange stop (fun (_ : Unit) i => loop i = .ok out) covered _ () 0#usize k
    (by simp) bound h
  intro _ i hi accepted
  obtain ⟨checked, next, advance, rest⟩ := step i hi accepted
  exact ⟨checked, (), next, advance, rest⟩

private theorem dimensionsAt {arrays : alloc.vec.Vec Dim} {dims : Slice Dim} {start : Usize}
    (h : matches_type_loop arrays dims start = .ok true) :
    ∀ k, start.val ≤ k → k < dims.val.length →
      arrays.val[dims.val.length - 1 - k]? = dims.val[k]? := by
  intro k le lt
  apply coverRange dims.val.length
    (fun (_ : Unit) i => matches_type_loop arrays dims i = .ok true) _ _ () start k le lt h
  intro _ i hi accepted
  rw [matches_type_loop.eq_def, ite_eq_left (show i < dims.len from hi)] at accepted
  obtain ⟨last, subLast, accepted⟩ := bindOk accepted
  obtain ⟨ri, subIndex, accepted⟩ := bindOk accepted
  obtain ⟨a, readA, accepted⟩ := bindOk accepted
  obtain ⟨d, readD, accepted⟩ := bindOk accepted
  takeTrue accepted as same
  obtain ⟨next, add, rest⟩ := bindOk accepted
  have lastVal : last.val = dims.val.length - 1 := difference subLast
  have riVal := difference subIndex
  refine ⟨?_, (), next, increment add, rest⟩
  rw [← lastVal, ← riVal, vecIndex readA, sliceIndex readD, dimEq same]

private theorem reverseDimensions {arrays : alloc.vec.Vec Dim} {dims : Slice Dim} {start : Usize}
    (lengthEq : arrays.val.length = dims.val.length - start.val)
    (h : matches_type_loop arrays dims start = .ok true) :
    arrays.val = (dims.val.drop start.val).reverse := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < arrays.val.length
  · let k := dims.val.length - 1 - j
    have atDim := dimensionsAt h k (by omega) (by omega)
    have index : dims.val.length - 1 - k = j := by omega
    rw [index] at atDim
    rw [atDim, List.getElem?_reverse' (j := k - start.val) (by simp; omega),
      List.getElem?_drop]
    congr 1
    omega
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simpa [← lengthEq] using Nat.le_of_not_lt hj)]

private theorem byteLiteral :
    ascii "byte" = [98#u8, 121#u8, 116#u8, 101#u8] := by decide

private theorem stateLiteral :
    ascii "State" = [83#u8, 116#u8, 97#u8, 116#u8, 101#u8] := by decide

private theorem wireTail {a : WireType} {dims : Slice Dim} {packed : Option Dim} {start : Usize}
    (h : (do
      let same ← same_array a.packed packed
      if same then
        let len ← dims.len - start
        if a.arrays.len != len then Result.ok false else matches_type_loop a.arrays dims start
      else Result.ok false) = .ok true) :
    a.packed = packed ∧ a.arrays.val = (dims.val.drop start.val).reverse := by
  takeTrue h as head
  obtain ⟨len, sub, h⟩ := bindOk h
  have ⟨lengthEq, loop⟩ := pass (by decide : false ≠ true) h
  have equal : a.arrays.val.length = len.val := by simpa using lengthEq
  exact ⟨arrayEq head, reverseDimensions (equal.trans (difference sub)) loop⟩

private theorem wire {a : WireType} {base : Slice U8} {p : Bool} {dims : Slice Dim}
    (h : matches_type a base p dims = .ok true) : Wire a base.val p dims.val := by
  unfold matches_type at h
  obtain ⟨equal, h⟩ := pass (by decide : false ≠ true) h
  takeTrue h as names
  refine ⟨by simpa [alloc.vec.Vec.deref, Slice.from_val] using (
    nameEq (a := a.base.name.deref) names), by simpa using equal, ?_⟩
  obtain ⟨packed, readPacked, h⟩ := bindOk h
  simp only [lift, bind_ok, compared, Array.val_to_slice, Array.make_val, ← byteLiteral] at readPacked
  by_cases byte : p = true ∧ base.val = ascii "byte"
  · rw [ite_eq_left byte]
    rw [ite_eq_left byte.1, ite_eq_left (decide_eq_true byte.2)] at readPacked
    obtain ⟨empty, readEmpty, hPacked⟩ := bindOk readPacked
    have emptyIff : empty = true ↔ dims.val = [] := by
      have spec := core.slice.Slice.is_empty_spec dims
      simpa [readEmpty, spec_ok, Slice.length] using Iff.of_eq (show (empty = true) = (dims.length = 0) by
        simpa only [readEmpty, spec_ok] using spec)
    cases empty
    · have nonempty : dims.val ≠ [] := by simpa using emptyIff
      have pTrue : packed = true := by simpa using hPacked.symm
      simp only [pTrue, ite_true] at h
      obtain ⟨pair, readPair, tail⟩ := bindOk h
      obtain ⟨d, readHead, pairEq⟩ := bindOk readPair
      have pairEq := Result.ok_injective pairEq
      subst pair
      have tail := wireTail tail
      have dimHead := sliceIndex readHead
      cases view : dims.val with
      | nil => contradiction
      | cons first rest =>
        simp [view] at dimHead tail ⊢
        exact ⟨tail.1.trans (congrArg some dimHead).symm, tail.2⟩
    · have nilDims := emptyIff.mp rfl
      have pFalse : packed = false := by simpa using hPacked.symm
      simp only [pFalse, Bool.false_eq_true, ite_false, bind_ok] at h
      simpa [nilDims] using wireTail h
  · have packedFalse : packed = false := by
      by_cases hp : p = true
      · have hn : base.val ≠ ascii "byte" := fun eq => byte ⟨hp, eq⟩
        simpa [hp, hn] using readPacked.symm
      · have hf : p = false := Bool.eq_false_iff.mpr hp
        simpa [hf] using readPacked.symm
    simp only [packedFalse, Bool.false_eq_true, ite_false, bind_ok] at h
    simpa [byte] using wireTail h

private theorem derefVal (v : alloc.vec.Vec α) : v.deref.val = v.val := by
  simp [alloc.vec.Vec.deref, Slice.from_val]

private theorem localValue {base : Base} {b : Bool}
    (h : local_state base = .ok b) : b = true ↔ LocalState base := by
  unfold local_state at h
  simp only [lift, bind_ok, compared, Array.val_to_slice, Array.make_val, derefVal,
    ← stateLiteral] at h
  cases hp : base.primitive <;> simp_all [LocalState]
  rw [← h, decide_eq_true_eq]

private theorem semanticValue {ty : SourceType} {b : Bool}
    (h : semantic_type ty = .ok b) : b = true ↔ Semantic ty := by
  have cov : ascii "cov_id" = [99#u8, 111#u8, 118#u8, 95#u8, 105#u8, 100#u8] := by decide
  have hash : ascii "p2sh" = [112#u8, 50#u8, 115#u8, 104#u8] := by decide
  have actor : ascii "actor_type" =
      [97#u8, 99#u8, 116#u8, 111#u8, 114#u8, 95#u8, 116#u8, 121#u8, 112#u8, 101#u8] := by decide
  unfold semantic_type at h
  simp only [lift, bind_ok, compared, Array.val_to_slice, Array.make_val, derefVal,
    decide_eq_true_eq, ← cov, ← hash, ← actor] at h
  split_ifs at h with hCov hHash hActor hBound <;>
    cases hArray : ty.array <;>
    simp_all [Semantic, core.option.Option.is_some, core.option.Option.is_none]

private theorem primitiveValue {nm : Slice U8} {b : Bool}
    (h : primitive nm = .ok b) : b = true ↔ Primitive nm.val := by
  have int : ascii "int" = [105#u8, 110#u8, 116#u8] := by decide
  have temporal : ascii "temporal" = [116#u8, 101#u8, 109#u8, 112#u8, 111#u8, 114#u8, 97#u8, 108#u8] := by decide
  have bool : ascii "bool" = [98#u8, 111#u8, 111#u8, 108#u8] := by decide
  have str : ascii "string" = [115#u8, 116#u8, 114#u8, 105#u8, 110#u8, 103#u8] := by decide
  have pk : ascii "pubkey" = [112#u8, 117#u8, 98#u8, 107#u8, 101#u8, 121#u8] := by decide
  have sig : ascii "sig" = [115#u8, 105#u8, 103#u8] := by decide
  unfold primitive at h
  simp only [lift, bind_ok, compared, Array.val_to_slice, Array.make_val, decide_eq_true_eq,
    ← int, ← temporal, ← bool, ← byteLiteral, ← str, ← pk, ← sig] at h
  split_ifs at h <;> simp_all [Primitive]
  rw [← h, decide_eq_true_eq]
  rw [show ascii "datasig" = [100#u8, 97#u8, 116#u8, 97#u8, 115#u8, 105#u8, 103#u8] by decide]

private theorem appendDimension {dims out : alloc.vec.Vec Dim} {extra : Option Dim}
    (h : (match extra with | none => Result.ok dims | some d => dims.push d) = .ok out) :
    out.val = dims.val ++ extra.toList := by
  cases extra with
  | none => simp [← Result.ok_injective h]
  | some d => exact pushed h

private theorem sourceWire {a : WireType} {e : SourceType}
    (h : matches_source_type a e = .ok true) : SourceWire a e := by
  classical
  unfold matches_source_type at h
  obtain ⟨isSemantic, readSemantic, h⟩ := bindOk h
  simp only [lift, bind_ok] at h
  obtain ⟨isBytes, readBytes, h⟩ := bindOk h
  obtain ⟨dims, readDims, h⟩ := bindOk h
  obtain ⟨out, readOut, h⟩ := bindOk h
  have outEq := appendDimension readOut
  have semantics := semanticValue readSemantic
  have bytes : isBytes = true ↔ e.name.val = ascii "bytes" := by
    have literal : ascii "bytes" = [98#u8, 121#u8, 116#u8, 101#u8, 115#u8] := by decide
    rw [compared] at readBytes
    simpa [derefVal, ← literal] using congrArg (· = true) (Result.ok_injective readBytes).symm
  have byteWire (v : alloc.vec.Vec Dim) (accepted :
      matches_type a
        (Array.make 4#usize [98#u8, 121#u8, 116#u8, 101#u8] (by decide)).to_slice
        true v.deref = .ok true) : Wire a (ascii "byte") true v.val := by
    simpa [derefVal, ← byteLiteral] using wire accepted
  cases isSemantic with
  | true =>
    simp only [ite_true] at readDims
    simp only [ite_true] at h
    have dimsEq : dims.val = [.Fixed 32#usize] := pushed readDims
    simpa [SourceWire, semantics.mp rfl, outEq, dimsEq] using byteWire out h
  | false =>
    have notSemantic : ¬ Semantic e := fun sem => Bool.noConfusion (semantics.mpr sem)
    cases isBytes with
    | true =>
      simp only [Bool.false_eq_true, ite_false, ite_true] at readDims
      simp only [Bool.false_eq_true, ite_false, ite_true] at h
      have dimsEq : dims.val = [.Dynamic] := pushed readDims
      simpa [SourceWire, notSemantic, bytes.mp rfl, outEq, dimsEq] using byteWire out h
    | false =>
      have notBytes : e.name.val ≠ ascii "bytes" := fun eq => Bool.noConfusion (bytes.mpr eq)
      have dimsEq : dims.val = [] := by simpa using congrArg alloc.vec.Vec.val (Result.ok_injective
        (show Result.ok (alloc.vec.Vec.new Dim) = .ok dims from readDims)).symm
      simp only [Bool.false_eq_true, ite_false] at h
      obtain ⟨isPrimitive, readPrimitive, h⟩ := bindOk h
      have p : isPrimitive = decide (Primitive e.name.val) := by
        have iff := primitiveValue readPrimitive
        rw [derefVal] at iff
        cases isPrimitive <;> simp_all
      simpa [SourceWire, notSemantic, notBytes, derefVal, outEq, dimsEq, p] using wire h

private theorem annotation {a : Option SourceType} {e : SourceType}
    (h : matches_annotation a e = .ok true) : Annotation a e := by
  classical
  unfold matches_annotation at h
  obtain ⟨required, readRequired, h⟩ := bindOk h
  have semantics := semanticValue readRequired
  cases a with
  | none =>
    cases required <;> simp_all [Annotation]
  | some t =>
    obtain ⟨requiredTrue, h⟩ := boolPass h
    takeTrue h as names
    takeTrue h as targets
    have sameName := vecName names
    have sameActor := optNameEq targets
    have sameArray := arrayEq h
    have same : t = e := by cases t; cases e; simp_all
    simp [Annotation, semantics.mp requiredTrue, same]

private theorem argentFields {actual : Slice ArgentField} {source : Slice SourceField}
    (h : matches_argent_fields actual source = .ok true) : ArgentFields actual.val source.val := by
  unfold matches_argent_fields at h
  obtain ⟨lengthEq, loop⟩ := pass (by decide : false ≠ true) h
  refine ⟨by simpa using lengthEq, ?_⟩
  intro k bound
  refine coverLoop source.val.length (matches_argent_fields_loop actual source) true
    (fun j => ∃ a e, actual.val[j]? = some a ∧ source.val[j]? = some e ∧
      a.field.name = e.name ∧ a.virtual_slot = e.virtual_slot ∧
      SourceWire a.field.ty e.ty ∧ Annotation a.source_type e.ty) ?_ loop k bound
  intro i hi step
  rw [matches_argent_fields_loop.eq_def, ite_eq_left (show i < source.len from hi)] at step
  obtain ⟨a, readA, step⟩ := bindOk step
  obtain ⟨e, readE, step⟩ := bindOk step
  takeTrue step as names
  obtain ⟨slots, step⟩ := pass (by decide : false ≠ true) step
  takeTrue step as types
  takeTrue step as annotations
  obtain ⟨next, add, rest⟩ := bindOk step
  exact ⟨⟨a, e, sliceIndex readA, sliceIndex readE, vecName names,
    by simpa using slots, sourceWire types, annotation annotations⟩, next, increment add, rest⟩

private theorem silFields {actual : Slice WireField} {expected : Slice SilField}
    {canonical : Slice U8} (h : matches_sil_fields actual expected canonical = .ok true) :
    SilFields actual.val expected.val canonical.val := by
  classical
  unfold matches_sil_fields at h
  obtain ⟨lengthEq, loop⟩ := pass (by decide : false ≠ true) h
  refine ⟨by simpa using lengthEq, ?_⟩
  intro k bound
  refine coverLoop expected.val.length (matches_sil_fields_loop actual expected canonical) true
    (fun j => ∃ a e, actual.val[j]? = some a ∧ expected.val[j]? = some e ∧ a.name = e.name ∧
      if LocalState e.base then Wire a.ty canonical.val false e.dimensions.val
      else Wire a.ty e.base.name.val e.base.primitive e.dimensions.val) ?_ loop k bound
  intro i hi step
  rw [matches_sil_fields_loop.eq_def, ite_eq_left (show i < expected.len from hi)] at step
  obtain ⟨e, readE, step⟩ := bindOk step
  obtain ⟨a, readA, step⟩ := bindOk step
  obtain ⟨isLocal, readLocal, step⟩ := bindOk step
  obtain ⟨matched, readMatch, step⟩ := bindOk step
  takeTrue step as names
  obtain ⟨rfl, step⟩ := boolPass step
  obtain ⟨next, add, rest⟩ := bindOk step
  refine ⟨⟨a, e, sliceIndex readA, sliceIndex readE, vecName names, ?_⟩, next, increment add, rest⟩
  have localIff := localValue readLocal
  cases isLocal with
  | true =>
    simp only [ite_true] at readMatch
    simpa [localIff.mp rfl, derefVal] using wire readMatch
  | false =>
    have notLocal : ¬ LocalState e.base := fun sem => Bool.noConfusion (localIff.mpr sem)
    simp only [Bool.false_eq_true, ite_false] at readMatch
    simpa [notLocal, derefVal] using wire readMatch

private theorem aliasFields {actual : Slice WireField} {source : SourceRow}
    (h : matches_alias actual source = .ok true) : AliasFields actual.val source := by
  unfold matches_alias at h
  obtain ⟨ordinary, h⟩ := pass (by decide : false ≠ true) h
  obtain ⟨lengthEq, loop⟩ := pass (by decide : false ≠ true) h
  have sameLength : actual.val.length = source.fields.val.length := by simpa using lengthEq
  refine ⟨by simpa [core.option.Option.is_some] using ordinary, sameLength, ?_⟩
  rw [← sameLength]
  intro k bound
  refine coverLoop actual.val.length (matches_alias_loop actual source.fields) true
    (fun j => ∃ a e, actual.val[j]? = some a ∧ source.fields.val[j]? = some e ∧
      a.name = e.name ∧ e.virtual_slot = false ∧ SourceWire a.ty e.ty) ?_ loop k bound
  intro i hi step
  rw [matches_alias_loop.eq_def, ite_eq_left (show i < actual.len from hi)] at step
  obtain ⟨e, readE, step⟩ := bindOk step
  obtain ⟨slot, step⟩ := pass (by decide : false ≠ true) step
  obtain ⟨a, readA, step⟩ := bindOk step
  takeTrue step as names
  takeTrue step as types
  obtain ⟨next, add, rest⟩ := bindOk step
  exact ⟨⟨a, e, sliceIndex readA, vecIndex readE, (vecName names).symm,
    Bool.eq_false_iff.mpr slot, sourceWire types⟩, next, increment add, rest⟩

/-! Name lookup selects the first matching row. Keeping the first-match fact
makes it possible to rule out an extra row hidden behind a duplicate name. -/
private def Search (getName : α → List U8) (rows : List α) (nm : List U8)
    (start : Nat) (out : Option Usize) : Prop :=
  match out with
  | none => ∀ j row, start ≤ j → rows[j]? = some row → getName row ≠ nm
  | some i => start ≤ i.val ∧ ∃ row,
      rows[i.val]? = some row ∧ getName row = nm ∧
      ∀ j earlier, start ≤ j → j < i.val → rows[j]? = some earlier → getName earlier ≠ nm

private theorem searchEnd {getName : α → List U8} {rows : List α} {nm : List U8}
    {start : Nat} (outside : rows.length ≤ start) :
    Search getName rows nm start none := by
  intro j row ge atRow
  have := inside atRow
  omega

private theorem searchHere {getName : α → List U8} {rows : List α} {nm : List U8}
    {i : Usize} {row : α} (read : rows[i.val]? = some row) (found : getName row = nm) :
    Search getName rows nm i.val (some i) :=
  ⟨Nat.le_refl _, row, read, found, fun _ _ ge lt => (Nat.not_lt_of_ge ge lt).elim⟩

private theorem searchSkip {getName : α → List U8} {rows : List α} {nm : List U8}
    {i : Nat} {row : α} {out : Option Usize} (read : rows[i]? = some row)
    (different : getName row ≠ nm) (rest : Search getName rows nm (i + 1) out) :
    Search getName rows nm i out := by
  have skipped : ∀ j earlier, i ≤ j → rows[j]? = some earlier →
      getName earlier = nm → i + 1 ≤ j := by
    intro j earlier ge lookup sameName
    by_contra prior
    have : j = i := by omega
    subst j
    rw [read] at lookup
    cases Option.some.inj lookup
    exact different sameName
  cases out with
  | none =>
    intro j earlier ge lookup sameName
    exact rest j earlier (skipped j earlier ge lookup sameName) lookup sameName
  | some found =>
    obtain ⟨lower, foundRow, atRow, eq, before⟩ := rest
    exact ⟨by omega, foundRow, atRow, eq, fun j earlier ge lt lookup sameName =>
      before j earlier (skipped j earlier ge lookup sameName) lt lookup sameName⟩

private theorem sourceSearch (sources : Slice SourceRow) (nm : Slice U8) (i : Usize)
    (out : Option Usize) (h : source_index_loop sources nm i = .ok out) :
    Search (fun r : SourceRow => r.name.val) sources.val nm.val i.val out := by
  rw [source_index_loop.eq_def] at h
  by_cases hi : i < sources.len
  · rw [ite_eq_left hi] at h
    obtain ⟨row, readRow, h⟩ := bindOk h
    obtain ⟨equal, readName, h⟩ := bindOk h
    cases equal with
    | true =>
      have eq := Result.ok_injective h
      subst out
      exact searchHere (sliceIndex readRow) (by simpa only [derefVal] using nameEq readName)
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h
      obtain ⟨next, add, h⟩ := bindOk h
      have step := increment add
      have lt : i.val < sources.val.length := hi
      have rest := sourceSearch sources nm next out h
      rw [step] at rest
      exact searchSkip (sliceIndex readRow) (by simpa only [derefVal] using nameNe readName) rest
  · rw [ite_eq_right hi] at h
    cases Result.ok_injective h
    exact searchEnd (Nat.le_of_not_lt hi)
termination_by sources.val.length - i.val
decreasing_by omega

private theorem wireSearch (rows : Slice WireRow) (nm : Slice U8) (i : Usize)
    (out : Option Usize) (h : row_index_loop rows nm i = .ok out) :
    Search (fun r : WireRow => r.name.val) rows.val nm.val i.val out := by
  rw [row_index_loop.eq_def] at h
  by_cases hi : i < rows.len
  · rw [ite_eq_left hi] at h
    obtain ⟨row, readRow, h⟩ := bindOk h
    obtain ⟨equal, readName, h⟩ := bindOk h
    cases equal with
    | true =>
      have eq := Result.ok_injective h
      subst out
      exact searchHere (sliceIndex readRow) (by simpa only [derefVal] using nameEq readName)
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h
      obtain ⟨next, add, h⟩ := bindOk h
      have step := increment add
      have lt : i.val < rows.val.length := hi
      have rest := wireSearch rows nm next out h
      rw [step] at rest
      exact searchSkip (sliceIndex readRow) (by simpa only [derefVal] using nameNe readName) rest
  · rw [ite_eq_right hi] at h
    cases Result.ok_injective h
    exact searchEnd (Nat.le_of_not_lt hi)
termination_by rows.val.length - i.val
decreasing_by omega

private theorem searchFirst {getName : α → List U8} {rows : List α} {nm : List U8}
    {j : Usize} (h : Search getName rows nm (0#usize : Usize).val (some j)) :
    ∃ row, NamedAt getName rows nm j.val row := by
  obtain ⟨_, row, found, names, earlier⟩ := h
  exact ⟨row, found, names, fun k r lt read => earlier k r (by simp) lt read⟩

private theorem resolvedWire {rows : Slice WireRow} {nm : Slice U8} {j : Usize} {row : WireRow}
    (found : row_index rows nm = .ok (some j)) (read : Slice.index_usize rows j = .ok row) :
    NamedAt (fun r : WireRow => r.name.val) rows.val nm.val j.val row := by
  obtain ⟨other, witness⟩ := searchFirst (wireSearch rows nm 0#usize (some j) found)
  have lookup := sliceIndex read
  rw [witness.1] at lookup
  cases Option.some.inj lookup
  exact witness

private theorem sliceGet {s : Slice α} {i : Usize} {out : Option α}
    (h : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) s i = .ok out) :
    s.val[i.val]? = out := by
  exact Result.ok_injective h

private theorem initialSlots (len i : Usize) (v out : alloc.vec.Vec (Option α))
    (initial : v.val = List.replicate i.val none) (le : i.val ≤ len.val)
    (h : empty_slots_loop len v i = .ok out) : out.val = List.replicate len.val none := by
  rw [empty_slots_loop.eq_def] at h
  by_cases hi : i < len
  · rw [ite_eq_left hi] at h
    obtain ⟨next, push, h⟩ := bindOk h
    obtain ⟨j, add, h⟩ := bindOk h
    have step := increment add
    have lt : i.val < len.val := hi
    have nextPrefix : next.val = List.replicate j.val none := by
      rw [pushed push, initial, step, List.replicate_succ']
    exact initialSlots len j next out nextPrefix (by omega) h
  · rw [ite_eq_right hi] at h
    have eq : i.val = len.val := Nat.le_antisymm le (Nat.le_of_not_lt hi)
    rw [← Result.ok_injective h, initial, eq]
termination_by len.val - i.val
decreasing_by omega

private theorem emptySlots {len : Usize} {out : alloc.vec.Vec (Option α)}
    (h : empty_slots α len = .ok out) : out.val = List.replicate len.val none :=
  initialSlots len 0#usize _ out (by simp) (by simp) h

private theorem vecUpdate {v : alloc.vec.Vec α} {i : Usize} {old x : α}
    {back : α → alloc.vec.Vec α}
    (read : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = .ok (old, back))
    (bound : i.val < v.val.length) : (back x).val = v.val.set i.val x := by
  rw [alloc.vec.Vec.index_mut_slice_index] at read
  have spec := alloc.vec.Vec.index_mut_usize_spec v i bound
  rw [read, spec_ok] at spec
  rw [spec.2, alloc.vec.Vec.set_val_eq]

private def ArgentPosition (sources : Slice SourceRow) (actual : Slice ArgentRow)
    (i : Nat) (index : Usize) : Prop :=
  ∃ row declaration storage, actual.val[i]? = some row ∧
    NamedAt (fun r : SourceRow => r.name.val) sources.val row.name.val index.val declaration ∧
    SourceLayout sources.val declaration storage ∧ ArgentFields row.fields.val storage.fields.val

private theorem argentAdvance {sources : Slice SourceRow} {actual : Slice ArgentRow}
    {i index : Usize} {row : ArgentRow} {storage : SourceRow}
    {seen : alloc.vec.Vec (Option Usize)} (bound : index.val < seen.val.length)
    (h : (do
      let b ← matches_argent_fields row.fields.deref storage.fields.deref
      if b then
        let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) seen index
        let next ← i + 1#usize
        argent_loop sources actual (back (some index)) next
      else Result.ok (.Err (.ArgentRow i))) = .ok (.Ok ())) :
    ArgentFields row.fields.val storage.fields.val ∧
      ∃ updated next, updated.val = seen.val.set index.val (some index) ∧
        next.val = i.val + 1 ∧ argent_loop sources actual updated next = .ok (.Ok ()) := by
  takeTrue h as fields
  obtain ⟨⟨old, back⟩, update, h⟩ := bindOk h
  obtain ⟨next, add, rest⟩ := bindOk h
  exact ⟨by simpa only [derefVal] using argentFields fields,
    back (some index), next, vecUpdate update bound, increment add, rest⟩

private theorem argentStep {sources : Slice SourceRow} {actual : Slice ArgentRow} {i : Usize}
    {seen : alloc.vec.Vec (Option Usize)} (hi : i.val < actual.val.length)
    (h : argent_loop sources actual seen i = .ok (.Ok ())) :
    ∃ index updated next, ArgentPosition sources actual i.val index ∧
      seen.val[index.val]? = some none ∧ updated.val = seen.val.set index.val (some index) ∧
      next.val = i.val + 1 ∧ argent_loop sources actual updated next = .ok (.Ok ()) := by
  rw [argent_loop.eq_def, ite_eq_left (show i < actual.len from hi)] at h
  obtain ⟨row, readRow, h⟩ := bindOk h
  obtain ⟨found, search, h⟩ := bindOk h
  cases found with
  | none => simp at h
  | some index =>
    obtain ⟨old, readOld, h⟩ := bindOk h
    obtain ⟨unused, h⟩ := pass (by simp : core.result.Result.Err (Validator.check.structs.Error.ArgentRow i) ≠ .Ok ()) h
    have oldNone : old = none := by cases old <;> simp_all [core.option.Option.is_some]
    have slot := vecIndex readOld
    rw [oldNone] at slot
    obtain ⟨decl, readDecl, h⟩ := bindOk h
    obtain ⟨foundDecl, named⟩ := searchFirst (sourceSearch sources row.name.deref 0#usize _ search)
    have sameDecl := (sliceIndex readDecl).symm.trans named.1
    cases Option.some.inj sameDecl
    have named : NamedAt (fun r : SourceRow => r.name.val) sources.val row.name.val index.val decl := by
      simpa only [derefVal] using named
    have finish {storage : SourceRow}
        (layout : SourceLayout sources.val decl storage)
        (fields : ArgentFields row.fields.val storage.fields.val)
        (advance : ∃ updated next, updated.val = seen.val.set index.val (some index) ∧
          next.val = i.val + 1 ∧ argent_loop sources actual updated next = .ok (.Ok ())) :
        ∃ index updated next, ArgentPosition sources actual i.val index ∧
          seen.val[index.val]? = some none ∧ updated.val = seen.val.set index.val (some index) ∧
          next.val = i.val + 1 ∧ argent_loop sources actual updated next = .ok (.Ok ()) := by
      obtain ⟨updated, next, marked, step, rest⟩ := advance
      exact ⟨index, updated, next, ⟨row, decl, storage, sliceIndex readRow, named, layout, fields⟩,
        slot, marked, step, rest⟩
    cases base : decl.base with
    | none =>
      rw [base] at h
      obtain ⟨fields, advance⟩ := argentAdvance (inside slot) h
      exact finish (Or.inl ⟨base, rfl⟩) fields advance
    | some baseIndex =>
      rw [base] at h
      obtain ⟨foundStorage, readStorage, h⟩ := bindOk h
      cases foundStorage with
      | none => simp at h
      | some storage =>
        obtain ⟨ordinary, h⟩ := pass (by simp : core.result.Result.Err (Validator.check.structs.Error.ArgentRow i) ≠ .Ok ()) h
        obtain ⟨fields, advance⟩ := argentAdvance (inside slot) h
        exact finish (Or.inr ⟨baseIndex, base, sliceGet readStorage,
          by simpa [core.option.Option.is_some] using ordinary⟩) fields advance

/-- Collect the source indices selected by the accepted suffix in artifact
order. Writing each slot once makes the resulting list duplicate-free. -/
private theorem argentSuffix (sources : Slice SourceRow) (actual : Slice ArgentRow)
    (seen : alloc.vec.Vec (Option Usize)) (i : Usize)
    (h : argent_loop sources actual seen i = .ok (.Ok ())) :
    ∃ indices : List Usize, indices.length = actual.val.length - i.val ∧ indices.Nodup ∧
      (∀ idx ∈ indices, seen.val[idx.val]? = some none) ∧
      (∀ k idx, indices[k]? = some idx → ArgentPosition sources actual (i.val + k) idx) := by
  by_cases hi : i.val < actual.val.length
  · obtain ⟨index, updated, next, exactRow, slot, marked, step, rest⟩ := argentStep hi h
    obtain ⟨tail, len, unique, free, checked⟩ := argentSuffix sources actual updated next rest
    have bound := inside slot
    have headFresh : index ∉ tail := by
      intro member
      have old := free index member
      simp [marked, bound] at old
    refine ⟨index :: tail, by simp only [List.length_cons]; omega,
      List.nodup_cons.mpr ⟨headFresh, unique⟩, ?_, ?_⟩
    · intro idx member
      rcases List.mem_cons.mp member with rfl | member
      · exact slot
      · have ne : index.val ≠ idx.val := fun same =>
          headFresh (UScalar.eq_of_val_eq same ▸ member)
        simpa [marked, List.getElem?_set, ne] using free idx member
    · intro k idx lookup
      cases k with
      | zero =>
        have same : index = idx := Option.some.inj lookup
        simpa [← same] using exactRow
      | succ k =>
        have pos := checked k idx (by simpa only [List.getElem?_cons_succ] using lookup)
        simpa only [step, Nat.add_right_comm i.val 1 k, Nat.add_assoc, Nat.add_comm 1 k,
          Nat.succ_eq_add_one] using pos
  · exact ⟨[], by simp; omega, List.nodup_nil, by simp, by simp⟩
termination_by actual.val.length - i.val
decreasing_by omega

private theorem argentCoverage {sources : Slice SourceRow} {rows : Slice ArgentRow}
    (h : argent sources rows = .ok (.Ok ())) : ArgentCoverage sources.val rows.val := by
  classical
  unfold argent at h
  obtain ⟨compare, h⟩ := pass (by simp : core.result.Result.Err Validator.check.structs.Error.ArgentCount ≠ .Ok ()) h
  have counts : sources.val.length = rows.val.length := by simpa using compare
  obtain ⟨seen, init, loop⟩ := bindOk h
  obtain ⟨indices, len, unique, _, checked⟩ := argentSuffix sources rows seen 0#usize loop
  have zero : (0#usize : Usize).val = 0 := rfl
  simp only [zero, Nat.sub_zero, Nat.zero_add] at len checked
  let indexOf (i : Fin rows.val.length) : Usize := indices[i.val]'(by rw [len]; exact i.isLt)
  have assigned (i : Fin rows.val.length) :
      ArgentPosition sources rows i.val (indexOf i) :=
    checked i.val (indexOf i) (List.getElem?_eq_getElem _)
  let position (i : Fin rows.val.length) : Fin sources.val.length :=
    ⟨(indexOf i).val, by
      obtain ⟨_, _, _, _, named, _, _⟩ := assigned i
      exact inside named.1⟩
  have injective : Function.Injective position := by
    intro i j eq
    have sameVal : (indexOf i).val = (indexOf j).val := congrArg (fun x : Fin sources.val.length => x.val) eq
    have hi : i.val < indices.length := len.symm ▸ i.isLt
    have hj : j.val < indices.length := len.symm ▸ j.isLt
    exact Fin.ext ((unique.getElem_inj_iff (hi := hi) (hj := hj)).mp
      (UScalar.eq_of_val_eq sameVal))
  have bijective := (Fintype.bijective_iff_injective_and_card position).mpr
    ⟨injective, by simpa using counts.symm⟩
  exact ⟨Equiv.ofBijective position bijective, assigned⟩

private def keyOf (contracts : List Contract) (id : Identity) : Option MergeKey := do
  match id with
  | .Source idx => some (.source idx)
  | .Physical atContract atBinding =>
    let contract ← contracts[atContract.val]?
    let pb ← contract.physical.val[atBinding.val]?
    some (.physical pb.source pb.fields.val)

private theorem samePhysical {a b : PhysicalBinding} (h : same_physical a b = .ok true) :
    a.source = b.source ∧ a.fields.val = b.fields.val := by
  unfold same_physical at h
  obtain ⟨eqSource, h⟩ := pass (by decide : false ≠ true) h
  obtain ⟨eqLength, loop⟩ := pass (by decide : false ≠ true) h
  have len : a.fields.val.length = b.fields.val.length := by simpa using eqLength
  refine ⟨UScalar.eq_of_val_eq (by simpa using eqSource), List.ext_getElem? ?_⟩
  intro k
  by_cases bound : k < a.fields.val.length
  · refine coverLoop a.fields.val.length (same_physical_loop a.fields b.fields) true
      (fun j => a.fields.val[j]? = b.fields.val[j]?) ?_ loop k bound
    intro i hi h
    rw [same_physical_loop.eq_def, ite_eq_left
      (show i < a.fields.len from hi)] at h
    obtain ⟨lhs, readLhs, h⟩ := bindOk h
    obtain ⟨rhs, readRhs, h⟩ := bindOk h
    obtain ⟨equal, h⟩ := pass (by decide : false ≠ true) h
    obtain ⟨next, add, rest⟩ := bindOk h
    have eq : lhs = rhs := UScalar.eq_of_val_eq (by simpa using equal)
    exact ⟨by rw [vecIndex readLhs, vecIndex readRhs, eq], next, increment add, rest⟩
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

private theorem sameIdentity {contracts : Slice Contract} {a b : Identity}
    (h : same_identity contracts a b = .ok true) :
    ∃ key, keyOf contracts.val a = some key ∧ keyOf contracts.val b = some key := by
  cases a <;> cases b <;> simp only [same_identity] at h
  · rename_i i j
    have equal : i = j := by simpa using h
    exact ⟨_, rfl, congrArg (fun i => some (MergeKey.source i)) equal.symm⟩
  · simp at h
  · simp at h
  · obtain ⟨lhs, readLhs, h⟩ := bindOk h
    obtain ⟨lBinding, readLBinding, h⟩ := bindOk h
    obtain ⟨rhs, readRhs, h⟩ := bindOk h
    obtain ⟨rBinding, readRBinding, h⟩ := bindOk h
    obtain ⟨source, fields⟩ := samePhysical h
    exact ⟨.physical lBinding.source lBinding.fields.val,
      by simp [keyOf, sliceIndex readLhs, vecIndex readLBinding],
      by simp [keyOf, sliceIndex readRhs, vecIndex readRBinding, source, fields]⟩

private theorem firstUnique {getName : α → List U8} {rows : List α} {nm : List U8}
    {i j : Nat} {a b : α} (left : NamedAt getName rows nm i a)
    (right : NamedAt getName rows nm j b) : i = j := by
  by_contra ne
  rcases Nat.lt_or_gt_of_ne ne with earlier | later
  · exact right.2.2 i a earlier left.1 left.2.1
  · exact left.2.2 j b later right.1 right.2.1

/-- The source candidate is available from the start. Physical candidates
are discovered in vector order. The invariant tracks all candidates so far. -/
private def CandidateBefore (sources : List SourceRow) (contract : Contract) (nm : List U8)
    (stop : Nat) (key : MergeKey) : Prop :=
  match key with
  | .source i => ∃ row, NamedAt (fun r : SourceRow => r.name.val) sources nm i.val row
  | .physical src fields => ∃ (j : Nat) (pb : PhysicalBinding), j < stop ∧ contract.physical.val[j]? = some pb ∧
      pb.name.val = nm ∧ pb.source = src ∧ pb.fields.val = fields

private theorem candidateStep {sources : List SourceRow} {contract : Contract} {nm : List U8}
    {i : Nat} {pb : PhysicalBinding} {key : MergeKey}
    (read : contract.physical.val[i]? = some pb) :
    CandidateBefore sources contract nm (i + 1) key ↔
      CandidateBefore sources contract nm i key ∨
        (pb.name.val = nm ∧ key = .physical pb.source pb.fields.val) := by
  cases key with
  | source idx => simp [CandidateBefore]
  | physical src fields =>
    constructor
    · rintro ⟨j, other, bound, lookup, names, srcEq, fieldEq⟩
      by_cases here : j = i
      · subst j
        rw [read] at lookup
        cases Option.some.inj lookup
        exact Or.inr ⟨names, by rw [srcEq, fieldEq]⟩
      · exact Or.inl ⟨j, other, by omega, lookup, names, srcEq, fieldEq⟩
    · rintro (⟨j, other, bound, lookup, names, srcEq, fieldEq⟩ | ⟨names, equal⟩)
      · exact ⟨j, other, by omega, lookup, names, srcEq, fieldEq⟩
      · cases equal
        exact ⟨i, pb, by omega, read, names, rfl, rfl⟩

private theorem allCandidates {sources : List SourceRow} {contract : Contract} {nm : List U8}
    {stop : Nat} {key : MergeKey} (bound : contract.physical.val.length ≤ stop) :
    CandidateBefore sources contract nm stop key ↔ IdentityCandidate sources contract nm key := by
  cases key with
  | source idx => rfl
  | physical src fields =>
    constructor
    · rintro ⟨j, pb, _, read, names, srcEq, fieldEq⟩
      exact ⟨pb, List.mem_iff_getElem?.mpr ⟨j, read⟩, names, srcEq, fieldEq⟩
    · rintro ⟨pb, member, names, srcEq, fieldEq⟩
      obtain ⟨j, read⟩ := List.mem_iff_getElem?.mp member
      have := inside read
      exact ⟨j, pb, by omega, read, names, srcEq, fieldEq⟩

private def BindingPrefix (sources : List SourceRow) (contracts : List Contract)
    (contract : Contract) (nm : List U8) (stop : Nat) (id : Option Identity) : Prop :=
  match id with
  | none => ∀ key, ¬ CandidateBefore sources contract nm stop key
  | some id => ∃ key, keyOf contracts id = some key ∧
      CandidateBefore sources contract nm stop key ∧
      ∀ other, CandidateBefore sources contract nm stop other → other = key

private theorem bindingInitial {sources : Slice SourceRow} {contracts : List Contract}
    {contract : Contract} {nm : Slice U8} {found : Option Usize}
    (h : source_index sources nm = .ok found) :
    BindingPrefix sources.val contracts contract nm.val 0 (found.map Identity.Source) := by
  have source := sourceSearch sources nm 0#usize found h
  cases found with
  | none =>
    intro key candidate
    cases key with
    | source idx =>
      obtain ⟨row, read, names, _⟩ := candidate
      exact source idx.val row (by simp) read names
    | physical src fields =>
      obtain ⟨j, _, bound, _⟩ := candidate
      omega
  | some idx =>
    obtain ⟨row, named⟩ := searchFirst source
    refine ⟨.source idx, rfl, ⟨row, named⟩, ?_⟩
    intro key candidate
    cases key with
    | source other =>
      obtain ⟨otherRow, otherNamed⟩ := candidate
      have eq : other = idx := UScalar.eq_of_val_eq (firstUnique otherNamed named)
      rw [eq]
    | physical src fields =>
      obtain ⟨j, _, bound, _⟩ := candidate
      omega

private theorem bindingSkip {sources : List SourceRow} {contracts : List Contract}
    {contract : Contract} {nm : List U8} {i : Nat} {pb : PhysicalBinding} {current : Option Identity}
    (lookup : contract.physical.val[i]? = some pb) (different : pb.name.val ≠ nm)
    (prior : BindingPrefix sources contracts contract nm i current) :
    BindingPrefix sources contracts contract nm (i + 1) current := by
  have same (key : MergeKey) :
      CandidateBefore sources contract nm (i + 1) key ↔ CandidateBefore sources contract nm i key := by
    simp [candidateStep lookup, different]
  cases current <;> simpa only [BindingPrefix, same] using prior

private theorem bindingAdvance {sources : List SourceRow} {contracts : List Contract}
    {contract : Contract} {nm : List U8} {i : Nat} {pb : PhysicalBinding}
    {current : Option Identity} {id : Identity}
    (lookup : contract.physical.val[i]? = some pb) (names : pb.name.val = nm)
    (resolved : keyOf contracts id = some (.physical pb.source pb.fields.val))
    (prior : BindingPrefix sources contracts contract nm i current)
    (agrees : ∀ previous, current = some previous →
      keyOf contracts previous = some (.physical pb.source pb.fields.val)) :
    BindingPrefix sources contracts contract nm (i + 1) (some id) := by
  refine ⟨.physical pb.source pb.fields.val, resolved, (candidateStep lookup).mpr (Or.inr ⟨names, rfl⟩), ?_⟩
  intro key candidate
  rcases (candidateStep lookup).mp candidate with earlier | ⟨_, same⟩
  · cases current with
    | none => exact (prior key earlier).elim
    | some previous =>
      obtain ⟨priorKey, marked, _, agreement⟩ := prior
      exact (agreement key earlier).trans (Option.some.inj (marked.symm.trans (agrees previous rfl)))
  · exact same

private theorem bindingScan (sources : Slice SourceRow) (contracts : Slice Contract)
    (atContract : Usize) (contract : Contract)
    (lookup : contracts.val[atContract.val]? = some contract) (nm : Slice U8)
    (current : Option Identity) (i : Usize) (out : Identity)
    (prior : BindingPrefix sources.val contracts.val contract nm.val i.val current)
    (h : binding_loop contracts atContract nm contract.physical current i = .ok (some out)) :
    ∃ key, keyOf contracts.val out = some key ∧ NamedIdentity sources.val contract nm.val key := by
  rw [binding_loop.eq_def] at h
  by_cases hi : i.val < contract.physical.val.length
  · rw [ite_eq_left (show i < contract.physical.len from hi)] at h
    obtain ⟨pb, readBinding, h⟩ := bindOk h
    obtain ⟨same, readName, h⟩ := bindOk h
    have lookedUp := vecIndex readBinding
    have advance {id : Option Identity}
        (nextPrior : BindingPrefix sources.val contracts.val contract nm.val (i.val + 1) id)
        (tail : (do let next ← i + 1#usize
                    binding_loop contracts atContract nm contract.physical id next) = .ok (some out)) :
        ∃ key, keyOf contracts.val out = some key ∧ NamedIdentity sources.val contract nm.val key := by
      obtain ⟨next, add, rest⟩ := bindOk tail
      have step := increment add
      exact bindingScan sources contracts atContract contract lookup nm id next out (step.symm ▸ nextPrior) rest
    cases same with
    | false =>
      exact advance (bindingSkip lookedUp (by simpa only [derefVal] using nameNe readName) prior) h
    | true =>
      have names : pb.name.val = nm.val := by simpa only [derefVal] using nameEq readName
      have key : keyOf contracts.val (.Physical atContract i) = some (.physical pb.source pb.fields.val) := by
        simp [keyOf, lookup, lookedUp]
      cases current with
      | none =>
        exact advance (bindingAdvance lookedUp names key prior (by simp)) h
      | some previous =>
        simp only [ite_true] at h
        takeTrue h as agreement
        obtain ⟨common, priorKey, currentKey⟩ := sameIdentity agreement
        exact advance (bindingAdvance lookedUp names key prior (fun other eq => by
          cases Option.some.inj eq
          exact priorKey.trans (currentKey.symm.trans key))) h
  · rw [ite_eq_right (show ¬ i < contract.physical.len from hi)] at h
    rw [Result.ok_injective h] at prior
    obtain ⟨key, resolved, candidate, agreed⟩ := prior
    have all : ∀ {other}, CandidateBefore sources.val contract nm.val i.val other ↔
        IdentityCandidate sources.val contract nm.val other :=
      allCandidates (Nat.le_of_not_lt hi)
    exact ⟨key, resolved, all.mp candidate, fun _ candidate => agreed _ (all.mpr candidate)⟩
termination_by contract.physical.val.length - i.val
decreasing_by omega

private theorem bindingResolved {sources : Slice SourceRow} {contracts : Slice Contract}
    {atContract : Usize} {contract : Contract} (lookup : contracts.val[atContract.val]? = some contract)
    {nm : Slice U8} {id : Identity} (h : binding sources contracts atContract nm = .ok (some id)) :
    ∃ key, keyOf contracts.val id = some key ∧ NamedIdentity sources.val contract nm.val key := by
  unfold binding at h
  obtain ⟨c, readContract, h⟩ := bindOk h
  have same := (sliceIndex readContract).symm.trans lookup
  cases Option.some.inj same
  obtain ⟨source, search, h⟩ := bindOk h
  have prior : BindingPrefix sources.val contracts.val contract nm.val (0#usize : Usize).val
      (source.map Identity.Source) := bindingInitial search
  cases source <;> simp only [bind_ok] at h <;>
    exact bindingScan sources contracts atContract contract lookup nm _ 0#usize id prior h

private def HasFrom (rows : List α) (property : α → Prop) (i : Nat) : Prop :=
  ∃ j x, i ≤ j ∧ rows[j]? = some x ∧ property x

private theorem hasFromNext {rows : List α} {property : α → Prop} {i : Nat} {x : α}
    (read : rows[i]? = some x) :
    HasFrom rows property i ↔ property x ∨ HasFrom rows property (i + 1) := by
  constructor
  · rintro ⟨j, y, ge, lookup, good⟩
    by_cases same : j = i
    · subst j
      rw [read] at lookup
      cases Option.some.inj lookup
      exact Or.inl good
    · exact Or.inr ⟨j, y, by omega, lookup, good⟩
  · rintro (good | ⟨j, y, ge, lookup, good⟩)
    · exact ⟨i, x, le_rfl, read, good⟩
    · exact ⟨j, y, by omega, lookup, good⟩

private theorem hasFromZero {rows : List α} {property : α → Prop} :
    HasFrom rows property (0#usize : Usize).val ↔ ∃ x ∈ rows, property x := by
  have zero : (0#usize : Usize).val = 0 := rfl
  simp only [HasFrom, List.mem_iff_getElem?, zero, Nat.zero_le, true_and]
  exact ⟨fun ⟨j, x, atIndex, good⟩ => ⟨x, ⟨j, atIndex⟩, good⟩,
    fun ⟨x, ⟨j, atIndex⟩, good⟩ => ⟨j, x, atIndex, good⟩⟩

private theorem hasNonePast {rows : List α} {property : α → Prop} {i : Nat}
    (outside : rows.length ≤ i) : ¬ HasFrom rows property i := by
  rintro ⟨j, _, ge, read, _⟩
  have := inside read
  omega

private theorem stateReference (fields : Slice SilField) (i : Usize) (b : Bool)
    (h : references_state_loop fields i = .ok b) :
    b = true ↔ HasFrom fields.val (fun field => LocalState field.base) i.val := by
  rw [references_state_loop.eq_def] at h
  by_cases hi : i.val < fields.val.length
  · rw [ite_eq_left (show i < fields.len from hi)] at h
    obtain ⟨field, readField, h⟩ := bindOk h
    obtain ⟨isLocal, readLocal, h⟩ := bindOk h
    rw [hasFromNext (sliceIndex readField), ← localValue readLocal]
    cases isLocal with
    | true =>
      cases Result.ok_injective h
      simp
    | false =>
      simp only [Bool.false_eq_true, false_or, ite_false] at *
      obtain ⟨next, add, h⟩ := bindOk h
      have step := increment add
      simpa only [step] using stateReference fields next b h
  · rw [ite_eq_right (show ¬ i < fields.len from hi)] at h
    cases Result.ok_injective h
    simp [hasNonePast (Nat.le_of_not_lt hi)]
termination_by fields.val.length - i.val
decreasing_by omega

private theorem aliasReference (rows : Slice SilRow) (i : Usize) (b : Bool)
    (h : needs_alias_loop rows i = .ok b) :
    b = true ↔ HasFrom rows.val
      (fun r => ∃ f ∈ r.fields.val, LocalState f.base) i.val := by
  rw [needs_alias_loop.eq_def] at h
  by_cases hi : i.val < rows.val.length
  · rw [ite_eq_left (show i < rows.len from hi)] at h
    obtain ⟨row, readRow, h⟩ := bindOk h
    obtain ⟨hasState, readState, h⟩ := bindOk h
    have witness : hasState = true ↔ ∃ f ∈ row.fields.val, LocalState f.base := by
      simpa only [derefVal] using (stateReference row.fields.deref 0#usize hasState readState).trans hasFromZero
    rw [hasFromNext (sliceIndex readRow), ← witness]
    cases hasState with
    | true =>
      cases Result.ok_injective h
      simp
    | false =>
      simp only [Bool.false_eq_true, false_or, ite_false] at *
      obtain ⟨next, add, h⟩ := bindOk h
      have step := increment add
      simpa only [step] using aliasReference rows next b h
  · rw [ite_eq_right (show ¬ i < rows.len from hi)] at h
    cases Result.ok_injective h
    simp [hasNonePast (Nat.le_of_not_lt hi)]
termination_by rows.val.length - i.val
decreasing_by omega

private theorem needsAliasValue {contract : Contract} {b : Bool}
    (h : needs_alias contract.structs.deref = .ok b) : b = true ↔ NeedsAlias contract := by
  simpa only [NeedsAlias, derefVal] using (aliasReference contract.structs.deref 0#usize b h).trans hasFromZero

/-! Each occupied slot describes a genuine origin of the ABI row. Later
claims leave that slot intact and validate the new origin against its key. -/
private def Stable (before after : List (Option Identity)) : Prop :=
  before.length = after.length ∧
    ∀ (j : Nat) id, before[j]? = some (some id) → after[j]? = some (some id)

private theorem stableRefl (slots : List (Option Identity)) : Stable slots slots :=
  ⟨rfl, fun _ _ h => h⟩

private theorem stableTrans {old mid new : List (Option Identity)}
    (first : Stable old mid) (last : Stable mid new) : Stable old new :=
  ⟨first.1.trans last.1, fun j id h => last.2 j id (first.2 j id h)⟩

private def Marked (contracts : List Contract) (slots : List (Option Identity))
    (j : Nat) (key : MergeKey) : Prop :=
  ∃ id, slots[j]? = some (some id) ∧ keyOf contracts id = some key

private def Known (sources : List SourceRow) (contracts : List Contract) (rows : List WireRow)
    (slots : List (Option Identity)) : Prop :=
  ∀ (j : Nat) id, slots[j]? = some (some id) →
    ∃ key, keyOf contracts id = some key ∧ Origin sources contracts rows j key

private theorem markedLater {contracts : List Contract} {before after : List (Option Identity)}
    {j : Nat} {key : MergeKey} (step : Stable before after)
    (earlier : Marked contracts before j key) : Marked contracts after j key := by
  obtain ⟨id, mark, resolved⟩ := earlier
  exact ⟨id, step.2 j id mark, resolved⟩

private theorem contractLater {sources : List SourceRow} {contracts : List Contract}
    {rows : List WireRow} {before after : List (Option Identity)} {contract : Contract}
    (step : Stable before after)
    (earlier : AtContract sources contract rows (Marked contracts before)) :
    AtContract sources contract rows (Marked contracts after) := by
  obtain ⟨source, bound, declarations, aliasRow⟩ := earlier
  refine ⟨source, bound, ?_, ?_⟩
  · intro retained member
    obtain ⟨j, key, marked, row⟩ := declarations retained member
    exact ⟨j, key, markedLater step marked, row⟩
  · intro needed
    obtain ⟨j, key, marked, row⟩ := aliasRow needed
    exact ⟨j, key, markedLater step marked, row⟩

private theorem sliceUpdate {v : Slice α} {i : Usize} {old : α} {back : α → Slice α}
    (read : Slice.index_mut_usize v i = .ok (old, back)) :
    v.val[i.val]? = some old ∧ ∀ x, (back x).val = v.val.set i.val x := by
  unfold Slice.index_mut_usize at read
  obtain ⟨value, index, read⟩ := bindOk read
  cases Result.ok_injective read
  exact ⟨sliceIndex index, fun _ => Slice.set_val_eq ..⟩

private theorem acceptedClaim {sources : List SourceRow} {contracts : Slice Contract}
    {rows : List WireRow} {seen : Slice (Option Identity)} {i : Usize}
    {old new : Option Identity} {back : Option Identity → Slice (Option Identity)}
    {id : Identity} {key : MergeKey}
    (resolved : keyOf contracts.val id = some key) (origin : Origin sources contracts.val rows i.val key)
    (prior : Known sources contracts.val rows seen.val)
    (slot : Slice.index_mut_usize seen i = .ok (old, back))
    (result : claim contracts old id = .ok (true, new)) :
    Stable seen.val (back new).val ∧ Known sources contracts.val rows (back new).val ∧
      Marked contracts.val (back new).val i.val key := by
  obtain ⟨oldValue, update⟩ := sliceUpdate slot
  have bound := inside oldValue
  unfold claim at result
  cases old with
  | none =>
    have resultEq : some id = new := congrArg Prod.snd (Result.ok_injective result)
    subst new
    have post : (back (some id)).val[i.val]? = some (some id) := by simp [update, bound]
    have away {j : Nat} (different : i.val ≠ j) :
        (back (some id)).val[j]? = seen.val[j]? := by simp [update, different]
    refine ⟨⟨by simp [update], ?_⟩, ?_, id, post, resolved⟩
    · intro j previous earlier
      by_cases here : i.val = j
      · rw [← here, oldValue] at earlier
        simp at earlier
      · rwa [away here]
    · intro j previous claimed
      by_cases here : i.val = j
      · subst j
        rw [post] at claimed
        have eq := Option.some.inj (Option.some.inj claimed)
        exact ⟨key, eq ▸ resolved, origin⟩
      · exact prior j previous ((away here).symm.trans claimed)
  | some previous =>
    obtain ⟨b, agree, result⟩ := bindOk result
    have resultEq := Result.ok_injective result
    cases resultEq
    obtain ⟨common, priorKey, currentKey⟩ := sameIdentity agree
    have equal := Option.some.inj (currentKey.symm.trans resolved)
    have unchanged : (back (some previous)).val = seen.val := by
      obtain ⟨hi, atIndex⟩ := List.getElem?_eq_some_iff.mp oldValue
      rw [update, ← atIndex, List.set_getElem_self]
    rw [unchanged]
    exact ⟨stableRefl _, prior, previous, oldValue, equal ▸ priorKey⟩

private theorem retainedStep {sources : Slice SourceRow} {contracts : Slice Contract}
    {atContract : Usize} {contract : Contract} {source : SourceRow} {actual : Slice WireRow}
    {seen final : Slice (Option Identity)} {i : Usize}
    (atRow : contracts.val[atContract.val]? = some contract)
    (sourceRow : sources.val[contract.source.val]? = some source)
    (prior : Known sources.val contracts.val actual.val seen.val)
    (hi : i.val < contract.structs.val.length)
    (h : sil_declarations_loop sources contracts atContract source.name.deref actual seen contract i =
      .ok (true, final)) :
    ∃ retained j key updated next, contract.structs.val[i.val]? = some retained ∧
      RetainedRow sources.val contract source retained actual.val j key ∧
      Marked contracts.val updated.val j key ∧ Stable seen.val updated.val ∧
      Known sources.val contracts.val actual.val updated.val ∧ next.val = i.val + 1 ∧
      sil_declarations_loop sources contracts atContract source.name.deref actual updated contract next =
        .ok (true, final) := by
  rw [sil_declarations_loop.eq_def, ite_eq_left (show i < contract.structs.len from hi)] at h
  obtain ⟨retained, readRetained, h⟩ := bindOk h
  obtain ⟨found, search, h⟩ := bindOk h
  cases found with
  | none => simp at h
  | some j =>
    obtain ⟨id, named, h⟩ := bindOk h
    cases id with
    | none => simp at h
    | some id =>
      simp only [lift, bind_ok] at h
      takeFalse h as notState
      obtain ⟨row, readRow, h⟩ := bindOk h
      takeTrue h as fields
      obtain ⟨⟨old, back⟩, slot, h⟩ := bindOk h
      obtain ⟨⟨ok, new⟩, claimRead, h⟩ := bindOk h
      cases ok with
      | false => simp at h
      | true =>
        obtain ⟨next, add, rest⟩ := bindOk h
        obtain ⟨key, resolved, identity⟩ := bindingResolved atRow named
        have rowExact : RetainedRow sources.val contract source retained actual.val j.val key :=
          ⟨row, by simpa only [derefVal] using resolvedWire search readRow,
            by simpa only [derefVal, Array.val_to_slice, Array.make_val, ← stateLiteral] using nameNe notState,
            by simpa only [derefVal] using silFields fields, by simpa only [derefVal] using identity⟩
        have contractMember := List.mem_iff_getElem?.mpr ⟨atContract.val, atRow⟩
        have retainedMember := List.mem_iff_getElem?.mpr ⟨i.val, vecIndex readRetained⟩
        have origin : Origin sources.val contracts.val actual.val j.val key :=
          ⟨contract, contractMember, source, sourceRow, Or.inl ⟨retained, retainedMember, rowExact⟩⟩
        obtain ⟨stable, known, marked⟩ := acceptedClaim resolved origin prior slot claimRead
        exact ⟨retained, j.val, key, back new, next, vecIndex readRetained, rowExact,
          marked, stable, known, increment add, rest⟩

private theorem retainedSuffix (sources : Slice SourceRow) (contracts : Slice Contract)
    (atContract : Usize) (contract : Contract) (source : SourceRow) (actual : Slice WireRow)
    (seen final : Slice (Option Identity)) (i : Usize)
    (atRow : contracts.val[atContract.val]? = some contract)
    (sourceRow : sources.val[contract.source.val]? = some source)
    (prior : Known sources.val contracts.val actual.val seen.val)
    (h : sil_declarations_loop sources contracts atContract source.name.deref actual seen contract i =
      .ok (true, final)) :
    Stable seen.val final.val ∧ Known sources.val contracts.val actual.val final.val ∧
    ∀ k retained, i.val ≤ k → contract.structs.val[k]? = some retained → ∃ j key,
      Marked contracts.val final.val j key ∧
        RetainedRow sources.val contract source retained actual.val j key := by
  by_cases hi : i.val < contract.structs.val.length
  · obtain ⟨retained, j, key, updated, next, lookup, exactRow, marked, preserve, known, advance, rest⟩ :=
      retainedStep atRow sourceRow prior hi h
    obtain ⟨stable, known, checked⟩ := retainedSuffix sources contracts atContract contract source
      actual updated final next atRow sourceRow known rest
    refine ⟨stableTrans preserve stable, known, ?_⟩
    intro k row ge read
    by_cases here : k = i.val
    · subst k
      rw [lookup] at read
      cases Option.some.inj read
      exact ⟨j, key, markedLater stable marked, exactRow⟩
    · exact checked k row (by omega) read
  · rw [sil_declarations_loop.eq_def, ite_eq_right (show ¬ i < contract.structs.len from hi)] at h
    have eq : seen = final := congrArg Prod.snd (Result.ok_injective h)
    subst final
    refine ⟨stableRefl _, prior, ?_⟩
    intro k row ge read
    have := inside read
    omega
termination_by contract.structs.val.length - i.val
decreasing_by omega

private theorem contractStep {sources : Slice SourceRow} {contracts : Slice Contract}
    {atContract : Usize} {actual : Slice WireRow} {seen final : Slice (Option Identity)}
    (prior : Known sources.val contracts.val actual.val seen.val)
    (h : sil_contract sources contracts atContract actual seen = .ok (true, final)) :
    Stable seen.val final.val ∧ Known sources.val contracts.val actual.val final.val ∧
      ∃ contract, contracts.val[atContract.val]? = some contract ∧
        AtContract sources.val contract actual.val (Marked contracts.val final.val) := by
  unfold sil_contract at h
  obtain ⟨contract, readContract, h⟩ := bindOk h
  obtain ⟨found, readSource, h⟩ := bindOk h
  cases found with
  | none => simp at h
  | some source =>
    have atRow := sliceIndex readContract
    have atSource := sliceGet readSource
    obtain ⟨⟨b, afterDecls⟩, declarations, h⟩ := bindOk h
    cases b with
    | false => simp at h
    | true =>
      unfold sil_declarations at declarations
      obtain ⟨c, readC, declarations⟩ := bindOk declarations
      have same : c = contract := Option.some.inj ((sliceIndex readC).symm.trans atRow)
      subst c
      obtain ⟨stable, known, retained⟩ := retainedSuffix sources contracts atContract contract source
        actual seen afterDecls 0#usize atRow atSource prior declarations
      obtain ⟨needed, readNeeded, h⟩ := bindOk h
      have needs := needsAliasValue readNeeded
      have completeDecls {later : Slice (Option Identity)} (preserved : Stable afterDecls.val later.val) :
          ∀ row ∈ contract.structs.val, ∃ j key,
            Marked contracts.val later.val j key ∧
              RetainedRow sources.val contract source row actual.val j key := by
        intro row member
        obtain ⟨k, lookup⟩ := List.mem_iff_getElem?.mp member
        obtain ⟨j, key, marked, exactRow⟩ := retained k row (by simp) lookup
        exact ⟨j, key, markedLater preserved marked, exactRow⟩
      cases needed with
      | false =>
        have eq : afterDecls = final := congrArg Prod.snd (Result.ok_injective h)
        subst final
        exact ⟨stable, known, contract, atRow, source, atSource, completeDecls (stableRefl _),
          fun needed => Bool.noConfusion (needs.mpr needed)⟩
      | true =>
        obtain ⟨foundIndex, indexRead, h⟩ := bindOk h
        cases foundIndex with
        | none => simp at h
        | some j =>
          obtain ⟨foundId, bindingRead, h⟩ := bindOk h
          cases foundId with
          | none => simp at h
          | some id =>
            obtain ⟨row, rowRead, h⟩ := bindOk h
            takeTrue h as sourceFields
            takeTrue h as runtimeFields
            obtain ⟨⟨old, back⟩, slot, h⟩ := bindOk h
            obtain ⟨⟨ok, new⟩, claimRead, h⟩ := bindOk h
            have eq : (ok, back new) = (true, final) := Result.ok_injective h
            cases eq
            obtain ⟨key, resolved, identity⟩ := bindingResolved atRow bindingRead
            have exactRow : AliasRow sources.val contract source actual.val j.val key :=
              ⟨row, by simpa only [derefVal] using resolvedWire indexRead rowRead,
                by simpa only [derefVal] using aliasFields sourceFields,
                by simpa only [derefVal] using silFields runtimeFields,
                by simpa only [derefVal] using identity⟩
            have origin : Origin sources.val contracts.val actual.val j.val key :=
              ⟨contract, List.mem_iff_getElem?.mpr ⟨atContract.val, atRow⟩, source, atSource,
                Or.inr ⟨needs.mp rfl, exactRow⟩⟩
            obtain ⟨stableAlias, knownAlias, marked⟩ := acceptedClaim resolved origin known slot claimRead
            exact ⟨stableTrans stable stableAlias, knownAlias, contract, atRow, source, atSource,
              completeDecls stableAlias, fun _ => ⟨j.val, key, marked, exactRow⟩⟩

private theorem everySlot {seen : Slice (Option Identity)} (h : all_claimed seen = .ok true) :
    ∀ j, j < seen.val.length → ∃ id, seen.val[j]? = some (some id) := by
  intro j bound
  refine coverLoop seen.val.length (all_claimed_loop seen) true
    (fun k => ∃ id, seen.val[k]? = some (some id)) ?_ h j bound
  intro i hi h
  rw [all_claimed_loop.eq_def, ite_eq_left (show i < seen.len from hi)] at h
  obtain ⟨id, read, h⟩ := bindOk h
  cases id with
  | none => simp [core.option.Option.is_none] at h
  | some id =>
    simp only [core.option.Option.is_none] at h
    obtain ⟨next, add, rest⟩ := bindOk h
    exact ⟨⟨id, sliceIndex read⟩, next, increment add, rest⟩

private theorem contractsSuffix (sources : Slice SourceRow) (contracts : Slice Contract)
    (rows : Slice WireRow) (seen : alloc.vec.Vec (Option Identity)) (i : Usize)
    (prior : Known sources.val contracts.val rows.val seen.val)
    (h : check_loop sources contracts rows seen i = .ok (.Ok ())) :
    ∃ final : Slice (Option Identity), Stable seen.val final.val ∧
      Known sources.val contracts.val rows.val final.val ∧
      (∀ j, j < final.val.length → ∃ id, final.val[j]? = some (some id)) ∧
      ∀ k contract, i.val ≤ k → contracts.val[k]? = some contract →
        AtContract sources.val contract rows.val (Marked contracts.val final.val) := by
  rw [check_loop.eq_def] at h
  by_cases hi : i.val < contracts.val.length
  · rw [ite_eq_left (show i < contracts.len from hi)] at h
    simp only [lift, bind_ok, alloc.vec.Vec.deref_mut] at h
    obtain ⟨⟨b, updated⟩, checkContract, h⟩ := bindOk h
    cases b with
    | false => simp at h
    | true =>
      obtain ⟨next, add, rest⟩ := bindOk h
      have advance := increment add
      obtain ⟨stable, known, checked, atRow, exactContract⟩ := contractStep prior checkContract
      obtain ⟨final, preserve, known, occupied, laterContracts⟩ :=
        contractsSuffix sources contracts rows ⟨updated⟩ next known rest
      refine ⟨final, stableTrans stable preserve, known, occupied, ?_⟩
      intro k contract ge read
      by_cases here : k = i.val
      · subst k
        rw [atRow] at read
        cases Option.some.inj read
        exact contractLater preserve exactContract
      · exact laterContracts k contract (by omega) read
  · rw [ite_eq_right (show ¬ i < contracts.len from hi)] at h
    takeTrue h as allOccupied
    refine ⟨seen.deref, by simpa only [derefVal] using stableRefl seen.val,
      by simpa only [derefVal] using prior, everySlot allOccupied, ?_⟩
    intro j contract ge read
    have := inside read
    omega
termination_by contracts.val.length - i.val
decreasing_by omega

/-- Success of the extracted production gate gives the full correspondence
between source, retained Sil, and artifact struct rows at the reader boundary. -/
theorem sound (sources : Slice SourceRow) (contracts : Slice Contract)
    (silRows : Slice WireRow) (argentRows : Slice ArgentRow)
    (h : check sources contracts silRows argentRows = .ok (.Ok ())) :
    ArgentCoverage sources.val argentRows.val ∧ SilCoverage sources.val contracts.val silRows.val := by
  unfold check at h
  obtain ⟨result, argentRead, h⟩ := bindOk h
  cases result with
  | Err error => simp at h
  | Ok value =>
    cases value
    refine ⟨argentCoverage argentRead, ?_⟩
    obtain ⟨seen, init, loop⟩ := bindOk h
    have initial : seen.val = List.replicate silRows.val.length none := emptySlots init
    have oldLength : seen.val.length = silRows.val.length := by simp [initial]
    have prior : Known sources.val contracts.val silRows.val seen.val := by
      intro j id marked
      rw [initial, List.getElem?_replicate] at marked
      split at marked <;> simp at marked
    obtain ⟨final, stable, known, occupied, checked⟩ :=
      contractsSuffix sources contracts silRows seen 0#usize prior loop
    let keys (j : Nat) : Option MergeKey := (final.val[j]?.join).bind (keyOf contracts.val)
    have keyMarked {j : Nat} {key : MergeKey} (marked : Marked contracts.val final.val j key) :
        keys j = some key := by
      obtain ⟨id, lookup, resolved⟩ := marked
      simp [keys, lookup, resolved]
    refine ⟨keys, ?_, ?_⟩
    · intro contract member
      obtain ⟨i, atRow⟩ := List.mem_iff_getElem?.mp member
      obtain ⟨source, lookup, exactDecls, exactAlias⟩ := checked i contract (by simp) atRow
      refine ⟨source, lookup, ?_, ?_⟩
      · intro row retained
        obtain ⟨j, key, marked, exactRow⟩ := exactDecls row retained
        exact ⟨j, key, keyMarked marked, exactRow⟩
      · intro needed
        obtain ⟨j, key, marked, exactRow⟩ := exactAlias needed
        exact ⟨j, key, keyMarked marked, exactRow⟩
    · intro j bound
      obtain ⟨id, lookup⟩ := occupied j (by rw [← stable.1, oldLength]; exact bound)
      obtain ⟨key, resolved, origin⟩ := known j id lookup
      exact ⟨key, keyMarked ⟨id, lookup, resolved⟩, origin⟩

/-- The bijection accounts for every nominal source row, including
declarations whose artifact layout comes from an expansion base. -/
theorem sourceNamedAt {sources : List SourceRow} {argentRows : List ArgentRow}
    {i : Usize} {source : SourceRow} (coverage : ArgentCoverage sources argentRows)
    (lookup : sources[i.val]? = some source) :
    NamedAt (fun row : SourceRow => row.name.val) sources source.name.val i.val source := by
  obtain ⟨position, checked⟩ := coverage
  obtain ⟨j, same⟩ := position.surjective ⟨i.val, inside lookup⟩
  obtain ⟨row, decl, _, _, matched, _, _⟩ := checked j
  have atIndex : (position j).val = i.val := congrArg Fin.val same
  rw [atIndex] at matched
  have sameDecl := Option.some.inj (matched.1.symm.trans lookup)
  subst decl
  have names : source.name.val = row.name.val := matched.2.1
  exact names.symm ▸ matched

/-- The local State alias has the nominal identity of the actor's bound
source. A physical binding with the same name cannot supply that key. -/
theorem aliasNominal {sources : List SourceRow} {argentRows : List ArgentRow}
    {contract : Contract} {source : SourceRow} {rows : List WireRow} {j : Nat} {key : MergeKey}
    (coverage : ArgentCoverage sources argentRows) (lookup : sources[contract.source.val]? = some source)
    (matched : AliasRow sources contract source rows j key) : key = .source contract.source := by
  obtain ⟨_, _, _, _, identity⟩ := matched
  exact (identity.2 (.source contract.source) ⟨source, sourceNamedAt coverage lookup⟩).symm

private theorem originFirst {sources : List SourceRow} {contracts : List Contract}
    {rows : List WireRow} {j : Nat} {key : MergeKey}
    (origin : Origin sources contracts rows j key) :
    ∃ row, NamedAt (fun r : WireRow => r.name.val) rows row.name.val j row := by
  obtain ⟨_, _, _, _, origins⟩ := origin
  rcases origins with ⟨_, _, row, named, _, _, _⟩ | ⟨_, row, named, _, _, _⟩
  all_goals
    have names := named.2.1
    dsimp at names
    exact ⟨row, names.symm ▸ named⟩

/-- Exact Sil coverage also excludes duplicate ABI names. Each row has an
origin and is the first row found by that origin's name. -/
theorem silNamesUnique {sources : List SourceRow} {contracts : List Contract}
    {rows : List WireRow} {i j : Nat} {lhs rhs : WireRow}
    (coverage : SilCoverage sources contracts rows)
    (readLhs : rows[i]? = some lhs) (readRhs : rows[j]? = some rhs)
    (names : lhs.name.val = rhs.name.val) : i = j := by
  obtain ⟨_, _, exhausted⟩ := coverage
  obtain ⟨_, _, leftOrigin⟩ := exhausted i (inside readLhs)
  obtain ⟨_, _, rightOrigin⟩ := exhausted j (inside readRhs)
  obtain ⟨a, firstA⟩ := originFirst leftOrigin
  obtain ⟨b, firstB⟩ := originFirst rightOrigin
  have sameA := Option.some.inj (firstA.1.symm.trans readLhs)
  have sameB := Option.some.inj (firstB.1.symm.trans readRhs)
  subst a b
  exact firstUnique (names ▸ firstA) firstB

end Structs
