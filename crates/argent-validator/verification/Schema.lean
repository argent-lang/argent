import SchemaSpec
import ReaderProof

open Aeneas Aeneas.Std Aeneas.Std.WP Validator
open check.schema check.schema.types ReaderProof

namespace Schema

/-! Invert successful extracted operations before reasoning about their
values. Arithmetic lemmas use checked Rust operations throughout. -/

private theorem addValue {i j next : Usize} (h : (i + j : Result Usize) = .ok next) :
    next.val = i.val + j.val := by
  have arithmetic := UScalar.add_equiv i j
  rw [h] at arithmetic
  exact arithmetic.2.1

private theorem stepValue {i next : Usize} (h : (i + 1#usize : Result Usize) = .ok next) :
    next.val = i.val + 1 := by simpa using addValue h

private theorem positive {b : Bool} {r : Result Bool}
    (h : (if b then r else .ok false) = .ok true) : b = true ∧ r = .ok true := by
  cases b <;> simp_all

private theorem optionPass {b : Bool} {r : Result (Option α)} {out : α}
    (h : (if b then r else .ok none) = .ok (some out)) : b = true ∧ r = .ok (some out) := by
  cases b <;> simp_all

private theorem optionGuard {p : Prop} [Decidable p] {r : Result (Option α)} {out : α}
    (h : (if p then .ok none else r) = .ok (some out)) : ¬ p ∧ r = .ok (some out) := by
  by_cases hp : p <;> simp_all

private theorem unequalGuard {p : Prop} [Decidable p] {r : Result Bool}
    (h : (if p then .ok false else r) = .ok true) : ¬ p ∧ r = .ok true := by
  by_cases hp : p <;> simp_all

private theorem bytesCompared {left right : Slice U8} {same : Bool}
    (read : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 left right = .ok same) :
    same = true ↔ left = right := by
  have comparison := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8
    left right (fun _ _ => by simp [spec_ok])
  rwa [read, spec_ok] at comparison

private theorem bytesMatch {left right : Slice U8}
    (read : core.cmp.impls.PartialEqShared.ne
      (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) left right = .ok false) :
    left = right := by
  change (do
    let same ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 left right
    Result.ok (!same)) = .ok false at read
  obtain ⟨same, compared, negated⟩ := bindOk read
  exact (bytesCompared compared).mp (by simpa using negated)

private theorem sameBase {expected actual : SilBase}
    (h : same_base expected actual = .ok true) : actual = expected ∧ expected ≠ .Tuple := by
  cases expected <;> cases actual <;> simp_all [same_base]
  obtain ⟨equal, read, accepted⟩ := bindOk h
  obtain ⟨pass, _⟩ := positive accepted
  exact (byteEq _ _ (pass ▸ read)).symm

private theorem sameDimension {expected actual : Dimension}
    (h : same_dim expected actual = .ok true) : actual = expected ∧ expected ≠ .Constant := by
  cases expected <;> cases actual <;> simp_all [same_dim]
  exact UScalar.eq_of_val_eq h.symm

private theorem sameRepresentation {expected actual : Representation}
    (h : same_representation expected actual = .ok true) : actual = expected := by
  cases expected <;> cases actual <;> simp_all [same_representation]  <;> exact UScalar.eq_of_val_eq h.symm

private theorem Rows.length_eq {read : Usize → Result α} {start stop : Nat} {xs : List α}
    (h : Rows read start stop xs) : start + xs.length = stop := by
  induction h <;> simp_all
  omega

private theorem Rows.unique {read : Usize → Result α} {start stop : Nat} {xs ys : List α}
    (hx : Rows read start stop xs) (hy : Rows read start stop ys) : xs = ys := by
  induction hx generalizing ys with
  | done => have := hy.length_eq; simp_all
  | next i hi readHead tail ih =>
    cases hy with
    | done => have := tail.length_eq; omega
    | next j hj readOther rest =>
      have : i = j := UScalar.eq_of_val_eq (hi.trans hj.symm)
      subst j
      rw [readHead] at readOther
      cases Result.ok_injective readOther
      rw [ih rest]

private theorem Rows.head {read : Usize → Result α} {start stop : Nat} {fields : List α}
    (rows : Rows read start stop fields) (inside : start < stop) :
    ∃ i value rest, i.val = start ∧ fields = value :: rest ∧
      read i = .ok value ∧ Rows read (start + 1) stop rest := by
  cases rows with
  | done => omega
  | next i hi readHead tail => exact ⟨i, _, _, hi, rfl, readHead, tail⟩

/-! Identity layouts and connected field types -/

section
variable (api : Model M) (model : M)

private theorem identityRows (source count i : Usize) (answer : Bool)
    (readCount : api.storage_count model source = .ok count)
    (inside : i.val ≤ count.val)
    (h : identity_loop api model source i = .ok answer) :
    (answer = true → ∃ fields, Rows (api.storage_field model source) i.val count.val fields ∧
      ∀ field ∈ fields, field.virtual_slot = false) ∧
    (answer = false → ∀ fields, Rows (api.storage_field model source) i.val count.val fields →
      ∃ field ∈ fields, field.virtual_slot = true) := by
  rw [identity_loop.eq_def, readCount, bind_ok] at h
  by_cases hi : i < count
  · rw [ite_eq_left hi] at h
    obtain ⟨field, readField, h⟩ := bindOk h
    by_cases slot : field.virtual_slot = true
    · rw [ite_eq_left slot] at h
      cases Result.ok_injective h
      refine ⟨by simp, fun _ fields rows => ?_⟩
      obtain ⟨j, value, rest, hj, rfl, readHead, _⟩ := rows.head hi
      have : j = i := UScalar.eq_of_val_eq hj
      subst j
      rw [readField] at readHead
      cases Result.ok_injective readHead
      exact ⟨field, by simp, slot⟩
    · rw [ite_eq_right slot] at h
      obtain ⟨j, advanced, h⟩ := bindOk h
      have hj := stepValue advanced
      have lt : i.val < count.val := hi
      obtain ⟨pass, fail⟩ := identityRows source count j answer readCount (by omega) h
      constructor
      · intro yes
        obtain ⟨tail, rows, noSlots⟩ := pass yes
        refine ⟨field :: tail, .next i rfl readField (hj ▸ rows), ?_⟩
        simpa [Bool.eq_false_of_not_eq_true slot] using noSlots
      · intro no fields rows
        obtain ⟨_, _, _, _, rfl, _, rest⟩ := rows.head hi
        obtain ⟨bad, member, virtualSlot⟩ := fail no _ (hj.symm ▸ rest)
        exact ⟨bad, List.mem_cons_of_mem _ member, virtualSlot⟩
  · rw [ite_eq_right hi] at h
    cases Result.ok_injective h
    have : i.val = count.val := Nat.le_antisymm inside (Nat.le_of_not_lt hi)
    exact ⟨fun _ => ⟨[], (by rw [this]; exact Rows.done), by simp⟩, by simp⟩
termination_by count.val - i.val
decreasing_by omega

private theorem identityIff (source : Usize) {answer : Bool}
    (h : identity api model source = .ok answer) :
    answer = true ↔ Identity api model source := by
  unfold identity at h
  obtain ⟨decl, readDecl, h⟩ := bindOk h
  by_cases expanded : decl.expanded = true
  · simp [expanded] at h
    subst answer
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨other, _, _, readOther, unexpanded, _⟩
    rw [readDecl] at readOther
    cases Result.ok_injective readOther
    simp_all
  · rw [ite_eq_right expanded] at h
    have read := h
    rw [identity_loop.eq_def] at read
    obtain ⟨count, readCount, _⟩ := bindOk read
    obtain ⟨pass, fail⟩ := identityRows api model source count 0#usize answer readCount (by simp) h
    constructor
    · intro yes
      obtain ⟨fields, rows, noSlots⟩ := pass yes
      exact ⟨decl, count, fields, readDecl, Bool.eq_false_of_not_eq_true expanded, readCount, rows, noSlots⟩
    · rintro ⟨_, otherCount, fields, _, _, readOther, rows, noSlots⟩
      rw [readCount] at readOther
      cases Result.ok_injective readOther
      by_contra no
      obtain ⟨field, member, slot⟩ := fail (Bool.eq_false_of_not_eq_true no) fields rows
      have := noSlots field member
      simp_all

private theorem aliasIff (active : Active) (source : Usize) {answer : Bool}
    (h : active_alias api model source active = .ok answer) :
    answer = true ↔ Aliased api model active source := by
  unfold active_alias at h
  by_cases hs : source = active.source
  · rw [ite_eq_left hs] at h
    cases aug : active.augmented with
    | false => simp_all [Aliased, identityIff api model source (by simpa [aug] using h)]
    | true => simp_all [Aliased]
  · simp_all [Aliased]

end

section
variable (sil : Syntax A S F D) (api : Model M) (a : A) (model : M)
variable (active : Active)

private theorem trailingDimension (dims : Slice D) (offset : Usize) (trailing : Option Dimension)
    (h : (match trailing with
      | none => Result.ok (decide (dims.len = offset))
      | some dim => do
        let length ← offset + 1#usize
        if dims.len = length then
          let raw ← dims.index_usize offset
          let actual ← sil.dimension a raw
          same_dim dim actual
        else Result.ok false) = .ok true) :
    List.Forall₂ (fun raw dim => dim ≠ .Constant ∧ sil.dimension a raw = .ok dim)
      (dims.val.drop offset.val) trailing.toList := by
  cases trailing with
  | none =>
    have len : dims.len = offset := by simpa using h
    have length := congrArg UScalar.val len
    simp [List.drop_eq_nil_of_le (show dims.val.length ≤ offset.val from by simpa using length.le)]
  | some expected =>
    obtain ⟨length, added, h⟩ := bindOk h
    have hl := stepValue added
    split at h
    next eq =>
      obtain ⟨raw, readRaw, h⟩ := bindOk h
      obtain ⟨actual, readDim, h⟩ := bindOk h
      obtain ⟨rfl, supported⟩ := sameDimension h
      have size : dims.val.length = offset.val + 1 := by
        simpa using (congrArg UScalar.val eq).trans hl
      have inside : offset.val < dims.val.length := by omega
      have elem := sliceIndex readRaw
      rw [List.getElem?_eq_getElem inside, Option.some.injEq] at elem
      rw [List.drop_eq_getElem_cons inside, elem,
        List.drop_eq_nil_of_le (show dims.val.length ≤ offset.val + 1 by omega)]
      exact .cons ⟨supported, readDim⟩ .nil
    next => simp at h

private theorem matchField (field : F) (spelling : Slice U8) (ty : FieldType)
    (accepted : matches_field sil api a model field spelling ty active = .ok true) :
    FieldMatches sil api a model active spelling ty field := by
  unfold matches_field at accepted
  obtain ⟨⟨actualName, base, dims⟩, readField, afterField⟩ := bindOk accepted
  obtain ⟨different, compareName, afterName⟩ := bindOk afterField
  have same : different = false := by
    cases different
    · rfl
    · simp at afterName
  simp only [same, Bool.false_eq_true, ite_false] at afterName
  have equal := bytesMatch (same ▸ compareName)
  subst actualName
  cases ty with
  | mk expected trailing =>
    cases expected <;> simp only at afterName
    case Plain expected =>
      obtain ⟨_, compared, afterBase⟩ := bindOk afterName
      obtain ⟨pass, dimensions⟩ := positive afterBase
      obtain ⟨baseEq, supported⟩ := sameBase (pass ▸ compared)
      exact ⟨base, dims, [], readField, ⟨baseEq, supported, rfl⟩,
        by simpa using trailingDimension sil a dims 0#usize trailing dimensions⟩
    case Bytes32 =>
      obtain ⟨empty, _, afterEmpty⟩ := bindOk afterName
      have nonempty : empty = false := by cases empty <;> simp_all
      simp only [nonempty, Bool.false_eq_true, ite_false] at afterEmpty
      obtain ⟨raw, readRaw, afterRaw⟩ := bindOk afterEmpty
      obtain ⟨dim, readDim, afterDim⟩ := bindOk afterRaw
      obtain ⟨_, comparedDim, afterComparison⟩ := bindOk afterDim
      obtain ⟨pass, afterLeading⟩ := positive afterComparison
      obtain ⟨rfl, supported⟩ := sameDimension (pass ▸ comparedDim)
      obtain ⟨_, comparedBase, afterBase⟩ := bindOk afterLeading
      obtain ⟨pass, dimensions⟩ := positive afterBase
      obtain ⟨rfl, _⟩ := sameBase (pass ▸ comparedBase)
      have tail := trailingDimension sil a dims 1#usize trailing dimensions
      have index := sliceIndex readRaw
      refine ⟨.Byte, dims, [.Fixed 32#usize], readField, ⟨rfl, rfl⟩, ?_⟩
      cases ds : dims.val with
      | nil => simp [ds] at index
      | cons first rest =>
        have : first = raw := by simpa [ds] using index
        subst first
        exact .cons ⟨supported, readDim⟩ (by simpa [ds] using tail)
    case Connected source =>
      obtain ⟨count, readCount, afterCount⟩ := bindOk afterName
      have bound : source < count := by
        by_contra past
        have ge : source ≥ count := Nat.le_of_not_lt past
        simp [ge] at afterCount
      rw [ite_eq_right (show ¬ source ≥ count from Nat.not_le_of_lt bound)] at afterCount
      obtain ⟨aliasFlag, aliasRead, afterAlias⟩ := bindOk afterCount
      obtain ⟨nominalName, readSpelling, afterSpelling⟩ := bindOk afterAlias
      obtain ⟨_, compared, afterBase⟩ := bindOk afterSpelling
      obtain ⟨pass, dimensions⟩ := positive afterBase
      obtain ⟨rfl, _⟩ := sameBase (pass ▸ compared)
      refine ⟨.Custom nominalName, dims, [], readField, ?_,
        by simpa using trailingDimension sil a dims 0#usize trailing dimensions⟩
      refine ⟨count, nominalName, readCount, bound, rfl, rfl, ?_⟩
      have spec := aliasIff api model active source aliasRead
      cases aliasFlag
      · exact .inr ⟨fun ha => Bool.noConfusion (spec.mpr ha), by simpa using readSpelling⟩
      · exact .inl ⟨spec.mp rfl,
          (Result.ok_injective (show Result.ok stateName = .ok nominalName from readSpelling)).symm⟩

end

/-! Exact field ranges. The authored pass filters storage rows, and the
physical pass partitions the same row sequence into generated and authored
fields before matching the complete retained list. -/

/-- Exact correspondence consumes one retained position per required field. -/
theorem FieldRange.length_eq {rel : Field → F → Prop} {actual : Slice F}
    {start stop : Nat} {fields : List Field} (range : FieldRange rel actual start stop fields) :
    start + fields.length = stop := by
  induction range <;> simp_all
  omega

private theorem FieldRange.append {rel : Field → F → Prop} {actual : Slice F}
    {start mid stop : Nat} {first rest : List Field}
    (h₁ : FieldRange rel actual start mid first)
    (h₂ : FieldRange rel actual mid stop rest) :
    FieldRange rel actual start stop (first ++ rest) := by
  induction h₁ with
  | done => exact h₂
  | next get matched _ ih => exact .next get matched (ih h₂)

private theorem fieldProjection (field : SourceField) :
    authored_field field = .ok ((authoredField field).map Prod.snd) := by
  cases read : field.digest <;> cases slot : field.virtual_slot <;> simp [authored_field, authoredField, read, slot]

private theorem countAuthored (api : Model M) (model : M) (source count i acc out : Usize)
    (readCount : api.storage_count model source = .ok count) (inside : i.val ≤ count.val)
    (accepted : authored_count_loop api model source acc i = .ok out) :
    ∃ rows, Rows (api.storage_field model source) i.val count.val rows ∧
      out.val = acc.val + (rows.filterMap authoredField).length := by
  rw [authored_count_loop.eq_def, readCount, bind_ok] at accepted
  by_cases hi : i < count
  · rw [ite_eq_left hi] at accepted
    obtain ⟨field, readField, afterField⟩ := bindOk accepted
    rw [fieldProjection, bind_ok] at afterField
    obtain ⟨nextAcc, counted, afterCount⟩ := bindOk afterField
    obtain ⟨next, step, rest⟩ := bindOk afterCount
    have hj := stepValue step
    have lt : i.val < count.val := hi
    obtain ⟨rows, readRows, result⟩ :=
      countAuthored api model source count next nextAcc out readCount (by omega) rest
    refine ⟨field :: rows, .next i rfl readField (hj ▸ readRows), ?_⟩
    cases projected : authoredField field with
    | none =>
      have same : nextAcc = acc := Result.ok_injective (by simpa [projected, core.option.Option.is_some] using counted.symm)
      simpa [projected, same] using result
    | some expected =>
      have added : (acc + 1#usize : Result Usize) = .ok nextAcc := by
        simpa [projected, core.option.Option.is_some] using counted
      have := stepValue added
      simp [projected]
      omega
  · rw [ite_eq_right hi] at accepted
    have same : i.val = count.val := Nat.le_antisymm inside (Nat.le_of_not_lt hi)
    exact ⟨[], by rw [same]; exact .done, by simp [← Result.ok_injective accepted]⟩
termination_by count.val - i.val
decreasing_by omega

section
variable (sil : Syntax A S F D) (api : Model M) (a : A) (model : M) (active : Active)

local notation "fieldRel" => (fun (spelling, ty) => FieldMatches sil api a model active spelling ty)

private theorem authoredFieldStep (field : SourceField) (actual : Slice F) (pos next : Usize)
    (accepted : match_authored_field sil api a model active field actual pos = .ok (some next)) :
    FieldRange fieldRel actual pos.val next.val (authoredField field).toList := by
  unfold match_authored_field at accepted
  rw [fieldProjection, bind_ok] at accepted
  cases projected : authoredField field with
  | none =>
    have eq : pos = next := by simpa [projected] using accepted
    subst next
    exact .done
  | some expected =>
    obtain ⟨spelling, ty⟩ := expected
    have sameName : spelling = field.name := by
      cases read : field.digest <;> simp_all [authoredField]
    subst spelling
    simp only [projected, Option.map_some] at accepted
    obtain ⟨item, readItem, afterItem⟩ := bindOk accepted
    cases item with
    | none => simp at afterItem
    | some item =>
      obtain ⟨matched, compared, afterMatch⟩ := bindOk afterItem
      obtain ⟨pass, afterMatch⟩ := optionPass afterMatch
      obtain ⟨j, advanced, eq⟩ := bindOk afterMatch
      have same : j = next := by simpa using eq
      subst j
      have atIndex : actual.val[pos.val]? = some item := Result.ok_injective readItem
      simpa only [projected, Option.toList_some] using
        (FieldRange.next atIndex (matchField sil api a model active item field.name ty (pass ▸ compared))
          (show FieldRange fieldRel actual (pos.val + 1) next.val [] from by
            rw [stepValue advanced]; exact .done))

private theorem authoredFieldRange (source count i : Usize) (actual : Slice F) (pos : Usize)
    (readCount : api.storage_count model source = .ok count) (inside : i.val ≤ count.val)
    (accepted : authored_fields_loop sil api a model active source actual pos i = .ok true) :
    ∃ fields, Rows (api.storage_field model source) i.val count.val fields ∧
      FieldRange fieldRel actual pos.val actual.val.length (fields.filterMap authoredField) := by
  rw [authored_fields_loop.eq_def, readCount, bind_ok] at accepted
  by_cases hi : i < count
  · rw [ite_eq_left hi] at accepted
    obtain ⟨field, readField, afterField⟩ := bindOk accepted
    obtain ⟨next, matched, afterMatch⟩ := bindOk afterField
    cases next with
    | none => simp at afterMatch
    | some next =>
      obtain ⟨j, advanced, rest⟩ := bindOk afterMatch
      have hj := stepValue advanced
      have lt : i.val < count.val := hi
      obtain ⟨fields, rows, tail⟩ :=
        authoredFieldRange source count j actual next readCount (by omega) rest
      have head := authoredFieldStep sil api a model active field actual pos next matched
      refine ⟨field :: fields, .next i rfl readField (hj ▸ rows), ?_⟩
      cases projected : authoredField field <;> simpa [projected] using head.append tail
  · rw [ite_eq_right hi] at accepted
    have same : i.val = count.val := Nat.le_antisymm inside (Nat.le_of_not_lt hi)
    have atEnd : pos.val = actual.val.length := congrArg UScalar.val (by simpa using accepted)
    exact ⟨[], by rw [same]; exact .done, by rw [atEnd]; exact .done⟩
termination_by count.val - i.val
decreasing_by omega

private theorem physicalFieldRange (target count i : Usize) (actual : Slice F)
    (gen : Bool) (pos stop : Usize)
    (readCount : api.physical_count model target = .ok count) (inside : i.val ≤ count.val)
    (accepted : physical_fields_loop sil api a model target active gen pos actual i = .ok (some stop)) :
    ∃ fields, Rows (api.physical_field model target) i.val count.val fields ∧
      FieldRange fieldRel actual pos.val stop.val
        ((fields.filter (fun f => f.generated == gen)).map (fun f => (f.name, f.ty))) := by
  rw [physical_fields_loop.eq_def, readCount, bind_ok] at accepted
  by_cases hi : i < count
  · rw [ite_eq_left hi] at accepted
    obtain ⟨field, readField, afterField⟩ := bindOk accepted
    have lt : i.val < count.val := hi
    by_cases selected : field.generated = gen
    · rw [ite_eq_left selected] at afterField
      simp only at afterField
      split at afterField
      next => simp at afterField
      next =>
        obtain ⟨item, readItem, afterItem⟩ := bindOk afterField
        obtain ⟨matched, compared, afterMatch⟩ := bindOk afterItem
        obtain ⟨pass, afterMatch⟩ := optionPass afterMatch
        obtain ⟨next, advancedPos, afterPos⟩ := bindOk afterMatch
        obtain ⟨j, advanced, rest⟩ := bindOk afterPos
        have hj := stepValue advanced
        obtain ⟨fields, rows, tail⟩ :=
          physicalFieldRange target count j actual gen next stop readCount (by omega) rest
        have matchedField := matchField sil api a model active item field.name field.ty (pass ▸ compared)
        have head := FieldRange.next (expected := (field.name, field.ty)) (sliceIndex readItem) matchedField (stepValue advancedPos ▸ tail)
        exact ⟨field :: fields, .next i rfl readField (hj ▸ rows), by simpa [selected] using head⟩
    · rw [ite_eq_right selected] at afterField
      obtain ⟨j, advanced, rest⟩ := bindOk afterField
      have hj := stepValue advanced
      obtain ⟨fields, rows, tail⟩ :=
        physicalFieldRange target count j actual gen pos stop readCount (by omega) rest
      exact ⟨field :: fields, .next i rfl readField (hj ▸ rows), by simpa [selected] using tail⟩
  · rw [ite_eq_right hi] at accepted
    have same : i.val = count.val := Nat.le_antisymm inside (Nat.le_of_not_lt hi)
    have atEnd : pos.val = stop.val := congrArg UScalar.val (by simpa using accepted)
    exact ⟨[], by rw [same]; exact .done, by rw [atEnd]; exact .done⟩
termination_by count.val - i.val
decreasing_by all_goals omega

private theorem physicalItem (target : Usize) (item : S)
    (accepted : physical_item sil api a model item target active = .ok true) :
    PhysicalItem sil api a model active target item := by
  unfold physical_item at accepted
  obtain ⟨splitPos, firstPass, afterFirst⟩ := bindOk accepted
  cases splitPos with
  | none => simp at afterFirst
  | some splitPos =>
    obtain ⟨endPos, secondPass, afterSecond⟩ := bindOk afterFirst
    cases endPos with
    | none => simp at afterSecond
    | some endPos =>
      obtain ⟨actual, readActual, exactLength⟩ := bindOk afterSecond
      have length : endPos.val = actual.val.length := congrArg UScalar.val (by simpa using exactLength)
      unfold physical_fields at firstPass secondPass
      rw [readActual, bind_ok] at firstPass secondPass
      have read := firstPass
      rw [physical_fields_loop.eq_def] at read
      obtain ⟨count, readCount, _⟩ := bindOk read
      obtain ⟨first, rows₁, range₁⟩ :=
        physicalFieldRange sil api a model active target count 0#usize actual true 0#usize splitPos
          readCount (by simp) firstPass
      obtain ⟨second, rows₂, range₂⟩ :=
        physicalFieldRange sil api a model active target count 0#usize actual false splitPos endPos
          readCount (by simp) secondPass
      have same := rows₁.unique rows₂
      subst second
      refine ⟨count, first, actual, readCount, rows₁, readActual, ?_⟩
      simpa [length] using range₁.append range₂

end

/-! Authored declarations. The visited-table invariant relates Rust's
mutable vector of flags to the source identities seen in the schedule. -/

section
variable (sil : Syntax A S F D) (a : A) (structs : Slice S)

private theorem findDeclaration (spelling : Slice U8) (start stop : Usize) (found : Option Usize)
    (accepted : find sil a structs spelling start stop = .ok found) :
    match found with
    | none => NoName sil a structs start.val stop.val spelling
    | some p => start.val ≤ p.val ∧ p.val < stop.val ∧
      (∃ item, NamedAt sil a structs p.val spelling item) ∧
      NoName sil a structs start.val p.val spelling := by
  rw [find, find_loop.eq_def] at accepted
  by_cases hi : start < stop
  · rw [ite_eq_left hi] at accepted
    obtain ⟨item, readItem, afterItem⟩ := bindOk accepted
    obtain ⟨key, readKey, afterKey⟩ := bindOk afterItem
    obtain ⟨same, compared, afterCompare⟩ := bindOk afterKey
    by_cases equal : same = true
    · rw [ite_eq_left equal] at afterCompare
      have returned := Result.ok_injective afterCompare
      subst found
      exact ⟨Nat.le_refl _, hi, ⟨item, sliceIndex readItem, (byteEq _ _ (equal ▸ compared)) ▸ readKey⟩,
        fun _ _ lo up => (Nat.not_lt_of_ge lo up).elim⟩
    · rw [ite_eq_right equal] at afterCompare
      obtain ⟨next, increment, rest⟩ := bindOk afterCompare
      have hj := stepValue increment
      have lt : start.val < stop.val := hi
      have scanned := findDeclaration spelling next stop found rest
      have extend (limit : Nat) (no : NoName sil a structs next.val limit spelling) :
          NoName sil a structs start.val limit spelling := by
        intro j other lo up named
        by_cases here : j = start.val
        · subst j
          have eq : other = item := Option.some.inj (named.1.symm.trans (sliceIndex readItem))
          subst other
          exact equal ((bytesCompared compared).mpr (Result.ok_injective (readKey.symm.trans named.2)))
        · exact no j other (by omega) up named
      cases found with
      | none => exact extend _ scanned
      | some pos =>
        obtain ⟨lo, up, named, no⟩ := scanned
        exact ⟨by omega, up, named, extend _ no⟩
  · rw [ite_eq_right hi] at accepted
    have returned := Result.ok_injective accepted
    subst found
    intro _ _ lo up _
    have le : stop.val ≤ start.val := Nat.le_of_not_lt hi
    omega
termination_by stop.val - start.val
decreasing_by omega

end

section
variable (sil : Syntax A S F D) (api : Model M) (a : A) (model : M)
variable (active : Active) (structs : Slice S)

private theorem authoredVisit (source pos next : Usize)
    (accepted : authored sil api a model active source structs pos = .ok (some next)) :
    AuthoredVisit sil api a model active structs source pos.val next.val := by
  unfold authored at accepted
  obtain ⟨decl, readDecl, afterDecl⟩ := bindOk accepted
  obtain ⟨aliasFlag, aliasRead, afterAlias⟩ := bindOk afterDecl
  have iffAlias := aliasIff api model active source aliasRead
  refine ⟨decl, readDecl, ?_⟩
  cases aliasFlag with
  | true =>
    simp only [ite_true, bind_ok] at afterAlias
    obtain ⟨same, compared, afterCompare⟩ := bindOk afterAlias
    obtain ⟨pass, afterCompare⟩ := optionPass afterCompare
    have eq : pos = next := by simpa using afterCompare
    exact .inl ⟨iffAlias.mp rfl, sameRepresentation (pass ▸ compared), congrArg UScalar.val eq.symm⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false, bind_ok] at afterAlias
    obtain ⟨same, compared, afterCompare⟩ := bindOk afterAlias
    obtain ⟨pass, afterCompare⟩ := optionPass afterCompare
    refine .inr ⟨fun h => Bool.noConfusion (iffAlias.mpr h),
      sameRepresentation (pass ▸ compared), ?_⟩
    obtain ⟨fieldCount, counted, afterCount⟩ := bindOk afterCompare
    by_cases empty : fieldCount = 0#usize
    · rw [ite_eq_left empty] at afterCount
      have eq : pos = next := by simpa using afterCount
      have read := counted
      rw [authored_count, authored_count_loop.eq_def] at read
      obtain ⟨count, readCount, _⟩ := bindOk read
      obtain ⟨fields, rows, size⟩ :=
        countAuthored api model source count 0#usize 0#usize fieldCount readCount (by simp) counted
      have zero : fields.filterMap authoredField = [] := List.length_eq_zero_iff.mp (by simpa [empty] using size.symm)
      exact .inl ⟨⟨count, fields, readCount, rows, zero.symm⟩, congrArg UScalar.val eq.symm⟩
    · rw [ite_eq_right empty] at afterCount
      obtain ⟨item, readItem, afterItem⟩ := bindOk afterCount
      cases item with
      | none => simp at afterItem
      | some item =>
        obtain ⟨spelling, readSpelling, afterSpelling⟩ := bindOk afterItem
        obtain ⟨key, readName, afterKey⟩ := bindOk afterSpelling
        obtain ⟨different, comparedName, afterName⟩ := bindOk afterKey
        obtain ⟨eqName, afterName⟩ := optionGuard afterName
        have eqName := Bool.eq_false_of_not_eq_true eqName
        have sameName := bytesMatch (eqName ▸ comparedName)
        obtain ⟨first, findName, afterFind⟩ := bindOk afterName
        cases first with
        | some _ => simp [core.option.Option.is_some] at afterFind
        | none =>
          simp only [core.option.Option.is_some] at afterFind
          obtain ⟨actual, readFields, afterFields⟩ := bindOk afterFind
          obtain ⟨passed, checkedFields, afterCheck⟩ := bindOk afterFields
          obtain ⟨fieldsOk, afterCheck⟩ := optionPass (b := passed) afterCheck
          obtain ⟨j, advanced, done⟩ := bindOk afterCheck
          have eq : j = next := by simpa using done
          have acceptedFields := fieldsOk ▸ checkedFields
          have read := acceptedFields
          rw [authored_fields, authored_fields_loop.eq_def] at read
          obtain ⟨count, readCount, _⟩ := bindOk read
          obtain ⟨fields, rows, range⟩ :=
            authoredFieldRange sil api a model active source count 0#usize actual 0#usize
              readCount (by simp) acceptedFields
          obtain ⟨countedFields, countedRows, size⟩ :=
            countAuthored api model source count 0#usize 0#usize fieldCount readCount (by simp) counted
          have sameFields := rows.unique countedRows
          have nonempty : fields.filterMap authoredField ≠ [] := by
            intro noFields
            apply empty
            apply UScalar.eq_of_val_eq
            simp [size, ← sameFields, noFields]
          exact .inr ⟨spelling, item, actual, _, readSpelling,
            ⟨Result.ok_injective readItem, sameName ▸ readName⟩,
            findDeclaration sil a structs spelling 0#usize pos none findName, readFields,
            ⟨count, fields, readCount, rows, rfl⟩, nonempty, range, eq ▸ stepValue advanced⟩

end

private theorem subValue {i j next : Usize} (h : (i - j : Result Usize) = .ok next) :
    next.val = i.val - j.val := by
  have arithmetic := UScalar.sub_equiv i j
  rw [h] at arithmetic
  have := arithmetic.2.1
  omega

private theorem pushed {v next : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = .ok next) : next.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  simp only at h
  split at h
  · simpa [List.concat_eq_append] using congrArg (fun v : alloc.vec.Vec α => v.val) (Result.ok_injective h).symm
  · simp at h

private theorem initialSlots (count i : Usize) (seen out : alloc.vec.Vec Bool)
    (initial : seen.val = List.replicate i.val false) (inside : i.val ≤ count.val)
    (accepted : seen_slots_loop count seen i = .ok out) :
    out.val = List.replicate count.val false := by
  rw [seen_slots_loop.eq_def] at accepted
  by_cases hi : i < count
  · rw [ite_eq_left hi] at accepted
    obtain ⟨next, push, afterPush⟩ := bindOk accepted
    obtain ⟨j, add, rest⟩ := bindOk afterPush
    have hj := stepValue add
    have lt : i.val < count.val := hi
    have extend : next.val = List.replicate j.val false := by
      rw [pushed push, initial, hj, List.replicate_succ']
    exact initialSlots count j next out extend (by omega) rest
  · rw [ite_eq_right hi] at accepted
    have h : i.val = count.val := Nat.le_antisymm inside (Nat.le_of_not_lt hi)
    rw [← Result.ok_injective accepted, initial, h]
termination_by count.val - i.val
decreasing_by omega

private theorem scheduleSize (app declarations : Slice Usize) (count : Nat) :
    (schedule app declarations count).length = app.val.length + declarations.val.length + count := by
  simp [schedule, Nat.add_assoc]

private theorem scheduleRead (app declarations : Slice Usize) (count : Nat)
    (localCount i source : Usize) (localSize : localCount.val = app.val.length + declarations.val.length)
    (inside : i.val < localCount.val + count)
    (read : (if i < app.len then app.index_usize i
      else if i < localCount then do
        let p ← i - app.len
        declarations.index_usize p
      else i - localCount) = .ok source) :
    (schedule app declarations count)[i.val]? = some source.val := by
  unfold schedule
  by_cases inApp : i < app.len
  · rw [ite_eq_left inApp] at read
    have atIndex := sliceIndex read
    have lt : i.val < app.val.length := inApp
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simpa using lt),
      List.getElem?_map, atIndex]
    rfl
  · rw [ite_eq_right inApp] at read
    by_cases localDecl : i < localCount
    · rw [ite_eq_left localDecl] at read
      obtain ⟨p, sub, get⟩ := bindOk read
      have hp : p.val = i.val - app.val.length := subValue sub
      rw [List.getElem?_append_left (by simpa [← localSize] using localDecl),
        List.getElem?_append_right (by simpa using Nat.le_of_not_lt inApp), List.length_map,
        List.getElem?_map, ← hp, sliceIndex get]
      rfl
    · rw [ite_eq_right localDecl] at read
      have hp := subValue read
      have outside : localCount.val ≤ i.val := Nat.le_of_not_lt localDecl
      rw [List.getElem?_append_right (by simpa [← localSize] using outside)]
      simp only [List.length_append, List.length_map, ← localSize, ← hp]
      exact List.getElem?_range (by omega)

private def Seen (count : Nat) (flags : alloc.vec.Vec Bool) (visited : List Nat) : Prop :=
  flags.val.length = count ∧ ∀ j, flags.val[j]? = some true ↔ j ∈ visited

private theorem markSeen (count : Nat) (flags : alloc.vec.Vec Bool) (visited : List Nat)
    (source : Usize) (back : Bool → alloc.vec.Vec Bool) (old : Bool)
    (prior : Seen count flags visited) (inside : source.val < count)
    (mutated : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) flags source =
      .ok (old, back)) :
    Seen count (back true) (source.val :: visited) := by
  simp only [alloc.vec.Vec.index_mut_slice_index] at mutated
  have bound : source.val < flags.length := by simpa [alloc.vec.Vec.length, prior.1] using inside
  have spec := alloc.vec.Vec.index_mut_usize_spec flags source bound
  rw [mutated, spec_ok] at spec
  rw [spec.2]
  refine ⟨by simp [prior.1], ?_⟩
  intro j
  by_cases here : j = source.val
  · subst j
    have atIndex : source.val < flags.val.length := by rwa [prior.1]
    simp [alloc.vec.Vec.set_val_eq, atIndex]
  · simpa [alloc.vec.Vec.set_val_eq, List.getElem?_set, here, Ne.symm here] using prior.2 j

section
variable (sil : Syntax A S F D) (api : Model M) (a : A) (model : M)
variable (active : Active) (structs : Slice S)

private theorem authoredOrder (app declarations : Slice Usize) (count : Nat)
    (flags : alloc.vec.Vec Bool) (visited : List Nat) (pos i localCount stop : Usize)
    (prior : Seen count flags visited) (localSize : localCount.val = app.val.length + declarations.val.length)
    (accepted : authored_declarations_loop sil api a model active structs app declarations
      flags pos i localCount = .ok (some stop)) :
    AuthoredOrder (AuthoredVisit sil api a model active structs) visited
      ((schedule app declarations count).drop i.val) pos.val stop.val := by
  rw [authored_declarations_loop.eq_def] at accepted
  obtain ⟨total, added, afterTotal⟩ := bindOk accepted
  have totalSize : total.val = localCount.val + count := by
    simpa [prior.1] using addValue added
  by_cases hi : i < total
  · rw [ite_eq_left hi] at afterTotal
    have lt : i.val < localCount.val + count := by
      have : i.val < total.val := hi
      omega
    obtain ⟨source, readSource, afterSource⟩ := bindOk afterTotal
    have inSchedule := scheduleRead app declarations count localCount i source localSize lt readSource
    have inBounds : i.val < (schedule app declarations count).length := by
      rw [scheduleSize, ← localSize]
      exact lt
    rw [List.getElem?_eq_getElem inBounds, Option.some.injEq] at inSchedule
    rw [List.drop_eq_getElem_cons inBounds, inSchedule]
    have sourceBound : source.val < count := by
      by_contra past
      have outside : source ≥ flags.len := by simpa [prior.1] using Nat.le_of_not_lt past
      simp [outside] at afterSource
    have inFlags : ¬ source ≥ flags.len := by simpa [prior.1] using Nat.not_le_of_lt sourceBound
    rw [ite_eq_right inFlags] at afterSource
    obtain ⟨bit, readBit, afterBit⟩ := bindOk afterSource
    have lookup : flags.val[source.val]? = some bit := sliceIndex readBit
    cases bit with
    | true =>
      simp only [ite_true] at afterBit
      obtain ⟨j, increment, rest⟩ := bindOk afterBit
      have hj := stepValue increment
      have tail := authoredOrder app declarations count flags visited pos j localCount stop prior localSize rest
      exact .alreadyVisited ((prior.2 _).mp lookup) (hj ▸ tail)
    | false =>
      simp only [Bool.false_eq_true, ite_false] at afterBit
      obtain ⟨next, visit, afterVisit⟩ := bindOk afterBit
      cases next with
      | none => simp at afterVisit
      | some next =>
        obtain ⟨⟨old, back⟩, readMut, afterMut⟩ := bindOk afterVisit
        obtain ⟨j, increment, rest⟩ := bindOk afterMut
        have hj := stepValue increment
        have noRepeat : source.val ∉ visited := by
          intro member
          have seen := (prior.2 _).mpr member
          simp [lookup] at seen
        have updated := markSeen count flags visited source back old prior sourceBound readMut
        have tail := authoredOrder app declarations count (back true) (source.val :: visited)
          next j localCount stop updated localSize rest
        exact .first source rfl noRepeat (authoredVisit sil api a model active structs source pos next visit) (hj ▸ tail)
  · rw [ite_eq_right hi] at afterTotal
    have same : pos = stop := by simpa using afterTotal
    have past : (schedule app declarations count).length ≤ i.val := by
      rw [scheduleSize, ← localSize, ← totalSize]
      exact Nat.le_of_not_lt hi
    rw [List.drop_eq_nil_of_le past, same]
    exact .done
termination_by localCount.val + count - i.val
decreasing_by all_goals omega

private theorem authoredCoverage (count : Usize) (app declarations : Slice Usize) (stop : Usize)
    (readCount : api.source_count model = .ok count)
    (accepted : authored_declarations sil api a model active structs app declarations = .ok (some stop)) :
    AuthoredOrder (AuthoredVisit sil api a model active structs) []
      (schedule app declarations count.val) 0 stop.val := by
  unfold authored_declarations at accepted
  rw [readCount, bind_ok] at accepted
  obtain ⟨flags, initialized, afterInit⟩ := bindOk accepted
  obtain ⟨localCount, added, rest⟩ := bindOk afterInit
  have values := initialSlots count 0#usize (alloc.vec.Vec.new Bool) flags rfl (by simp) initialized
  have seen : Seen count.val flags [] := by
    refine ⟨by simp [values], ?_⟩
    intro j
    by_cases inside : j < count.val <;> simp [values, inside]
  have size : localCount.val = app.val.length + declarations.val.length := addValue added
  simpa using authoredOrder sil api a model active structs app declarations count.val flags [] 0#usize
    0#usize localCount stop seen size rest

end

/-! Physical declarations. A repeated name refers to a compatible earlier
requirement. The first requirement for a name can resolve in the authored
prefix or consume a physical declaration. -/

section
variable (api : Model M) (model : M)

private theorem compatibleAt (left right count i index : Usize)
    (start : i.val ≤ index.val) (bound : index.val < count.val)
    (accepted : compatible_loop api model left right count i = .ok true) :
    ∃ lhs rhs, api.physical_field model left index = .ok lhs ∧
      api.physical_field model right index = .ok rhs ∧
      lhs.identity = rhs.identity ∧ lhs.encoding = rhs.encoding := by
  have hi : i < count := show i.val < count.val by omega
  rw [compatible_loop.eq_def, ite_eq_left hi] at accepted
  obtain ⟨lhs, readLeft, afterLeft⟩ := bindOk accepted
  obtain ⟨rhs, readRight, afterRight⟩ := bindOk afterLeft
  obtain ⟨_, checked, afterCheck⟩ := bindOk afterRight
  obtain ⟨pass, afterCheck⟩ := positive afterCheck
  by_cases here : i = index
  · subst index
    have together := pass ▸ checked
    unfold same_physical_field at together
    split at together
    next same => exact ⟨lhs, rhs, readLeft, readRight, same, byteEq _ _ together⟩
    next => simp at together
  · obtain ⟨next, increment, rest⟩ := bindOk afterCheck
    have advance := stepValue increment
    have distinct : i.val ≠ index.val := fun h => here (UScalar.eq_of_val_eq h)
    exact compatibleAt left right count next index (by omega) bound rest
termination_by index.val - i.val
decreasing_by omega

private theorem compatibleLayouts (left right : Usize)
    (accepted : compatible api model left right = .ok true) : Compatible api model left right := by
  unfold compatible at accepted
  obtain ⟨count, readLeft, afterLeft⟩ := bindOk accepted
  obtain ⟨other, readRight, afterRight⟩ := bindOk afterLeft
  obtain ⟨same, rest⟩ := unequalGuard afterRight
  have eq : count = other := UScalar.eq_of_val_eq (by simpa using same)
  subst other
  exact ⟨count, readLeft, readRight, fun index bound =>
    compatibleAt api model left right count 0#usize index (by simp) bound rest⟩

private theorem nameReadIff (nominal : Name) (spelling : Slice U8) :
    physical_name api model nominal = .ok spelling ↔ NameRead api model nominal spelling := by
  cases nominal <;> rfl

private theorem priorUse (needed : Slice PhysicalUse) (spelling : Slice U8)
    (stop start : Usize) (found : Option Usize)
    (accepted : previous_loop api model needed stop spelling start = .ok found) :
    match found with
    | none => ∀ j item, start.val ≤ j → j < stop.val → needed.val[j]? = some item →
      ¬ NameRead api model item.name spelling
    | some target => ∃ j item, start.val ≤ j ∧ j < stop.val ∧ needed.val[j]? = some item ∧
      NameRead api model item.name spelling ∧ item.layout = target := by
  rw [previous_loop.eq_def] at accepted
  by_cases hi : start < stop
  · rw [ite_eq_left hi] at accepted
    obtain ⟨item, readItem, afterItem⟩ := bindOk accepted
    obtain ⟨key, readKey, afterKey⟩ := bindOk afterItem
    obtain ⟨same, compared, afterCompare⟩ := bindOk afterKey
    by_cases equal : same = true
    · rw [ite_eq_left equal] at afterCompare
      have eq := Result.ok_injective afterCompare
      subst found
      exact ⟨start.val, item, Nat.le_refl _, hi, sliceIndex readItem,
        (nameReadIff api model _ _).mp ((byteEq _ _ (equal ▸ compared)) ▸ readKey), rfl⟩
    · rw [ite_eq_right equal] at afterCompare
      obtain ⟨next, increment, rest⟩ := bindOk afterCompare
      have hj := stepValue increment
      have lt : start.val < stop.val := hi
      have scanned := priorUse needed spelling stop next found rest
      cases found with
      | none =>
        intro j other lo up getOther named
        by_cases here : j = start.val
        · subst j
          have eq : other = item := Option.some.inj (getOther.symm.trans (sliceIndex readItem))
          subst other
          exact equal ((bytesCompared compared).mpr (Result.ok_injective
            (readKey.symm.trans ((nameReadIff api model _ _).mpr named))))
        · exact scanned j other (by omega) up getOther named
      | some target =>
        obtain ⟨j, item, lo, up, get, named, layout⟩ := scanned
        exact ⟨j, item, by omega, up, get, named, layout⟩
  · rw [ite_eq_right hi] at accepted
    have eq := Result.ok_injective accepted
    subst found
    intro _ _ lo up _ _
    have le : stop.val ≤ start.val := Nat.le_of_not_lt hi
    omega
termination_by stop.val - start.val
decreasing_by omega

end

section
variable (sil : Syntax A S F D) (api : Model M) (a : A) (model : M)
variable (active : Active) (structs : Slice S)

private theorem physicalCoverage (authoredEnd : Usize) (needed : Slice PhysicalUse) (count i : Usize)
    (accepted : physical_declarations_loop sil api a model active structs authoredEnd needed count i = .ok true) :
    ∃ positions, PhysicalOrder (PhysicalVisit sil api a model active structs authoredEnd.val needed.val)
      i.val (needed.val.drop i.val) positions ∧ count.val + positions.length = structs.val.length := by
  rw [physical_declarations_loop.eq_def] at accepted
  by_cases hi : i < needed.len
  · rw [ite_eq_left hi] at accepted
    have inside : i.val < needed.val.length := hi
    obtain ⟨item, readItem, afterItem⟩ := bindOk accepted
    obtain ⟨spelling, readName, afterName⟩ := bindOk afterItem
    obtain ⟨empty, readEmpty, afterEmpty⟩ := bindOk afterName
    obtain ⟨nonempty, afterEmpty⟩ := unequalGuard (p := empty = true) afterEmpty
    have notNil : spelling.val ≠ [] := by
      intro nil
      have eq : empty = true := by
        simpa [core.slice.Slice.is_empty, Slice.length, nil] using (Result.ok_injective readEmpty).symm
      exact nonempty eq
    have named := (nameReadIff api model item.name spelling).mp readName
    have atIndex := sliceIndex readItem
    have suffix : needed.val.drop i.val = item :: needed.val.drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons inside]
      simp only [List.getElem?_eq_getElem inside, Option.some.injEq] at atIndex
      rw [atIndex]
    obtain ⟨earlier, checkedPrior, afterPrior⟩ := bindOk afterEmpty
    cases earlier with
    | some target =>
      obtain ⟨valid, checkedLayout, afterLayout⟩ := bindOk afterPrior
      obtain ⟨pass, afterLayout⟩ := positive (b := valid) afterLayout
      obtain ⟨j, advanced, rest⟩ := bindOk afterLayout
      have hj := stepValue advanced
      obtain ⟨positions, order, size⟩ := physicalCoverage authoredEnd needed count j rest
      rw [suffix]
      refine ⟨positions, PhysicalOrder.next (fresh := none) ?_ (hj ▸ order), size⟩
      obtain ⟨k, earlierItem, _, up, readEarlier, namedEarlier, same⟩ :=
        priorUse api model needed spelling i 0#usize (some target) checkedPrior
      refine ⟨spelling, named, notNil, .inr ⟨k, earlierItem, up, readEarlier, namedEarlier, ?_⟩⟩
      exact same.symm ▸ compatibleLayouts api model item.layout target (pass ▸ checkedLayout)
    | none =>
      obtain ⟨authoredPos, checkedAuthored, afterAuthored⟩ := bindOk afterPrior
      cases authoredPos with
      | some pos =>
        simp only [core.option.Option.is_none] at afterAuthored
        obtain ⟨j, advanced, rest⟩ := bindOk afterAuthored
        have hj := stepValue advanced
        obtain ⟨positions, order, size⟩ := physicalCoverage authoredEnd needed count j rest
        rw [suffix]
        refine ⟨positions, PhysicalOrder.next (fresh := none) ?_ (hj ▸ order), size⟩
        obtain ⟨_, up, matched, _⟩ :=
          findDeclaration sil a structs spelling 0#usize authoredEnd (some pos) checkedAuthored
        obtain ⟨decl, found⟩ := matched
        exact ⟨spelling, named, notNil, .inl ⟨pos.val, decl, up, found⟩⟩
      | none =>
        simp only [core.option.Option.is_none] at afterAuthored
        obtain ⟨declPos, searched, afterSearch⟩ := bindOk afterAuthored
        cases declPos with
        | none => simp at afterSearch
        | some pos =>
          obtain ⟨decl, readDecl, afterDecl⟩ := bindOk afterSearch
          obtain ⟨valid, checkedItem, afterCheck⟩ := bindOk afterDecl
          obtain ⟨pass, afterCheck⟩ := positive (b := valid) afterCheck
          obtain ⟨nextCount, added, afterCount⟩ := bindOk afterCheck
          obtain ⟨j, advanced, rest⟩ := bindOk afterCount
          have hj := stepValue advanced
          have hc := stepValue added
          obtain ⟨positions, order, size⟩ := physicalCoverage authoredEnd needed nextCount j rest
          rw [suffix]
          refine ⟨pos.val :: positions, PhysicalOrder.next (fresh := some pos.val) ?_ (hj ▸ order), by simp; omega⟩
          obtain ⟨lo, _, matched, _⟩ :=
            findDeclaration sil a structs spelling authoredEnd structs.len (some pos) searched
          obtain ⟨other, found⟩ := matched
          have eq : other = decl := Option.some.inj (found.1.symm.trans (sliceIndex readDecl))
          subst other
          refine ⟨spelling, named, notNil, lo, ?_,
            findDeclaration sil a structs spelling 0#usize authoredEnd none checkedAuthored,
            ⟨decl, found, physicalItem sil api a model active item.layout decl (pass ▸ checkedItem)⟩⟩
          intro k earlier up read
          exact priorUse api model needed spelling i 0#usize none checkedPrior k earlier (by simp) up read
  · rw [ite_eq_right hi] at accepted
    have past : needed.val.length ≤ i.val := Nat.le_of_not_lt hi
    rw [List.drop_eq_nil_of_le past]
    exact ⟨[], .done, by simpa using congrArg UScalar.val (show count = structs.len from by simpa using accepted)⟩
termination_by needed.val.length - i.val
decreasing_by all_goals omega

end

/-! Derive the ordered requirements from every input and output plan. -/

private theorem generatedFrom (api : Model M) (model : M) (target count i : Usize) (result : Bool)
    (readCount : api.physical_count model target = .ok count)
    (accepted : generated_loop api model target i = .ok result) :
    result = true ↔ ∃ j field, i.val ≤ j.val ∧ j.val < count.val ∧
      api.physical_field model target j = .ok field ∧ field.generated = true := by
  rw [generated_loop.eq_def, readCount, bind_ok] at accepted
  by_cases hi : i < count
  · rw [ite_eq_left hi] at accepted
    obtain ⟨field, readField, afterField⟩ := bindOk accepted
    by_cases flag : field.generated = true
    · rw [ite_eq_left flag] at afterField
      have eq := Result.ok_injective afterField
      subst result
      exact ⟨fun _ => ⟨i, field, Nat.le_refl _, hi, readField, flag⟩, fun _ => rfl⟩
    · rw [ite_eq_right flag] at afterField
      obtain ⟨j, advanced, rest⟩ := bindOk afterField
      have hj := stepValue advanced
      have lt : i.val < count.val := hi
      have tail := generatedFrom api model target count j result readCount rest
      constructor
      · intro yes
        obtain ⟨index, item, lo, up, read, generated⟩ := tail.mp yes
        exact ⟨index, item, by omega, up, read, generated⟩
      · rintro ⟨index, item, lo, up, read, generated⟩
        by_cases here : index.val = i.val
        · have eq : index = i := UScalar.eq_of_val_eq here
          subst index
          have same := Result.ok_injective (read.symm.trans readField)
          subst item
          exact (flag generated).elim
        · exact tail.mpr ⟨index, item, by omega, up, read, generated⟩
  · rw [ite_eq_right hi] at accepted
    have eq := Result.ok_injective accepted
    subst result
    refine ⟨by simp, ?_⟩
    rintro ⟨j, _, lo, up, _, _⟩
    have past : count.val ≤ i.val := Nat.le_of_not_lt hi
    omega
termination_by count.val - i.val
decreasing_by omega

private theorem generatedIff (api : Model M) (model : M) (target : Usize) (flag : Bool)
    (accepted : generated api model target = .ok flag) : flag = true ↔ Generated api model target := by
  have read := accepted
  rw [generated, generated_loop.eq_def] at read
  obtain ⟨count, readCount, _⟩ := bindOk read
  have each := generatedFrom api model target count 0#usize flag readCount accepted
  constructor
  · intro yes
    obtain ⟨i, field, _, bound, fields, generated⟩ := each.mp yes
    exact ⟨count, i, field, readCount, bound, fields, generated⟩
  · rintro ⟨other, i, field, readOther, bound, fields, generated⟩
    have same := Result.ok_injective (readOther.symm.trans readCount)
    subst other
    exact each.mpr ⟨i, field, by simp, bound, fields, generated⟩



private theorem acceptsCompatible (api : Model M) (model : M) (left right count i : Usize)
    (agree : ∀ index : Usize, index.val < count.val → ∃ lhs rhs,
      api.physical_field model left index = .ok lhs ∧ api.physical_field model right index = .ok rhs ∧
      lhs.identity = rhs.identity ∧ lhs.encoding = rhs.encoding)
    (accepted : compatible_loop api model left right count i = .ok false) : False := by
  rw [compatible_loop.eq_def] at accepted
  by_cases hi : i < count
  · rw [ite_eq_left hi] at accepted
    obtain ⟨lhs, rhs, readLeft, readRight, identityEq, encodingEq⟩ := agree i hi
    rw [readLeft, bind_ok, readRight, bind_ok] at accepted
    obtain ⟨same, checked, afterCheck⟩ := bindOk accepted
    rw [same_physical_field, ite_eq_left identityEq] at checked
    have pass := (bytesCompared checked).mpr encodingEq
    rw [ite_eq_left pass] at afterCheck
    obtain ⟨j, advanced, rest⟩ := bindOk afterCheck
    have hj := stepValue advanced
    have lt : i.val < count.val := hi
    exact acceptsCompatible api model left right count j agree rest
  · simp [hi] at accepted
termination_by count.val - i.val
decreasing_by omega

private theorem incompatibleLayouts (api : Model M) (model : M) (left right : Usize)
    (accepted : compatible api model left right = .ok false) :
    ¬ Compatible api model left right := by
  rintro ⟨count, readLeft, readRight, agree⟩
  rw [compatible, readLeft, bind_ok, readRight, bind_ok] at accepted
  simp only [bne_self_eq_false, Bool.false_eq_true, ite_false] at accepted
  exact acceptsCompatible api model left right count 0#usize agree accepted

private theorem chosenRepresentation (api : Model M) (model : M) (target : Usize) (repr : Representation)
    (accepted : input_representation api model target = .ok (some repr)) :
    RepresentationFor api model target repr := by
  unfold input_representation at accepted
  obtain ⟨_, _, afterCount⟩ := bindOk accepted
  obtain ⟨_, afterBound⟩ := optionGuard afterCount
  obtain ⟨active, readActive, afterActive⟩ := bindOk afterBound
  refine ⟨active, readActive, ?_⟩
  by_cases current : target = active
  · rw [ite_eq_left current] at afterActive
    simpa [current] using (show repr = Representation.State by simpa using afterActive.symm)
  · rw [ite_eq_right current] at afterActive
    simp only [current, ite_false]
    obtain ⟨augmented, checked, afterGenerated⟩ := bindOk afterActive
    have generated := generatedIff api model target augmented checked
    cases augmented with
    | true => exact .inl ⟨generated.mp rfl, by simpa using afterGenerated.symm⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false] at afterGenerated
      obtain ⟨layout, readLayout, afterLayout⟩ := bindOk afterGenerated
      obtain ⟨count, readCount, afterCount⟩ := bindOk afterLayout
      obtain ⟨bound, afterBound⟩ := optionGuard afterCount
      obtain ⟨ident, readIdent, afterIdent⟩ := bindOk afterBound
      have identity := identityIff api model layout.source readIdent
      refine .inr ⟨fun h => Bool.noConfusion (generated.mpr h), layout, count,
        readLayout, readCount, Nat.lt_of_not_ge bound, ?_⟩
      cases ident with
      | true => exact .inl ⟨identity.mp rfl, by simpa using afterIdent.symm⟩
      | false => exact .inr ⟨fun h => Bool.noConfusion (identity.mpr h), by simpa using afterIdent.symm⟩

section
variable (api : Model M) (model : M)

private theorem appendDemand (before after : alloc.vec.Vec PhysicalUse) (need : Option PhysicalUse)
    (accepted : (match need with
      | none => Result.ok (true, before)
      | some use => do
        let next ← alloc.vec.Vec.push before use
        Result.ok (true, next)) = .ok (true, after)) :
    after.val = before.val ++ need.toList := by
  cases need with
  | none => have equal : before = after := by simpa using accepted
            simp [equal]
  | some use =>
    obtain ⟨next, added, eq⟩ := bindOk accepted
    have equal : next = after := by simpa using eq
    exact equal ▸ pushed added

private theorem inputDemand (input : Input) (before after : alloc.vec.Vec PhysicalUse)
    (accepted : input_use api model input before = .ok (true, after)) :
    ∃ need, InputDemand api model input need ∧ after.val = before.val ++ need.toList := by
  unfold input_use at accepted
  obtain ⟨count, readCount, afterCount⟩ := bindOk accepted
  by_cases outOfRange : input.target ≥ count
  · simp [outOfRange] at afterCount
  · rw [ite_eq_right outOfRange] at afterCount
    have bound : input.target.val < count.val := Nat.lt_of_not_ge outOfRange
    cases fixed : input.fixed_script with
    | true =>
      rw [ite_eq_left fixed] at afterCount
      obtain ⟨fields, readFields, result⟩ := bindOk afterCount
      have exactResult : fields = 0#usize ∧ before = after := by simpa using result
      exact ⟨none, ⟨count, readCount, bound, by simp [fixed, ← exactResult.1, readFields]⟩,
        by simp [exactResult.2]⟩
    | false =>
      rw [ite_eq_right (show ¬ input.fixed_script = true by simp [fixed])] at afterCount
      obtain ⟨repr, selected, afterSelection⟩ := bindOk afterCount
      cases repr with
      | none => simp at afterSelection
      | some repr =>
        obtain ⟨target, readTarget, afterTarget⟩ := bindOk afterSelection
        obtain ⟨same, compared, afterComparison⟩ := bindOk afterTarget
        have pass : same = true := by cases same <;> simp at afterComparison ⊢
        rw [ite_eq_left pass] at afterComparison
        have equal := sameRepresentation (pass ▸ compared)
        refine ⟨inputNeed input.target repr, ⟨count, readCount, bound, ?_⟩,
          appendDemand before after (inputNeed input.target repr) ?_⟩
        · simp only [fixed, Bool.false_eq_true, ite_false]
          exact ⟨target, readTarget, equal.symm ▸ chosenRepresentation api model input.target repr selected,
            congrArg (inputNeed input.target) equal.symm⟩
        · cases repr <;> exact afterComparison

private theorem outputDemand (output : Output) (before after : alloc.vec.Vec PhysicalUse)
    (accepted : output_use api model output before = .ok (true, after)) :
    OutputDemand api model output (outputNeed output) ∧ after.val = before.val ++ (outputNeed output).toList := by
  unfold output_use at accepted
  obtain ⟨count, readCount, afterCount⟩ := bindOk accepted
  by_cases outOfRange : output.target ≥ count
  · simp [outOfRange] at afterCount
  · rw [ite_eq_right outOfRange] at afterCount
    by_cases canonicalPast : output.canonical ≥ count
    · simp [canonicalPast] at afterCount
    · rw [ite_eq_right canonicalPast] at afterCount
      obtain ⟨target, readTarget, afterTarget⟩ := bindOk afterCount
      obtain ⟨canonical, readCanonical, afterCanonical⟩ := bindOk afterTarget
      have canonicalEq : target.first_variant.getD output.target = canonical := by
        cases first : target.first_variant <;> simpa [first] using readCanonical
      by_cases disagreement : (canonical != output.canonical) = true
      · simp [disagreement] at afterCanonical
      · rw [ite_eq_right disagreement] at afterCanonical
        have equal : canonical = output.canonical := UScalar.eq_of_val_eq (by simpa using disagreement)
        rw [equal] at canonicalEq afterCanonical
        obtain ⟨valid, checkedCanonical, afterLayout⟩ := bindOk afterCanonical
        have pass : valid = true := by cases valid <;> simp at afterLayout ⊢
        rw [ite_eq_left pass] at afterLayout
        obtain ⟨activeTarget, readActive, afterActive⟩ := bindOk afterLayout
        obtain ⟨reuse, checkedActive, afterReuse⟩ := bindOk afterActive
        have canonicalCompatible := compatibleLayouts api model _ _ (pass ▸ checkedCanonical)
        suffices both :
            ((Compatible api model output.target activeTarget ∧ output.planned = .State) ∨
             (¬ Compatible api model output.target activeTarget ∧
               RepresentationFor api model output.canonical output.planned)) ∧
            after.val = before.val ++ (outputNeed output).toList by
          exact ⟨⟨count, target, readCount, Nat.lt_of_not_ge outOfRange, Nat.lt_of_not_ge canonicalPast,
            readTarget, canonicalEq.symm, canonicalCompatible, rfl, activeTarget, readActive, both.1⟩, both.2⟩
        cases reuse with
        | true =>
          simp only [ite_true] at afterReuse
          obtain ⟨same, compared, result⟩ := bindOk afterReuse
          have pass : same = true := by cases same <;> simp at result ⊢
          rw [ite_eq_left pass] at result
          have planned := sameRepresentation (pass ▸ compared)
          exact ⟨.inl ⟨compatibleLayouts api model _ _ checkedActive, planned⟩,
            appendDemand before after _ (by simpa [outputNeed, planned] using result)⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false] at afterReuse
          obtain ⟨repr, selected, afterRepr⟩ := bindOk afterReuse
          cases repr with
          | none => simp at afterRepr
          | some repr =>
            obtain ⟨same, compared, afterComparison⟩ := bindOk afterRepr
            have pass : same = true := by cases same <;> simp at afterComparison ⊢
            rw [ite_eq_left pass] at afterComparison
            have planned := sameRepresentation (pass ▸ compared)
            refine ⟨.inr ⟨incompatibleLayouts api model _ _ checkedActive,
              planned.symm ▸ chosenRepresentation api model output.canonical repr selected⟩,
              appendDemand before after (outputNeed output) ?_⟩
            simp only [outputNeed, planned]
            cases repr <;> exact afterComparison

private theorem useDemand (use : OutputUse) (before after : alloc.vec.Vec PhysicalUse)
    (accepted : (match use with
      | .Planned output => do
        let (ok, next) ← output_use api model output before
        Result.ok (next, ok)
      | .Constructed target current fixed plan =>
        if current then
          if fixed then do
            let count ← api.target_count model
            let checked ← if target < count then do
              let fields ← api.physical_count model target
              Result.ok (decide (fields = 0#usize))
              else Result.ok false
            Result.ok (before, checked)
          else match plan with
            | none => Result.ok (before, false)
            | some output => if target = output.target then do
                let (ok, next) ← output_use api model output before
                Result.ok (next, ok)
              else Result.ok (before, false)
        else match plan with
          | none => Result.ok (before, false)
          | some output => if target = output.target then do
              let (ok, next) ← output_use api model output before
              Result.ok (next, ok)
            else Result.ok (before, false)) = .ok (after, true)) :
    ∃ need, UseDemand api model use need ∧ after.val = before.val ++ need.toList := by
  have invoked (output : Output) (ok : (do
      let (pass, next) ← output_use api model output before
      Result.ok (next, pass)) = .ok (after, true)) :
      OutputDemand api model output (outputNeed output) ∧
        after.val = before.val ++ (outputNeed output).toList := by
    obtain ⟨⟨flag, next⟩, run, result⟩ := bindOk ok
    have eq : next = after ∧ flag = true := by simpa using result
    exact outputDemand api model output before after (by simpa [eq.1, eq.2] using run)
  cases use with
  | Planned output => exact ⟨outputNeed output, invoked output accepted⟩
  | Constructed target current fixed plan =>
    have withPlan (needsPlan : (current && fixed) = false)
        (checked : (match plan with
          | none => Result.ok (before, false)
          | some output => if target = output.target then do
              let (ok, next) ← output_use api model output before
              Result.ok (next, ok)
            else Result.ok (before, false)) = .ok (after, true)) :
        ∃ need, UseDemand api model (.Constructed target current fixed plan) need ∧
          after.val = before.val ++ need.toList := by
      cases plan with
      | none => simp at checked
      | some output =>
        by_cases same : target = output.target
        · simp only [same, ite_true] at checked
          obtain ⟨demand, next⟩ := invoked output checked
          exact ⟨outputNeed output, by simp [UseDemand, needsPlan, same, demand], next⟩
        · simp [same] at checked
    cases current with
    | false => exact withPlan rfl (by simpa using accepted)
    | true =>
      cases fixed with
      | false => exact withPlan rfl (by simpa using accepted)
      | true =>
        simp only [ite_true] at accepted
        obtain ⟨count, readCount, afterCount⟩ := bindOk accepted
        obtain ⟨valid, checked, result⟩ := bindOk afterCount
        have eq : before = after ∧ valid = true := by simpa using result
        obtain ⟨bound, readFields⟩ : target.val < count.val ∧
            api.physical_count model target = .ok 0#usize := by
          rw [eq.2] at checked
          split at checked
          next hi =>
            obtain ⟨len, readLen, compared⟩ := bindOk checked
            have empty : len = 0#usize := by simpa using compared
            exact ⟨hi, empty ▸ readLen⟩
          next => simp at checked
        exact ⟨none, ⟨count, readCount, bound, readFields, rfl⟩, by simp [eq.1]⟩

private theorem inputDemands (inputs : Slice Input) (i : Usize)
    (before after : alloc.vec.Vec PhysicalUse)
    (accepted : input_uses_loop api model inputs before i = .ok (some after)) :
    ∃ needs, Demands (InputDemand api model) (inputs.val.drop i.val) needs ∧
      after.val = before.val ++ needs := by
  rw [input_uses_loop.eq_def] at accepted
  by_cases hi : i < inputs.len
  · rw [ite_eq_left hi] at accepted
    have inside : i.val < inputs.val.length := hi
    obtain ⟨input, readInput, afterInput⟩ := bindOk accepted
    obtain ⟨⟨valid, next⟩, checkedInput, afterCheck⟩ := bindOk afterInput
    obtain ⟨pass, afterCheck⟩ := optionPass (b := valid) afterCheck
    obtain ⟨j, increment, rest⟩ := bindOk afterCheck
    have hj := stepValue increment
    obtain ⟨need, demand, appended⟩ := inputDemand api model input before next (pass ▸ checkedInput)
    obtain ⟨needs, demands, values⟩ := inputDemands inputs j next after rest
    have get := sliceIndex readInput
    rw [List.getElem?_eq_getElem inside, Option.some.injEq] at get
    rw [List.drop_eq_getElem_cons inside, get]
    exact ⟨need.toList ++ needs, .next demand (hj ▸ demands), by rw [values, appended, List.append_assoc]⟩
  · rw [ite_eq_right hi] at accepted
    have past : inputs.val.length ≤ i.val := Nat.le_of_not_lt hi
    have eq : before = after := by simpa using accepted
    rw [List.drop_eq_nil_of_le past]
    exact ⟨[], .done, by simp [eq]⟩
termination_by inputs.val.length - i.val
decreasing_by omega

private theorem outputDemands (count i : Usize) (before after : alloc.vec.Vec PhysicalUse)
    (readCount : api.output_count model = .ok count) (inside : i.val ≤ count.val)
    (accepted : output_uses_loop api model before i = .ok (true, after)) :
    ∃ outputs needs, Rows (api.output model) i.val count.val outputs ∧
      Demands (UseDemand api model) outputs needs ∧ after.val = before.val ++ needs := by
  rw [output_uses_loop.eq_def, readCount, bind_ok] at accepted
  by_cases hi : i < count
  · rw [ite_eq_left hi] at accepted
    obtain ⟨use, readUse, afterUse⟩ := bindOk accepted
    obtain ⟨⟨next, valid⟩, checkedUse, afterCheck⟩ := bindOk afterUse
    change (if valid then (do
      let j ← i + 1#usize
      output_uses_loop api model next j)
      else Result.ok (false, next)) = .ok (true, after) at afterCheck
    have pass : valid = true := by cases valid <;> simp at afterCheck ⊢
    rw [ite_eq_left pass] at afterCheck
    obtain ⟨j, increment, rest⟩ := bindOk afterCheck
    have hj := stepValue increment
    have lt : i.val < count.val := hi
    obtain ⟨need, demand, appended⟩ := useDemand api model use before next (pass ▸ checkedUse)
    obtain ⟨outputs, needs, rows, demands, values⟩ :=
      outputDemands count j next after readCount (by omega) rest
    exact ⟨use :: outputs, need.toList ++ needs, .next i rfl readUse (hj ▸ rows),
      .next demand demands, by rw [values, appended, List.append_assoc]⟩
  · rw [ite_eq_right hi] at accepted
    have eq : i.val = count.val := Nat.le_antisymm inside (Nat.le_of_not_lt hi)
    have same : before = after := by simpa using accepted
    exact ⟨[], [], by rw [eq]; exact .done, .done, by simp [same]⟩
termination_by count.val - i.val
decreasing_by omega

end

/-! Coverage consequences of the two declaration scans -/

/-- An identity in the remaining schedule is visited once, unless a prior
part of the schedule has already visited it. -/
theorem AuthoredOrder.covers {visit : Usize → Nat → Nat → Prop}
    {seen schedule : List Nat} {start stop identity : Nat}
    (order : AuthoredOrder visit seen schedule start stop)
    (required : identity ∈ schedule) (fresh : identity ∉ seen) :
    ∃ source fromPos toPos, source.val = identity ∧ visit source fromPos toPos := by
  induction order with
  | done => simp at required
  | alreadyVisited visited _ ih =>
    rcases List.mem_cons.mp required with same | rest
    · exact (fresh (same ▸ visited)).elim
    · exact ih rest fresh
  | first source eq _ checked _ ih =>
    rcases List.mem_cons.mp required with same | rest
    · exact ⟨source, _, _, eq.trans same.symm, checked⟩
    · by_cases same : identity = source.val
      · exact ⟨source, _, _, same.symm, checked⟩
      · exact ih rest (by simp_all)

/-- The nominal-table suffix makes local and nonlocal source identities
subject to the same authored-declaration rule. -/
theorem sourceCovered {sil : Syntax A S F D} {api : Model M} {a : A} {model : M}
    {active : Active} {structs : Slice S} {app declarations : Slice Usize} {count stop : Nat}
    (order : AuthoredOrder (AuthoredVisit sil api a model active structs) []
      (schedule app declarations count) 0 stop)
    (source : Usize) (bound : source.val < count) :
    ∃ fromPos toPos, AuthoredVisit sil api a model active structs source fromPos toPos := by
  obtain ⟨other, fromPos, toPos, same, visited⟩ :=
    order.covers (identity := source.val) (by simp [schedule, List.mem_range.mpr bound]) (by simp)
  exact ⟨fromPos, toPos, (UScalar.eq_of_val_eq same) ▸ visited⟩

private theorem authoredAdvance {sil : Syntax A S F D} {api : Model M} {a : A} {model : M}
    {active : Active} {structs : Slice S} {source : Usize} {start stop : Nat}
    (visited : AuthoredVisit sil api a model active structs source start stop) :
    stop = start ∨ stop = start + 1 := by
  obtain ⟨_, _, aliasOrDecl⟩ := visited
  rcases aliasOrDecl with ⟨_, _, endOfAlias⟩ | ⟨_, _, emptyOrDecl⟩
  · exact .inl endOfAlias
  · rcases emptyOrDecl with ⟨_, endOfEmpty⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, endOfDecl⟩
    · exact .inl endOfEmpty
    · exact .inr endOfDecl

/-- Each position in the authored prefix comes from a scheduled source
that consumed exactly that position. -/
theorem authoredAt {sil : Syntax A S F D} {api : Model M} {a : A} {model : M}
    {active : Active} {structs : Slice S} {seen sources : List Nat} {start stop : Nat}
    (order : AuthoredOrder (AuthoredVisit sil api a model active structs) seen sources start stop)
    (pos : Nat) (inside : start ≤ pos) (bound : pos < stop) :
    ∃ source, source.val ∈ sources ∧ AuthoredVisit sil api a model active structs source pos (pos + 1) := by
  induction order with
  | done => omega
  | alreadyVisited _ _ ih =>
    obtain ⟨source, member, matched⟩ := ih inside bound
    exact ⟨source, List.mem_cons_of_mem _ member, matched⟩
  | @first _ startPos mid _ _ _ source identityEq _ checked _ ih =>
    by_cases finishes : mid ≤ pos
    · obtain ⟨other, member, matched⟩ := ih finishes bound
      exact ⟨other, List.mem_cons_of_mem _ member, matched⟩
    · have one := authoredAdvance checked
      have posEq : pos = startPos := by omega
      have endEq : mid = startPos + 1 := by omega
      exact ⟨source, by simp [identityEq], by simpa [posEq, endEq] using checked⟩

private theorem PhysicalOrder.atIndex {visit : Nat → PhysicalUse → Option Nat → Prop}
    {start : Nat} {uses : List PhysicalUse} {positions : List Nat}
    (order : PhysicalOrder visit start uses positions) (index : Nat) (use : PhysicalUse)
    (get : uses[index]? = some use) : ∃ fresh, visit (start + index) use fresh := by
  induction order generalizing index with
  | done => simp at get
  | next head _ ih =>
    cases index with
    | zero =>
      simp at get
      subst use
      exact ⟨_, by simpa using head⟩
    | succ index =>
      obtain ⟨fresh, matched⟩ := ih index (by simpa using get)
      exact ⟨fresh, by simpa [Nat.add_assoc, Nat.add_comm 1 index] using matched⟩

private theorem PhysicalOrder.position {visit : Nat → PhysicalUse → Option Nat → Prop}
    {start : Nat} {uses : List PhysicalUse} {positions : List Nat}
    (order : PhysicalOrder visit start uses positions) (j : Nat) (member : j ∈ positions) :
    ∃ index use, uses[index]? = some use ∧ visit (start + index) use (some j) := by
  induction order with
  | done => simp at member
  | @next index use fresh rest positions head _ ih =>
    have later (tail : j ∈ positions) :
        ∃ k item, (use :: rest)[k]? = some item ∧ visit (index + k) item (some j) := by
      obtain ⟨k, item, get, matched⟩ := ih tail
      exact ⟨k + 1, item, by simpa using get, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using matched⟩
    cases fresh with
    | none => exact later member
    | some pos =>
      rcases List.mem_cons.mp member with same | tail
      · subst pos
        exact ⟨0, use, rfl, by simpa using head⟩
      · exact later tail

private theorem namedUnique {sil : Syntax A S F D} {a : A} {structs : Slice S}
    {position : Nat} {left right : Slice U8} {lhs rhs : S}
    (first : NamedAt sil a structs position left lhs) (second : NamedAt sil a structs position right rhs) :
    left = right := by
  have same := Option.some.inj (first.1.symm.trans second.1)
  subst rhs
  exact Result.ok_injective (first.2.symm.trans second.2)

private theorem nameReadUnique {api : Model M} {model : M} {nominal : Name} {left right : Slice U8}
    (first : NameRead api model nominal left) (second : NameRead api model nominal right) : left = right :=
  Result.ok_injective (((nameReadIff api model nominal left).mpr first).symm.trans
    ((nameReadIff api model nominal right).mpr second))

section
variable (sil : Syntax A S F D) (api : Model M) (a : A) (model : M)
variable (active : Active) (structs : Slice S) (authoredEnd : Nat) (needed : List PhysicalUse)

local notation "physicalVisit" => PhysicalVisit sil api a model active structs authoredEnd needed

private theorem Compatible.transitive {api : Model M} {model : M} {left mid right : Usize}
    (first : Compatible api model left mid) (second : Compatible api model mid right) :
    Compatible api model left right := by
  obtain ⟨count, readLeft, readMid, agreeLeft⟩ := first
  obtain ⟨other, readOther, readRight, agreeRight⟩ := second
  have equal := Result.ok_injective (readOther.symm.trans readMid)
  subst other
  refine ⟨count, readLeft, readRight, fun index bound => ?_⟩
  obtain ⟨lhs, middle, lhsRead, middleRead, leftId, leftEncoding⟩ := agreeLeft index bound
  obtain ⟨other, rhs, otherRead, rhsRead, rightId, rightEncoding⟩ := agreeRight index bound
  have equal := Result.ok_injective (otherRead.symm.trans middleRead)
  subst other
  exact ⟨lhs, rhs, lhsRead, rhsRead, leftId.trans rightId, leftEncoding.trans rightEncoding⟩

/-- Each requirement resolves to an authored declaration or to a physical
declaration with the fields of its layout representative. -/
theorem physicalUseCovered {positions : List Nat}
    (order : PhysicalOrder physicalVisit 0 needed positions)
    (index : Nat) (use : PhysicalUse) (get : needed[index]? = some use) :
    PhysicalResolved sil api a model active structs authoredEnd use := by
  induction index using Nat.strong_induction_on generalizing use with
  | ind index ih =>
    obtain ⟨fresh, checked⟩ := order.atIndex index use get
    rw [Nat.zero_add] at checked
    obtain ⟨spelling, named, _, branch⟩ := checked
    cases fresh with
    | some pos =>
      obtain ⟨_, _, _, item, actual, fields⟩ := branch
      exact ⟨pos, spelling, item, named, actual, .inr ⟨use.layout, .inl rfl, fields⟩⟩
    | none =>
      rcases branch with ⟨pos, item, authored, actual⟩ | ⟨earlier, previous, lt, read, previousName, compatible⟩
      · exact ⟨pos, spelling, item, named, actual, .inl authored⟩
      · obtain ⟨pos, key, item, previousKey, actual, resolved⟩ := ih earlier lt previous read
        refine ⟨pos, spelling, item, named, (nameReadUnique previousKey previousName) ▸ actual, ?_⟩
        rcases resolved with authored | ⟨target, same | shared, fields⟩
        · exact .inl authored
        · exact .inr ⟨target, .inr (same ▸ compatible), fields⟩
        · exact .inr ⟨target, .inr (compatible.transitive shared), fields⟩

private theorem distinctPhysical {start : Nat} {uses : List PhysicalUse} {positions : List Nat}
    (order : PhysicalOrder physicalVisit start uses positions) (suffix : needed.drop start = uses) :
    positions.Nodup := by
  induction order with
  | done => simp
  | @next index use fresh rest positions head tail ih =>
    have first : needed[index]? = some use := by
      have := congrArg (fun l : List PhysicalUse => l[0]?) suffix
      simpa [List.getElem?_drop] using this
    have remainder : needed.drop (index + 1) = rest := by
      have := congrArg (List.drop 1) suffix
      simpa [List.drop_drop, Nat.add_comm] using this
    have distinct := ih remainder
    cases fresh with
    | none => exact distinct
    | some pos =>
      refine List.nodup_cons.mpr ⟨?_, distinct⟩
      intro member
      obtain ⟨later, other, get, checked⟩ := tail.position pos member
      obtain ⟨_, headName, _, _, _, _, _, actual, _⟩ := head
      obtain ⟨_, _, _, _, noEarlier, _, _, otherActual, _⟩ := checked
      have same := namedUnique actual otherActual
      exact noEarlier index use (by omega) first (same ▸ headName)

private theorem exactPhysical {positions : List Nat}
    (order : PhysicalOrder physicalVisit 0 needed positions)
    (size : authoredEnd + positions.length = structs.val.length) :
    ∀ pos, pos ∈ positions ↔ authoredEnd ≤ pos ∧ pos < structs.val.length := by
  have bounds : ∀ pos ∈ positions, authoredEnd ≤ pos ∧ pos < structs.val.length := by
    intro pos member
    obtain ⟨_, _, _, _, _, _, lo, _, _, _, actual, _⟩ := order.position pos member
    exact ⟨lo, (List.getElem?_eq_some_iff.mp actual.1).choose⟩
  intro pos
  refine ⟨bounds pos, fun legal => ?_⟩
  by_contra missing
  have nodup := distinctPhysical sil api a model active structs authoredEnd needed order (by simp)
  have subset : (pos :: positions) ⊆ List.range' authoredEnd positions.length := by
    intro j member
    rw [List.mem_range'_1, size]
    rcases List.mem_cons.mp member with same | tail
    · exact same ▸ legal
    · exact bounds j tail
  have impossible := (List.nodup_cons.mpr ⟨missing, nodup⟩).length_le_of_subset subset
  simp at impossible

end


/-! The physical suffix is ordered lexicographically by its retained names. -/

private theorem beforeFrom (left right : Slice U8) (i : Usize) (notPastLeft : i.val ≤ left.val.length)
    (notPastRight : i.val ≤ right.val.length)
    (accepted : before_loop left right i = .ok true) :
    List.Lex (· < ·) (left.val.drop i.val) (right.val.drop i.val) := by
  rw [before_loop.eq_def] at accepted
  by_cases hasLeft : i < left.len
  · rw [ite_eq_left hasLeft] at accepted
    by_cases hasRight : i < right.len
    · rw [ite_eq_left hasRight] at accepted
      obtain ⟨l, readLeft, afterLeft⟩ := bindOk accepted
      obtain ⟨r, readRight, afterRight⟩ := bindOk afterLeft
      have hl : i.val < left.val.length := hasLeft
      have hr : i.val < right.val.length := hasRight
      have elemLeft := sliceIndex readLeft
      have elemRight := sliceIndex readRight
      rw [List.getElem?_eq_getElem hl, Option.some.injEq] at elemLeft
      rw [List.getElem?_eq_getElem hr, Option.some.injEq] at elemRight
      rw [List.drop_eq_getElem_cons hl, List.drop_eq_getElem_cons hr, elemLeft, elemRight]
      by_cases different : (l != r) = true
      · rw [ite_eq_left different] at afterRight
        exact .rel (by simpa using afterRight)
      · rw [ite_eq_right different] at afterRight
        have same : l = r := UScalar.eq_of_val_eq (by simpa using different)
        rw [← same]
        obtain ⟨j, increment, rest⟩ := bindOk afterRight
        have hj := stepValue increment
        have tails := beforeFrom left right j (by omega) (by omega) rest
        exact .cons (hj ▸ tails)
    · rw [ite_eq_right hasRight] at accepted
      have hl : i.val < left.val.length := hasLeft
      have hr : right.val.length ≤ i.val := Nat.le_of_not_lt hasRight
      have impossible : left.val.length < right.val.length := by simpa using accepted
      omega
  · rw [ite_eq_right hasLeft] at accepted
    have hl : left.val.length ≤ i.val := Nat.le_of_not_lt hasLeft
    have short : left.val.length < right.val.length := by simpa using accepted
    rw [List.drop_eq_nil_of_le hl, List.drop_eq_getElem_cons (show i.val < right.val.length by omega)]
    exact .nil
termination_by left.val.length - i.val
decreasing_by omega

private theorem sortedAt (sil : Syntax A S F D) (a : A) (structs : Slice S)
    (start i j : Usize) (afterStart : start.val < j.val)
    (beforeIndex : i.val ≤ j.val) (bound : j.val < structs.val.length)
    (accepted : sorted_loop sil a structs start i = .ok true) :
    ∃ lhs rhs left right, NamedAt sil a structs (j.val - 1) left lhs ∧
      NamedAt sil a structs j.val right rhs ∧ List.Lex (· < ·) left.val right.val := by
  rw [sorted_loop.eq_def, ite_eq_left (show i < structs.len from show i.val < structs.val.length by omega)] at accepted
  by_cases here : i = j
  · subst i
    rw [ite_eq_left (show j > start from afterStart)] at accepted
    obtain ⟨prev, subtracted, afterSub⟩ := bindOk accepted
    obtain ⟨lhs, readLhs, afterLhs⟩ := bindOk afterSub
    obtain ⟨left, readLeft, afterLeft⟩ := bindOk afterLhs
    obtain ⟨rhs, readRhs, afterRhs⟩ := bindOk afterLeft
    obtain ⟨right, readRight, afterRight⟩ := bindOk afterRhs
    obtain ⟨_, compared, afterCompare⟩ := bindOk afterRight
    obtain ⟨ok, _⟩ := positive afterCompare
    exact ⟨lhs, rhs, left, right, ⟨subValue subtracted ▸ sliceIndex readLhs, readLeft⟩,
      ⟨sliceIndex readRhs, readRight⟩,
      by simpa using beforeFrom left right 0#usize (by simp) (by simp) (ok ▸ compared)⟩
  · have ne : i.val ≠ j.val := fun h => here (UScalar.eq_of_val_eq h)
    have step : ∃ next, (i + 1#usize : Result Usize) = .ok next ∧
        sorted_loop sil a structs start next = .ok true := by
      split at accepted
      next =>
        obtain ⟨_, _, afterSub⟩ := bindOk accepted
        obtain ⟨_, _, afterLhs⟩ := bindOk afterSub
        obtain ⟨_, _, afterLeft⟩ := bindOk afterLhs
        obtain ⟨_, _, afterRhs⟩ := bindOk afterLeft
        obtain ⟨_, _, afterRight⟩ := bindOk afterRhs
        obtain ⟨_, _, afterCompare⟩ := bindOk afterRight
        exact bindOk (positive afterCompare).2
      next => exact bindOk accepted
    obtain ⟨next, advanced, rest⟩ := step
    have hj := stepValue advanced
    exact sortedAt sil a structs start next j afterStart (by omega) bound rest
termination_by j.val - i.val
decreasing_by omega

private theorem checkedState (repr : Representation)
    (h : (match repr with
      | .State => Result.ok true
      | .Source _ => Result.ok false
      | .Storage _ => Result.ok false
      | .Target _ => Result.ok false) = .ok true) : repr = .State := by
  cases repr <;> simp_all

/-- Acceptance of the extracted checker covers the entire source schedule
and the named input and output requirements. Every consumed declaration has
its ordered field correspondence witnessed by the same retained slice. -/
theorem sound (sil : Syntax A S F D) (api : Model M) (a : A) (model : M)
    (structs : Slice S) (accepted : check.schema.check sil api a model structs = .ok true) :
    Verified sil api a model structs := by
  unfold check.schema.check at accepted
  obtain ⟨target, readTarget, afterTarget⟩ := bindOk accepted
  obtain ⟨targetCount, readTargetCount, afterTargetCount⟩ := bindOk afterTarget
  obtain ⟨targetBound, afterTargetBound⟩ := unequalGuard afterTargetCount
  obtain ⟨layout, readLayout, afterLayout⟩ := bindOk afterTargetBound
  obtain ⟨isState, readState, afterState⟩ := bindOk afterLayout
  obtain ⟨stateFlag, afterState⟩ := positive (b := isState) afterState
  rw [stateFlag] at readState
  have state := checkedState layout.planned readState
  obtain ⟨augmented, readAugmented, afterAugmented⟩ := bindOk afterState
  obtain ⟨sourceCount, readSourceCount, afterSourceCount⟩ := bindOk afterAugmented
  obtain ⟨sourceBound, afterSourceBound⟩ := unequalGuard afterSourceCount
  obtain ⟨source, readSource, afterSource⟩ := bindOk afterSourceBound
  obtain ⟨compareSource, afterSourceEq⟩ := unequalGuard afterSource
  have sourceEq : layout.source = source := UScalar.eq_of_val_eq (by simpa using compareSource)
  have activeSource : api.active_source model = .ok layout.source := sourceEq.symm ▸ readSource
  obtain ⟨app, readApp, afterApp⟩ := bindOk afterSourceEq
  obtain ⟨declarations, readDeclarations, afterDeclarations⟩ := bindOk afterApp
  obtain ⟨authoredEnd, checkedAuthored, afterAuthored⟩ := bindOk afterDeclarations
  cases authoredEnd with
  | none => simp at afterAuthored
  | some authoredEnd =>
    obtain ⟨inputs, readInputs, afterInputs⟩ := bindOk afterAuthored
    obtain ⟨inputVec, checkedInputs, afterInputScan⟩ := bindOk afterInputs
    cases inputVec with
    | none => simp at afterInputScan
    | some inputVec =>
      obtain ⟨⟨valid, needed⟩, checkedOutputs, afterOutputScan⟩ := bindOk afterInputScan
      obtain ⟨pass, afterOutputScan⟩ := positive (b := valid) afterOutputScan
      obtain ⟨inOrder, checkedOrder, afterSorted⟩ := bindOk afterOutputScan
      obtain ⟨ordered, checkedPhysical⟩ := positive (b := inOrder) afterSorted
      have sortedNames : PhysicalNamesSorted sil a structs authoredEnd.val := by
        intro j afterStart bound
        exact sortedAt sil a structs authoredEnd authoredEnd j afterStart (Nat.le_of_lt afterStart)
          bound (ordered ▸ checkedOrder)
      let active : Active := ⟨layout.source, augmented⟩
      have sourceOrder := authoredCoverage sil api a model active structs sourceCount app declarations
        authoredEnd readSourceCount checkedAuthored
      obtain ⟨inputNames, allInputs, inputValues⟩ :=
        inputDemands api model inputs 0#usize (alloc.vec.Vec.new PhysicalUse) inputVec checkedInputs
      have gatheredInputs : inputVec.val = inputNames := by simpa [alloc.vec.Vec.new] using inputValues
      have outputRun := pass ▸ checkedOutputs
      have read := outputRun
      rw [output_uses, output_uses_loop.eq_def] at read
      obtain ⟨outputCount, readOutputCount, _⟩ := bindOk read
      obtain ⟨outputs, outputNames, outputRows, allOutputs, outputValues⟩ :=
        outputDemands api model outputCount 0#usize inputVec needed readOutputCount (by simp) outputRun
      obtain ⟨positions, order, exactSize⟩ :=
        physicalCoverage sil api a model active structs authoredEnd needed.deref authoredEnd 0#usize checkedPhysical
      have completeOrder : PhysicalOrder
          (PhysicalVisit sil api a model active structs authoredEnd.val (inputNames ++ outputNames))
          0 (inputNames ++ outputNames) positions := by
        simpa [alloc.vec.Vec.deref, Slice.from_val, outputValues, gatheredInputs] using order
      refine ⟨target, targetCount, layout, sourceCount, active, app, declarations, authoredEnd.val,
        inputs, outputCount, outputs, inputNames, outputNames, positions,
        readTarget, readTargetCount, Nat.lt_of_not_ge targetBound, readLayout, state,
        rfl, activeSource, readSourceCount, Nat.lt_of_not_ge sourceBound,
        generatedIff api model target augmented readAugmented, readApp, readDeclarations,
        sourceOrder, readInputs, allInputs, readOutputCount, outputRows, allOutputs, completeOrder, sortedNames, by omega, ?_⟩
      exact exactPhysical sil api a model active structs authoredEnd.val _ completeOrder exactSize

end Schema
