import ShellSpec
import ReaderProof

open Aeneas Aeneas.Std Aeneas.Std.WP Validator ReaderProof
open Validator.check.shell Validator.check.shell.artifact

namespace Shell

open Classical

private theorem post {m : Result α} {x : α} {p : α → Prop}
    (h : m = .ok x) (specification : spec m p) : p x := by
  simpa only [h, spec_ok] using specification

private theorem sumVal {ty : UScalarTy} {a b c : UScalar ty} (h : a + b = Result.ok c) :
    c.val = a.val + b.val := by
  have arithmetic := UScalar.add_equiv a b
  rw [h] at arithmetic
  exact arithmetic.2.1

private theorem increment {i j : Usize} (h : i + 1#usize = Result.ok j) :
    j.val = i.val + 1 := by
  simpa using sumVal h

private theorem vecIndex {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok x) :
    v.val[i.val]? = some x :=
  sliceIndex (s := v.slice) h

private theorem inside {v : Slice α} {i : Usize} {x : α}
    (h : v.val[i.val]? = some x) : i.val < v.val.length :=
  (List.getElem?_eq_some_iff.mp h).choose

private theorem vecEq {a b : alloc.vec.Vec α} (h : a.val = b.val) : a = b :=
  alloc.vec.Vec.ext _ _ h

private theorem bytesEq {a b : Slice U8} (h : same_bytes a b = .ok true) :
    a.val = b.val :=
  congrArg Slice.val (byteEq a b h)

private theorem bytesValue (a b : Slice U8) :
    same_bytes a b = .ok (decide (a.val = b.val)) := by
  have s := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a b
    (fun _ _ => by simp [spec_ok])
  obtain ⟨value, read, equal⟩ := specReturn s
  change same_bytes a b = .ok value at read
  rw [read]
  have contents : a = b ↔ a.val = b.val :=
    ⟨congrArg Slice.val, Slice.ext a b⟩
  cases value <;> simp_all

private theorem namedVec {a b : alloc.vec.Vec U8} (h : same_bytes a.deref b.deref = .ok true) :
    a = b :=
  vecEq (by simpa [alloc.vec.Vec.deref, Slice.from_val] using bytesEq h)

-- Invert a boolean guard on a successful path, retaining the comparison.
local macro "accepted_guard " h:ident " as " fact:ident : tactic =>
  `(tactic| (
    obtain ⟨tested, $fact, tail⟩ := bindOk ($h)
    cases tested <;> first
    | solve | simp at tail
    | simp only [ite_true] at tail
      have $h := tail))

-- Walk a successful loop up to the requested index. Each iteration
-- establishes the property at its current position and advances once.
private theorem coverRange (stop : Nat) (loop : Usize → Result α) (value : α)
    (covered : Nat → Prop)
    (step : ∀ i, i.val < stop → loop i = .ok value →
      covered i.val ∧ ∃ next : Usize, next.val = i.val + 1 ∧ loop next = .ok value)
    (i : Usize) (k : Nat) (le : i.val ≤ k) (lt : k < stop)
    (ok : loop i = .ok value) : covered k := by
  obtain ⟨current, next, advance, rest⟩ := step i (by omega) ok
  by_cases same : i.val = k
  · exact same ▸ current
  · exact coverRange stop loop value covered step next k (by omega) lt rest
termination_by stop - i.val
decreasing_by omega

private theorem coverLoop (stop : Nat) (loop : Usize → Result α) (value : α) (covered : Nat → Prop)
    (step : ∀ i, i.val < stop → loop i = .ok value →
      covered i.val ∧ ∃ next : Usize, next.val = i.val + 1 ∧ loop next = .ok value)
    (ok : loop 0#usize = .ok value) :
    ∀ i, i < stop → covered i := by
  intro i lt
  exact coverRange stop loop value covered step 0#usize i (by simp) lt ok

private theorem dimension {a b : Dim} (h : same_dim a b = .ok true) : a = b := by
  cases a <;> cases b <;> simp_all [same_dim]

private theorem silTypeEq {a b : SilType} (h : same_type a b = .ok true) : a = b := by
  unfold same_type at h
  accepted_guard h as base
  split at h
  · rename_i builtin
    accepted_guard h as inner
    have base := namedVec base
    have inner := dimension inner
    have outer := dimension h
    cases a
    cases b
    simp_all
  · simp at h

private theorem hasName {a : Option (alloc.vec.Vec U8)} {b : Slice U8}
    (h : has_name a b = .ok true) : ∃ v, a = some v ∧ v.val = b.val := by
  cases a with
  | none => simp [has_name] at h
  | some v => exact ⟨v, rfl, by simpa [alloc.vec.Vec.deref, Slice.from_val] using bytesEq h⟩

private theorem sourceTypeEq {a b : SourceType} (h : same_source_type a b = .ok true) : a = b := by
  unfold same_source_type at h
  accepted_guard h as key
  accepted_guard h as dim
  have keys := namedVec key
  have dims := dimension dim
  have states : a.actor_state = b.actor_state := by
    cases hb : b.actor_state with
    | none =>
      rw [hb] at h
      cases ha : a.actor_state <;> simp_all [same_name, core.option.Option.is_none]
    | some v =>
      rw [hb] at h
      obtain ⟨u, hu, eq⟩ := hasName (a := a.actor_state) (b := v.deref) h
      have same : u = v := vecEq (by simpa [alloc.vec.Vec.deref, Slice.from_val] using eq)
      rw [hu, same]
  cases a
  cases b
  simp_all

private theorem actorId {a : ActorId} {key : alloc.vec.Vec U8}
    (h : same_actor a key.deref = .ok true) : ActorIdentity a key := by
  unfold same_actor at h
  accepted_guard h as resolved
  exact ⟨namedVec resolved, namedVec h⟩

private theorem copied {s : Slice U8} {v : alloc.vec.Vec U8}
    (h : alloc.slice.Slice.to_vec core.clone.CloneU8 s = .ok v) : v.val = s.val :=
  congrArg Slice.val (post h (alloc.slice.Slice.to_vec_spec _ _ (fun _ _ => rfl))).symm

private theorem appended {v out : alloc.vec.Vec U8} {s : Slice U8}
    (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = .ok out) :
    out.val = v.val ++ s.val := by
  unfold alloc.vec.Vec.extend_from_slice at h
  split at h
  · obtain ⟨cloned, read, result⟩ := bindOk h
    have same := (post read (Aeneas.Std.List.clone_spec (fun _ _ => rfl))).1
    cases Result.ok_injective result
    rw [alloc.vec.Vec.from_val, same]
  · simp at h

private theorem addressValue (ty : SourceType) :
    address ty = .ok (decide (addressType ty)) := by
  classical
  unfold address
  simp only [lift, bind_ok, bytesValue, alloc.vec.Vec.deref, Slice.from_val]
  change (if decide (ty.name.val = bytes "cov_id") then .ok true
    else Result.ok (decide (ty.name.val = bytes "p2sh"))) = _
  by_cases h : ty.name.val = bytes "cov_id" <;> simp [addressType, h]

private theorem handleValue (ty : SourceType) :
    actor_handle ty = .ok (decide (handleType ty)) := by
  classical
  unfold actor_handle
  simp only [lift, bind_ok, bytesValue, alloc.vec.Vec.deref, Slice.from_val]
  change (if decide (ty.name.val = bytes "actor_type") then _ else Result.ok false) = _
  by_cases h : ty.name.val = bytes "actor_type"
  · cases hd : ty.dim <;> simp [handleType, h, hd, core.option.Option.is_some]
  · simp [handleType, h]

private theorem lowered {ty : SourceType} {sil : SilType} (h : lower ty = .ok sil) :
    Lowered ty sil := by
  classical
  unfold lower at h
  simp only [handleValue, addressValue, bind_ok, decide_eq_true_eq] at h
  by_cases handle : handleType ty
  · simp only [handle, ite_true, lift, bind_ok] at h
    obtain ⟨base, read, h⟩ := bindOk h
    cases Result.ok_injective h
    rw [Lowered, ite_eq_left (Or.inl handle : handleType ty ∨ addressType ty)]
    exact ⟨copied read, rfl, rfl, rfl⟩
  · by_cases addr : addressType ty
    · simp only [handle, addr, ite_false, ite_true, lift, bind_ok] at h
      obtain ⟨base, read, h⟩ := bindOk h
      cases Result.ok_injective h
      rw [Lowered, ite_eq_left (Or.inr addr : handleType ty ∨ addressType ty)]
      exact ⟨copied read, rfl, rfl, rfl⟩
    · simp only [handle, addr, ite_false, lift, bind_ok, bytesValue,
        alloc.vec.Vec.deref, Slice.from_val, decide_eq_true_eq] at h
      have tested : ∀ value, (if ty.name.val = bytes "int" then .ok true
          else if ty.name.val = bytes "temporal" then .ok true
          else if ty.name.val = bytes "bool" then .ok true
          else if ty.name.val = bytes "byte" then .ok true
          else if ty.name.val = bytes "string" then .ok true
          else if ty.name.val = bytes "pubkey" then .ok true
          else if ty.name.val = bytes "sig" then .ok true
          else Result.ok (decide (ty.name.val = bytes "datasig"))) = .ok value →
          (value = true ↔ builtinType ty.name.val) := by
        intro value read
        simp only [builtinType, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
          or_false]
        repeat' split at read
        all_goals simp_all
        rw [← read, decide_eq_true_eq]
      obtain ⟨builtin, readBuiltin, h⟩ := bindOk h
      obtain ⟨base, readBase, h⟩ := bindOk h
      cases Result.ok_injective h
      unfold Lowered
      rw [ite_eq_right (by simp [handle, addr])]
      have baseEq := copied readBase
      rw [Slice.from_val] at baseEq
      exact ⟨vecEq baseEq, tested _ readBuiltin, rfl, rfl⟩

private theorem byteType {len : Usize} {ty : SourceType} (h : bytes_type len = .ok ty) :
    byteField len ty := by
  simp only [bytes_type, lift, bind_ok] at h
  obtain ⟨base, read, h⟩ := bindOk h
  cases Result.ok_injective h
  exact ⟨copied read, rfl, rfl⟩

private theorem byteFieldUnique {len : Usize} {a b : SourceType}
    (ha : byteField len a) (hb : byteField len b) : a = b := by
  have key := vecEq (ha.1.trans hb.1.symm)
  have dim := ha.2.1.trans hb.2.1.symm
  have state := ha.2.2.trans hb.2.2.symm
  cases a
  cases b
  simp_all

private theorem pushed {v out : alloc.vec.Vec α} {x : α} (h : v.push x = .ok out) :
    out.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    simp [alloc.vec.Vec.from_val, List.concat_eq_append]
  · simp at h

private theorem quotient {a b q : Usize} (positive : 0 < b.val) (h : a / b = Result.ok q) :
    q.val = a.val / b.val := by
  obtain ⟨v, divided, valEq⟩ := UScalar.div_spec a (by omega : b.val ≠ 0)
  exact Result.ok_injective (divided.symm.trans h) ▸ valEq

private theorem product {a b c : Usize} (h : a * b = Result.ok c) :
    c.val = a.val * b.val := by
  have arithmetic := UScalar.mul_equiv a b
  change UScalar.mul a b = .ok c at h
  rw [h] at arithmetic
  exact arithmetic.2.1

-- Find the most significant decimal place. A successful multiplication
-- strictly increases the divisor and keeps it within the machine word.
private theorem largestPlace (value divisor : Usize) (places : Nat) (divisorEq : divisor.val = 10 ^ places)
    (lower : places = 0 ∨ divisor.val ≤ value.val) {out : Usize}
    (h : append_decimal_loop0 value divisor = .ok out) :
    ∃ exponent : Nat, out.val = 10 ^ exponent ∧
      (exponent = 0 ∨ out.val ≤ value.val) ∧ value.val < 10 ^ (exponent + 1) := by
  have positive : 0 < divisor.val := by rw [divisorEq]; positivity
  rw [append_decimal_loop0.eq_def] at h
  obtain ⟨q, divided, h⟩ := bindOk h
  have qval := quotient positive divided
  split at h
  · rename_i atLeastTen
    obtain ⟨next, widened, h⟩ := bindOk h
    have widen : next.val = divisor.val * 10 := product widened
    have nextPower : next.val = 10 ^ (places + 1) := by
      rw [widen, divisorEq, Nat.pow_succ]
    have ten : 10 ≤ q.val := by scalar_tac
    have nextLower : next.val ≤ value.val := by
      rw [qval, Nat.le_div_iff_mul_le positive] at ten
      simpa [widen, Nat.mul_comm] using ten
    exact largestPlace value next (places + 1) nextPower (Or.inr nextLower) h
  · rename_i single
    cases Result.ok_injective h
    refine ⟨places, divisorEq, lower, ?_⟩
    have ten : q.val < 10 := by scalar_tac
    rw [qval, Nat.div_lt_iff_lt_mul positive] at ten
    simpa [Nat.pow_succ, ← divisorEq, Nat.mul_comm] using ten
termination_by value.val + 1 - divisor.val
decreasing_by omega

private def placeFor : Nat → Nat
  | 0 => 0
  | width + 1 => 10 ^ width

private theorem placeFor_div (w : Nat) : 10 ^ w / 10 = placeFor w := by
  cases w <;> simp [placeFor, Nat.pow_succ]

private theorem placeFor_pos {width : Nat} : 0 < placeFor (width + 1) := by
  unfold placeFor
  positivity

-- At each digit the current value fits the remaining width. Dividing and
-- taking the remainder produces the next digit and the value for the tail.
private theorem digitsLoop (width : Nat) {key out : alloc.vec.Vec U8} {n divisor : Usize}
    (divisorEq : divisor.val = placeFor width) (fit : n.val < 10 ^ width)
    (h : append_decimal_loop1 key n divisor = .ok out) :
    out.val = key.val ++ decimalDigits n.val width := by
  induction width generalizing key n divisor with
  | zero =>
    rw [append_decimal_loop1.eq_def] at h
    have stop : ¬ divisor > 0#usize := by
      change divisor.val = 0 at divisorEq
      scalar_tac
    rw [ite_eq_right stop] at h
    cases Result.ok_injective h
    simp [decimalDigits]
  | succ w ih =>
    have positive : 0 < divisor.val := divisorEq ▸ placeFor_pos
    rw [append_decimal_loop1.eq_def, ite_eq_left (show divisor > 0#usize from by scalar_tac)] at h
    obtain ⟨q, divided, h⟩ := bindOk h
    simp only [lift, bind_ok] at h
    obtain ⟨digit, ascii, h⟩ := bindOk h
    obtain ⟨key', grew, h⟩ := bindOk h
    obtain ⟨tailValue, remainder, h⟩ := bindOk h
    obtain ⟨tailDivisor, dividedDivisor, h⟩ := bindOk h
    change divisor.val = 10 ^ w at divisorEq
    have qval := quotient positive divided
    have belowTen : q.val < 10 := by
      rw [qval, Nat.div_lt_iff_lt_mul positive, divisorEq, Nat.mul_comm, ← Nat.pow_succ]
      exact fit
    have castEq : (UScalar.cast .U8 q).val = q.val := by
      apply UScalar.cast_val_mod_pow_of_inBounds_eq
      change q.val < 256
      omega
    have digitEq : digit.val = 48 + q.val := by rw [sumVal ascii, castEq]; rfl
    have remEq := post remainder (UScalar.rem_spec n (show divisor.val ≠ 0 by omega))
    have tailFits : tailValue.val < 10 ^ w := by
      rw [remEq, ← divisorEq]
      exact Nat.mod_lt _ positive
    have tailPlace : tailDivisor.val = placeFor w := by
      rw [quotient (by decide : 0 < (10#usize).val) dividedDivisor, divisorEq]
      exact placeFor_div w
    rw [ih tailPlace tailFits h, pushed grew, remEq, divisorEq]
    simp only [List.append_assoc, List.singleton_append, decimalDigits]
    congr 2
    apply UScalar.eq_of_val_eq
    have eq : n.val / (10 ^ w) = q.val := by rw [qval, divisorEq]
    simp only [digitEq, UScalar.ofNatCore_val_eq, eq, Nat.mod_eq_of_lt belowTen]

private theorem decimal {key out : alloc.vec.Vec U8} {n : Usize}
    (h : append_decimal key n = .ok out) :
    ∃ places : Nat, (places = 0 ∨ 10 ^ places ≤ n.val) ∧ n.val < 10 ^ (places + 1) ∧
      out.val = key.val ++ decimalDigits n.val (places + 1) := by
  unfold append_decimal at h
  obtain ⟨divisor, found, h⟩ := bindOk h
  obtain ⟨places, power, lo, hi⟩ := largestPlace n 1#usize 0 (by rfl) (Or.inl rfl) found
  exact ⟨places, by simpa only [power] using lo, hi, digitsLoop (places + 1) power hi h⟩

private theorem spellingSound {ty : SourceType} {out : alloc.vec.Vec U8}
    (h : layout_spelling ty = .ok out) : LayoutSpelling ty out.val := by
  classical
  unfold layout_spelling at h
  simp only [handleValue, bind_ok, decide_eq_true_eq] at h
  by_cases isHandle : handleType ty
  · simp only [isHandle, ite_true, lift, bind_ok] at h
    rw [LayoutSpelling, ite_eq_left (Or.inl isHandle : handleType ty ∨ (ty.dim = .Scalar ∧ addressType ty))]
    exact copied h
  · simp only [isHandle, ite_false] at h
    cases dim : ty.dim with
    | Scalar =>
      simp only [dim, bind_ok, addressValue, decide_eq_true_eq] at h
      change (if addressType ty then _ else _) = Result.ok out at h
      by_cases isAddr : addressType ty
      · simp only [isAddr, ite_true, lift, bind_ok] at h
        simp only [LayoutSpelling, isAddr, dim, true_and, or_true, ite_true]
        exact copied h
      · simp only [isAddr, ite_false] at h
        obtain ⟨key, read, h⟩ := bindOk h
        cases Result.ok_injective h
        simpa [LayoutSpelling, isHandle, isAddr, dim, alloc.vec.Vec.deref, Slice.from_val] using copied read
    | Dynamic =>
      simp only [dim, bind_ok, lift] at h
      obtain ⟨key, read, continued⟩ := bindOk h
      have keyEq : key.val = ty.name.val := by
        simpa [alloc.vec.Vec.deref, Slice.from_val] using copied read
      have spelled := appended continued
      rw [keyEq] at spelled
      simp only [LayoutSpelling, isHandle, dim, reduceCtorEq, false_and, or_false, ite_false]
      exact spelled
    | Fixed len =>
      simp only [dim, bind_ok] at h
      obtain ⟨key, read, h⟩ := bindOk h
      obtain ⟨opened, openBracket, h⟩ := bindOk h
      obtain ⟨withNum, numeric, closing⟩ := bindOk h
      have keyEq : key.val = ty.name.val := by
        simpa [alloc.vec.Vec.deref, Slice.from_val] using copied read
      obtain ⟨places, lo, hi, digits⟩ := decimal numeric
      simp only [LayoutSpelling, isHandle, dim, reduceCtorEq, false_and, or_false, ite_false]
      refine ⟨places, lo, hi, ?_⟩
      rw [pushed closing, digits, pushed openBracket, keyEq]
      rfl

private theorem physicalSlot {actual : PhysicalField} {key : alloc.vec.Vec U8}
    {ty : SourceType} {len : Usize}
    (h : physical_field actual key.deref ty len = .ok true) :
    PhysicalSlot actual key ty len := by
  unfold physical_field at h
  accepted_guard h as named
  accepted_guard h as typed
  obtain ⟨spelling, computed, h⟩ := bindOk h
  accepted_guard h as spelled
  have lenEq : actual.packed_len = len := by simpa using h
  exact ⟨namedVec named, sourceTypeEq typed, lenEq, (namedVec spelled).symm ▸ spellingSound computed⟩

private theorem initSlot {contract : Contract} {i : Usize} {key : Slice U8}
    {ty : SourceType} {sil : SilType} {generated : Bool}
    (loweredType : lower ty = .ok sil) (h : sil_field contract i key sil generated = .ok true) :
    ConstructorSlot contract i.val generated key.val ty := by
  unfold sil_field at h
  obtain ⟨⟨init, suffix⟩, read, h⟩ := bindOk h
  have initial : init.val ++ suffix.val = initializerName generated key.val := by
    cases generated with
    | false =>
      simp only [lift, bind_ok] at read
      obtain ⟨base, copiedBase, result⟩ := bindOk read
      cases Result.ok_injective result
      exact congrArg (· ++ key.val) (copied copiedBase)
    | true =>
      simp only [ite_true, lift, bind_ok] at read
      obtain ⟨base, copiedBase, read⟩ := bindOk read
      obtain ⟨tail, drop, result⟩ := bindOk read
      cases Result.ok_injective result
      have contents := copied copiedBase
      rw [Slice.index_SliceIndexRangeFromUsizeSliceInst] at drop
      rw [contents]
      unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index at drop
      split at drop
      · cases Result.ok_injective drop
        simp [initializerName, Slice.drop, Slice.len, Array.to_slice]
        rfl
      · simp at drop
  obtain ⟨initial, extended, h⟩ := bindOk h
  obtain ⟨param, readParam, h⟩ := bindOk h
  obtain ⟨field, readField, h⟩ := bindOk h
  cases hp : param.ty <;> simp only [hp] at h
  · simp at h
  rename_i paramTy
  cases hf : field.declaration.ty <;> simp only [hf] at h
  · simp at h
  rename_i fieldTy
  accepted_guard h as namedParam
  accepted_guard h as typedParam
  accepted_guard h as namedField
  accepted_guard h as typedField
  obtain ⟨id, initialized, same⟩ := hasName h
  have paramName := namedVec namedParam
  refine ⟨param, field, sil, id, vecIndex readParam, vecIndex readField, lowered loweredType,
    ?_, ?_, ?_, ?_, initialized, ?_⟩
  · rw [hp, silTypeEq typedParam]
  · rw [hf, silTypeEq typedField]
  · simpa [alloc.vec.Vec.deref, Slice.from_val] using bytesEq namedField
  · rwa [paramName, appended extended]
  · rw [paramName]
    exact vecEq (by simpa [alloc.vec.Vec.deref, Slice.from_val] using same)

private theorem pragma {contract : Contract} (h : valid_pragma contract = .ok true) :
    ∃ lang version, contract.pragma = some (lang, version) ∧
      lang.val = bytes "silverscript" ∧ version.val = bytes "^0.1.0" := by
  unfold valid_pragma at h
  cases hp : contract.pragma with
  | none => simp [hp] at h
  | some pair =>
    obtain ⟨lang, version⟩ := pair
    simp only [hp, lift, bind_ok] at h
    accepted_guard h as langEq
    refine ⟨lang, version, rfl, ?_, ?_⟩
    · convert bytesEq langEq using 1 <;> (first | rfl | simp [alloc.vec.Vec.deref, Slice.from_val])
    · convert bytesEq h using 1 <;> (first | rfl | simp [alloc.vec.Vec.deref, Slice.from_val])

private theorem storageId {actual : layout.StorageFieldId} {source : Source} {field : SourceField}
    (h : layout.storage_field actual source field = .ok true) :
    StorageIdentity source field actual := by
  unfold layout.storage_field at h
  accepted_guard h as state
  exact ⟨namedVec state, namedVec h⟩

private theorem authoredId {actual : layout.SourceFieldId} {source : Source} {field : SourceField}
    (h : layout.source_field actual source field = .ok true) :
    AuthoredIdentity source field actual := by
  unfold layout.source_field at h
  accepted_guard h as state
  exact ⟨namedVec state, namedVec h⟩

private theorem table {actual : Slice ActorId} {expected : Slice (alloc.vec.Vec U8)}
    (h : same_table actual expected = .ok true) :
    actual.val.length = expected.val.length ∧
      Covers expected.val actual.val 0 (fun n a => ActorIdentity a n) := by
  dsimp only [same_table] at h
  split at h
  · simp at h
  rename_i size
  have length : actual.val.length = expected.val.length := by
    simpa using size
  refine ⟨length, coverLoop _ _ true _ ?_ h⟩
  intro i hi step
  rw [same_table_loop.eq_def, ite_eq_left (show i < actual.len from by scalar_tac)] at step
  obtain ⟨a, ra, step⟩ := bindOk step
  obtain ⟨e, re, step⟩ := bindOk step
  accepted_guard step as checked
  obtain ⟨next, advance, step⟩ := bindOk step
  exact ⟨⟨e, a, sliceIndex re, by simpa using sliceIndex ra, actorId checked⟩,
    next, increment advance, step⟩

private theorem generatedId {source : Source} {actual : GeneratedId} {role : Role}
    (h : same_generated source actual role = .ok true) : GeneratedIdentity source role actual := by
  cases actual <;> cases role <;> simp only [same_generated, GeneratedIdentity] at *
  all_goals try solve | simp at h
  · exact actorId h
  · accepted_guard h as app
    exact ⟨namedVec app, namedVec h⟩
  · obtain ⟨family, read, h⟩ := bindOk h
    accepted_guard h as app
    accepted_guard h as id
    have ⟨size, entries⟩ := table h
    exact ⟨family, vecIndex read, namedVec app, namedVec id,
      by simpa [alloc.vec.Vec.deref, Slice.from_val] using size,
      by simpa [alloc.vec.Vec.deref, Slice.from_val] using entries⟩

private theorem generatedSlots {source : Source} {physical : Slice PhysicalField}
    {contract : Contract} {headFields : Slice Generated}
    (h : check_generated source physical contract headFields = .ok (.Ok ())) :
    ∀ i, i < headFields.val.length →
      ∃ e a, headFields.val[i]? = some e ∧ physical.val[i]? = some a ∧
        GeneratedSlot source contract i e a := by
  refine coverLoop _ _ (core.result.Result.Ok (E := check.shell.Error) ()) _ ?_ h
  intro i hi step
  rw [check_generated_loop.eq_def, ite_eq_left (show i < headFields.len from hi)] at step
  obtain ⟨e, re, step⟩ := bindOk step
  obtain ⟨a, ra, step⟩ := bindOk step
  obtain ⟨ty, rt, step⟩ := bindOk step
  cases aid : a.id <;> simp only [aid] at step
  · rename_i id
    accepted_guard step as idCheck
    accepted_guard step as physicalCheck
    obtain ⟨sil, loweredType, step⟩ := bindOk step
    accepted_guard step as constructor
    obtain ⟨next, advanced, rest⟩ := bindOk step
    have actual : PhysicalSlot a e.name ty e.len := physicalSlot physicalCheck
    have facts : byteField e.len a.ty ∧ PhysicalSlot a e.name a.ty e.len ∧
        ConstructorSlot contract i.val true e.name.val a.ty := by
      rw [actual.2.1]
      refine ⟨byteType rt, actual, ?_⟩
      simpa [alloc.vec.Vec.deref, Slice.from_val] using initSlot loweredType constructor
    exact ⟨⟨e, a, sliceIndex re, sliceIndex ra, id, aid, generatedId idCheck, facts⟩,
      next, increment advanced, rest⟩
  · simp at step

private theorem storageSlots {source : Source} {physical : Slice PhysicalField}
    {contract : Contract} {offset : Usize}
    (h : check_storage source physical contract offset = .ok (.Ok ())) :
    ∀ i, i < source.fields.val.length →
      ∃ e a, source.fields.val[i]? = some e ∧ physical.val[offset.val + i]? = some a ∧
        StorageSlot source contract (offset.val + i) e a := by
  refine coverLoop _ _ (core.result.Result.Ok (E := check.shell.Error) ()) _ ?_ h
  intro i hi step
  rw [check_storage_loop.eq_def, ite_eq_left (show i < source.fields.len from hi)] at step
  obtain ⟨atField, added, step⟩ := bindOk step
  obtain ⟨e, re, step⟩ := bindOk step
  obtain ⟨a, ra, step⟩ := bindOk step
  cases aid : a.id <;> simp only [aid] at step
  · simp at step
  rename_i id
  accepted_guard step as idCheck
  accepted_guard step as physicalCheck
  obtain ⟨sil, loweredType, step⟩ := bindOk step
  accepted_guard step as constructor
  obtain ⟨next, advanced, rest⟩ := bindOk step
  refine ⟨⟨e, a, vecIndex re, ?_, id, aid, storageId idCheck, physicalSlot physicalCheck, ?_⟩,
    next, increment advanced, rest⟩
  · rw [← sumVal added]
    exact sliceIndex ra
  · rw [← sumVal added]
    simpa [alloc.vec.Vec.deref, Slice.from_val] using initSlot loweredType constructor

private theorem layoutStorage {source : Source} {plan : layout.SourceLayout}
    (h : layout.matches_storage source plan = .ok true) :
    Covers source.fields.val plan.storage_fields.val 0 (Stored source) ∧
      Covers source.fields.val plan.storage_map.val 0 (Projection source) := by
  have slots : ∀ i, i < source.fields.val.length →
      ∃ e s p, source.fields.val[i]? = some e ∧ plan.storage_fields.val[i]? = some s ∧
        plan.storage_map.val[i]? = some p ∧ Stored source e s ∧ Projection source e p := by
    refine coverLoop _ _ true _ ?_ h
    intro i hi step
    rw [layout.matches_storage_loop.eq_def, ite_eq_left (show i < source.fields.len from hi)] at step
    obtain ⟨e, re, step⟩ := bindOk step
    obtain ⟨s, rs, step⟩ := bindOk step
    obtain ⟨p, rp, step⟩ := bindOk step
    cases hp : p.physical <;> simp only [hp] at step
    · simp at step
    rename_i id
    accepted_guard step as stored
    accepted_guard step as projection
    accepted_guard step as physical
    accepted_guard step as typed
    split at step
    · simp at step
    rename_i packed
    obtain ⟨next, advance, rest⟩ := bindOk step
    refine ⟨⟨e, s, p, vecIndex re, vecIndex rs, vecIndex rp, ?_, ?_⟩, next, increment advance, rest⟩
    · exact ⟨storageId stored, sourceTypeEq typed, by simpa only [bne_iff_ne, not_not] using packed⟩
    · exact ⟨storageId projection, id, hp, storageId physical⟩
  constructor
  · intro i hi
    obtain ⟨e, s, _, re, rs, _, stored, _⟩ := slots i hi
    exact ⟨e, s, re, by simpa using rs, stored⟩
  · intro i hi
    obtain ⟨e, _, p, re, _, rp, _, projected⟩ := slots i hi
    exact ⟨e, p, re, by simpa using rp, projected⟩

private theorem emptyValue {s : Slice α} {b : Bool}
    (h : core.slice.Slice.is_empty s = .ok b) : b = true ↔ s.val = [] := by
  simpa using post h (core.slice.Slice.is_empty_spec s)

private theorem layoutGenerated {source : Source} {plan : layout.SourceLayout}
    {headFields : Slice Generated}
    (h : layout.matches_generated source plan.generated headFields = .ok true) :
    match plan.generated with
    | none => headFields.val = []
    | some ids => headFields.val ≠ [] ∧ ids.val.length = headFields.val.length ∧
        Covers headFields.val ids.val 0 (fun e => GeneratedIdentity source e.role) := by
  unfold layout.matches_generated at h
  cases hg : plan.generated with
  | none => exact (emptyValue (by simpa only [hg] using h)).mp rfl
  | some ids =>
    simp only [hg] at h
    obtain ⟨isEmpty, tested, h⟩ := bindOk h
    cases isEmpty <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
    · split at h
      · simp at h
      rename_i checked
      have size : ids.val.length = headFields.val.length := by simpa using checked
      refine ⟨fun empty => Bool.noConfusion ((emptyValue tested).mpr empty), size,
        coverLoop _ _ true _ ?_ h⟩
      intro i hi step
      rw [layout.matches_generated_loop.eq_def,
        ite_eq_left (show i < ids.len from by scalar_tac)] at step
      obtain ⟨id, ri, step⟩ := bindOk step
      obtain ⟨e, re, step⟩ := bindOk step
      accepted_guard step as role
      obtain ⟨next, advance, rest⟩ := bindOk step
      exact ⟨⟨e, id, sliceIndex re, by simpa using vecIndex ri, generatedId role⟩,
        next, increment advance, rest⟩
    · simp at h

/-! The nominal schema consumes one authored position for ordinary and
digest fields, and none for a virtual field with no authored declaration. -/

private theorem dropRead {xs : List α} {i : Nat} {x : α} (h : xs[i]? = some x) :
    xs.drop i = x :: xs.drop (i + 1) := by
  obtain ⟨inside, equal⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.drop_eq_getElem_cons inside, equal]

private theorem digestLoop {digests : alloc.vec.Vec Digest} {key : Slice U8} {value : Option Digest}
    (i : Usize) (h : layout.digest_slot_loop digests key i = .ok value) :
    (digests.val.drop i.val).find? (fun d => decide (d.field.val = key.val)) = value := by
  rw [layout.digest_slot_loop.eq_def] at h
  dsimp only at h
  split at h
  · obtain ⟨d, read, h⟩ := bindOk h
    rw [dropRead (vecIndex read), List.find?_cons]
    obtain ⟨equal, compared, h⟩ := bindOk h
    rw [bytesValue] at compared
    have eq : decide (d.field.val = key.val) = equal := by
      simpa [alloc.vec.Vec.deref, Slice.from_val] using Result.ok_injective compared
    rw [eq]
    cases equal with
    | true => exact Result.ok_injective h
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h
      obtain ⟨next, advance, h⟩ := bindOk h
      rw [← increment advance]
      exact digestLoop next h
  · rename_i done
    have alldone : digests.val.length ≤ i.val := by scalar_tac
    rw [List.drop_eq_nil_of_le alldone]
    exact Result.ok_injective h
termination_by digests.val.length - i.val
decreasing_by
  have : i.val < digests.val.length := (List.getElem?_eq_some_iff.mp (vecIndex read)).choose
  have := increment advance
  omega

private theorem digestRead {source : Source} {field : SourceField} {value : Option Digest}
    (h : layout.digest_slot source.digests field.name.deref = .ok value) :
    digestOf source field = value := by
  cases hd : source.digests with
  | none => simpa [digestOf, hd] using Result.ok_injective (by simpa [layout.digest_slot, hd] using h)
  | some digests =>
    have found := digestLoop 0#usize (by simpa only [layout.digest_slot, hd] using h)
    simpa [digestOf, hd, alloc.vec.Vec.deref, Slice.from_val] using found

private theorem loweringSlot {source : Source} {field : SourceField} {slot : layout.Lowering}
    (h : layout.matches_lowering source field slot (digestOf source field) = .ok true) :
    LoweringSlot source field slot := by
  unfold LoweringSlot
  unfold layout.matches_lowering at h
  cases d : digestOf source field <;> cases slot <;> simp only [d] at h
  all_goals try solve | simp at h
  · split at h
    · simp at h
    rename_i visible
    accepted_guard h as src
    exact ⟨by simpa using visible, authoredId src, storageId h⟩
  · split at h
    · rename_i virtualSlot
      exact ⟨virtualSlot, storageId h⟩
    · simp at h
  · split at h
    · rename_i virtualSlot
      accepted_guard h as src
      accepted_guard h as storage
      exact ⟨virtualSlot, authoredId src, storageId storage, namedVec h⟩
    · simp at h

private theorem authoredSlot {source : Source} {field : SourceField} {slot : layout.SourceSchemaField}
    (h : layout.authored_field source field slot (digestOf source field) = .ok true) :
    AuthoredSlot source field slot := by
  unfold layout.authored_field at h
  accepted_guard h as identity
  refine ⟨authoredId identity, ?_⟩
  cases hd : digestOf source field with
  | none => exact sourceTypeEq (by simpa only [hd] using h)
  | some d =>
    simp only [hd] at h
    accepted_guard h as authored
    cases ht : slot.ty.dim <;> simp only [ht, bind_ok, Bool.false_eq_true, ite_false, ite_true] at h
    · exact ⟨namedVec authored, rfl, by
        cases hp : slot.ty.actor_state <;> simp_all [core.option.Option.is_none]⟩
    · simp at h
    · simp at h

private theorem authoredNext {source : Source} {field : SourceField}
    {fields : Slice layout.SourceSchemaField} {i next : Usize}
    (h : layout.next_authored source field fields i (digestOf source field) = .ok (some next)) :
    if hasAuthoredSlot source field then
      next.val = i.val + 1 ∧ ∃ a, fields.val[i.val]? = some a ∧ AuthoredSlot source field a
    else next = i := by
  by_cases needed : hasAuthoredSlot source field = true
  · rw [ite_eq_left needed]
    have nv (hd : digestOf source field = none) : field.virtual_slot = false := by
      simpa [hasAuthoredSlot, hd] using needed
    cases hd : digestOf source field <;>
      simp only [layout.next_authored, hd, core.option.Option.is_none, Option.isNone,
        Bool.false_eq_true, ite_false, ite_true] at h
    all_goals try simp only [nv hd, Bool.false_eq_true, ite_false] at h
    all_goals
      split at h
      · obtain ⟨a, read, h⟩ := bindOk h
        accepted_guard h as checked
        obtain ⟨j, advance, result⟩ := bindOk h
        obtain rfl := Option.some.inj (Result.ok_injective result)
        exact ⟨increment advance, a, sliceIndex read, authoredSlot (by rwa [hd])⟩
      · simp at h
  · rw [ite_eq_right needed]
    cases hd : digestOf source field with
    | none =>
      have virtualSlot : field.virtual_slot = true := by simpa [hasAuthoredSlot, hd] using needed
      have result : Result.ok (some i) = Result.ok (some next) := by
        simpa only [layout.next_authored, hd, core.option.Option.is_none, Option.isNone, virtualSlot, ite_true] using h
      exact (Option.some.inj (Result.ok_injective result)).symm
    | some d => simp [hasAuthoredSlot, hd] at needed

private theorem coverCons {e : α} {xs : List α} {ys : List β} {p : α → β → Prop} {i : Nat}
    (head : ∃ a, ys[i]? = some a ∧ p e a)
    (tail : Covers xs ys (i + 1) p) : Covers (e :: xs) ys i p := by
  intro k bound
  cases k with
  | zero =>
    obtain ⟨a, read, checked⟩ := head
    exact ⟨e, a, rfl, by simpa using read, checked⟩
  | succ k =>
    obtain ⟨e', a, re, ra, checked⟩ := tail k (by simp at bound; omega)
    exact ⟨e', a, re, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using ra, checked⟩

private theorem sourceFieldsLoop (source : Source) (mapping : Slice layout.Lowering)
    (fields : Slice layout.SourceSchemaField) (i cursor : Usize)
    (h : layout.matches_source_fields_loop source mapping fields i cursor = .ok true) :
    Covers (source.fields.val.drop i.val) mapping.val i.val (LoweringSlot source) ∧
    let authored := (source.fields.val.drop i.val).filter (hasAuthoredSlot source)
    fields.val.length = cursor.val + authored.length ∧
      Covers authored fields.val cursor.val (AuthoredSlot source) := by
  rw [layout.matches_source_fields_loop.eq_def] at h
  dsimp only at h
  split at h
  · obtain ⟨slot, readSlot, h⟩ := bindOk h
    obtain ⟨result, checked, h⟩ := bindOk h
    cases result with
    | none => simp at h
    | some cursor' =>
      obtain ⟨next, advance, h⟩ := bindOk h
      unfold layout.match_source_slot at checked
      obtain ⟨field, fieldRead, checked⟩ := bindOk checked
      obtain ⟨digest, digestAt, checked⟩ := bindOk checked
      have digestEq := digestRead digestAt
      subst digest
      accepted_guard checked as loweredField
      have tail := sourceFieldsLoop source mapping fields next cursor' h
      have nextIndex := increment advance
      rw [nextIndex] at tail
      rw [dropRead (vecIndex fieldRead)]
      refine ⟨coverCons ⟨slot, sliceIndex readSlot, loweringSlot loweredField⟩ tail.1, ?_⟩
      have consumed := authoredNext checked
      by_cases needed : hasAuthoredSlot source field = true
      · rw [ite_eq_left needed] at consumed
        simp only [List.filter_cons, needed, ite_true]
        refine ⟨?_, coverCons consumed.2 ?_⟩
        · have len := tail.2.1
          rw [consumed.1] at len
          simp only [List.length_cons]
          omega
        · have covered := tail.2.2
          rwa [consumed.1] at covered
      · rw [ite_eq_right needed] at consumed
        subst cursor'
        simpa only [List.filter_cons, needed, Bool.false_eq_true, ite_false] using tail.2
  · rename_i done
    have past : source.fields.val.length ≤ i.val := by scalar_tac
    rw [List.drop_eq_nil_of_le past]
    have atEnd : cursor = fields.len := by simpa using h
    refine ⟨?_, ?_, ?_⟩
    · intro k impossible
      simp at impossible
    · simpa using congrArg UScalar.val atEnd.symm
    · intro k impossible
      simp at impossible
termination_by source.fields.val.length - i.val
decreasing_by
  have : i.val < source.fields.val.length := (List.getElem?_eq_some_iff.mp (vecIndex fieldRead)).choose
  have := increment advance
  omega

private theorem virtualLoop {fields : Slice SourceField} {found : Bool} (i : Usize)
    (h : layout.contains_virtual_loop fields i = .ok found) :
    found = true ↔ ∃ f ∈ fields.val.drop i.val, f.virtual_slot = true := by
  rw [layout.contains_virtual_loop.eq_def] at h
  dsimp only at h
  split at h
  · obtain ⟨f, read, h⟩ := bindOk h
    rw [dropRead (sliceIndex read)]
    split at h
    · rename_i virtualSlot
      rw [← Result.ok_injective h]
      exact ⟨fun _ => ⟨f, by simp, virtualSlot⟩, fun _ => rfl⟩
    · rename_i visible
      obtain ⟨next, advance, h⟩ := bindOk h
      have tail := virtualLoop next h
      rw [increment advance] at tail
      rw [tail]
      simp [visible]
  · rename_i done
    have past : fields.val.length ≤ i.val := by scalar_tac
    rw [List.drop_eq_nil_of_le past, ← Result.ok_injective h]
    simp
termination_by fields.val.length - i.val
decreasing_by
  have inside := inside (sliceIndex read)
  have := increment advance
  omega

private theorem authoredLayout {source : Source} {plan : layout.SourceLayout}
    (h : layout.matches_source source plan = .ok true) : AuthoredLayout source plan := by
  have branch : ∃ mapping,
      (match plan.source_relation with
      | .Identity m => m = mapping ∧ source.digests = none ∧
          ∀ f ∈ source.fields.val, f.virtual_slot = false
      | .Expanded m => m = mapping ∧ source.digests.isSome = true
      | .Abstract m => m = mapping ∧ source.digests = none ∧
          ∃ f ∈ source.fields.val, f.virtual_slot = true) ∧
      mapping.len = source.fields.len ∧
      layout.matches_source_fields source mapping.deref plan.source_fields.deref = .ok true := by
    unfold layout.matches_source at h
    cases rel : plan.source_relation with
    | Identity mapping =>
      simp only [rel] at h
      split at h
      · rename_i none
        obtain ⟨virt, read, h⟩ := bindOk h
        cases virt <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
        · split at h
          · rename_i size
            have noDigest : source.digests = Option.none := by
              cases hd : source.digests <;> simp_all [core.option.Option.is_none]
            have noVirtual : ∀ f ∈ source.fields.val, f.virtual_slot = false := by
              have iff := virtualLoop 0#usize read
              simpa [alloc.vec.Vec.deref, Slice.from_val] using iff
            exact ⟨mapping, ⟨rfl, noDigest, noVirtual⟩, size, h⟩
          · simp at h
        · simp at h
      · simp at h
    | Expanded mapping =>
      simp only [rel] at h
      split at h
      · rename_i some
        split at h
        · rename_i size
          exact ⟨mapping, ⟨rfl, by simpa [core.option.Option.is_some] using some⟩, size, h⟩
        · simp at h
      · simp at h
    | Abstract mapping =>
      simp only [rel] at h
      split at h
      · rename_i none
        accepted_guard h as virtualSlot
        split at h
        · rename_i size
          have noDigest : source.digests = Option.none := by
            cases hd : source.digests <;> simp_all [core.option.Option.is_none]
          have hasVirtual := (virtualLoop 0#usize virtualSlot).mp rfl
          refine ⟨mapping, ⟨rfl, noDigest, ?_⟩, size, h⟩
          simpa [alloc.vec.Vec.deref, Slice.from_val] using hasVirtual
        · simp at h
      · simp at h
  obtain ⟨mapping, kind, size, h⟩ := branch
  have slots := sourceFieldsLoop source mapping.deref plan.source_fields.deref 0#usize 0#usize h
  refine ⟨mapping, kind, by simpa using congrArg UScalar.val size, ?_⟩
  simpa [alloc.vec.Vec.deref, Slice.from_val] using slots

private theorem layoutVerified {source : Source} {plan : layout.SourceLayout}
    {headFields : Slice Generated} (h : layout.matches source plan headFields = .ok true) :
    LayoutVerified source headFields.val plan := by
  unfold layout.matches at h
  accepted_guard h as actor
  accepted_guard h as state
  accepted_guard h as storage
  accepted_guard h as binding
  split at h
  · simp at h
  rename_i storageSize
  split at h
  · simp at h
  rename_i mapSize
  accepted_guard h as generated
  accepted_guard h as stored
  have storageCount : source.fields.val.length = plan.storage_fields.val.length := by
    simpa using storageSize
  have mapCount : source.fields.val.length = plan.storage_map.val.length := by simpa using mapSize
  exact ⟨actorId actor, namedVec state, namedVec storage, namedVec binding,
    layoutGenerated generated, storageCount.symm, mapCount.symm,
    (layoutStorage stored).1, (layoutStorage stored).2, authoredLayout h⟩

private theorem contractChecked {source : Source} {plan : layout.SourceLayout}
    {physical : Slice PhysicalField} {contract : Contract}
    (h : check.shell.check source plan physical contract = .ok (.Ok ())) :
    ∃ headFields,
      generated_fields source = .ok (some headFields) ∧
      ContractVerified source headFields.val physical contract ∧
      LayoutVerified source headFields.val plan := by
  unfold check.shell.check at h
  accepted_guard h as nameCheck
  accepted_guard h as pragmaCheck
  obtain ⟨result, generated, h⟩ := bindOk h
  cases result with
  | none => simp at h
  | some headFields =>
    obtain ⟨count, added, h⟩ := bindOk h
    split at h
    · simp at h
    rename_i physicalSize
    split at h
    · simp at h
    rename_i paramSize
    split at h
    · simp at h
    rename_i fieldSize
    accepted_guard h as layoutCheck
    obtain ⟨r, prefixCheck, h⟩ := bindOk h
    cases r with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok u =>
      cases u
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      have len : physical.val.length = count.val := by simpa using physicalSize
      refine ⟨headFields, generated, ⟨(namedVec nameCheck).symm, pragma pragmaCheck,
        len.trans (sumVal added), ?_, ?_, ?_, storageSlots h⟩, ?_⟩
      · exact (by simpa using paramSize : contract.params.val.length = count.val).trans len.symm
      · exact (by simpa using fieldSize : contract.fields.val.length = count.val).trans len.symm
      · simpa [alloc.vec.Vec.deref, Slice.from_val] using generatedSlots prefixCheck
      · simpa [alloc.vec.Vec.deref, Slice.from_val] using layoutVerified layoutCheck


/-! The artifact schema uses resolved source types. The runtime fields
follow the same physical types and order as the retained contract. -/

private theorem wire {ty : SourceType} {sil : SilType} {actual : Option WireType}
    (lo : lower ty = .ok sil) (h : matches_wire_type actual sil = .ok true) : Wire ty actual := by
  cases actual with
  | none => simp [matches_wire_type] at h
  | some actual =>
    unfold matches_wire_type at h
    obtain ⟨⟨dim, flag⟩, read, h⟩ := bindOk h
    have repr : dim = sil.inner ∧
        (flag = true ↔ sil.builtin = true ∧ sil.base.val = bytes "byte" ∧ sil.inner ≠ .Scalar) := by
      simp only [lift, bind_ok, bytesValue, alloc.vec.Vec.deref, Slice.from_val, decide_eq_true_eq] at read
      by_cases builtin : sil.builtin = true
      · by_cases byte : sil.base.val = bytes "byte"
        · have byteLit : sil.base.val = [98#u8, 121#u8, 116#u8, 101#u8] := byte
          simp only [builtin, byteLit, ite_true] at read
          cases inner : sil.inner <;> simp [inner] at read
          all_goals simp [builtin, byte, ← read.1, ← read.2]
        · have neq : sil.base.val ≠ [98#u8, 121#u8, 116#u8, 101#u8] := byte
          simp [builtin, neq] at read
          exact ⟨read.1.symm, by simp [byte, ← read.2]⟩
      · simp [builtin] at read
        exact ⟨read.1.symm, by simp [builtin, ← read.2]⟩
    rw [repr.1] at h
    change (if actual.packed_bytes = flag then same_type actual.ty sil else .ok false) = .ok true at h
    split at h
    · rename_i eq
      have identical : actual.ty = sil := silTypeEq h
      exact ⟨actual, rfl, identical.symm ▸ lowered lo, by simpa only [identical, eq] using repr.2⟩
    · simp at h

private theorem annotation {actual : Option SourceType} {ty : SourceType} {required : Bool}
    (h : matches_annotation actual ty required = .ok true) :
    if required then actual = some ty else actual = none := by
  cases required <;> cases actual <;> simp [matches_annotation] at h ⊢
  exact sourceTypeEq h

private theorem schemaSlot {source : SourceField} {actual : SchemaField}
    (h : matches_schema_field source actual = .ok true) : SchemaSlot source actual := by
  unfold matches_schema_field at h
  obtain ⟨sil, loweredType, h⟩ := bindOk h
  have required :
      (if decide (addressType source.resolved_ty) then Result.ok true
       else actor_handle source.resolved_ty) =
      .ok (decide (addressType source.resolved_ty ∨ handleType source.resolved_ty)) := by
    by_cases addr : addressType source.resolved_ty <;> simp [addr, handleValue]
  rw [addressValue, bind_ok, required, bind_ok] at h
  accepted_guard h as fieldName
  accepted_guard h as typed
  split at h
  · rename_i virtualSlot
    refine ⟨namedVec fieldName, wire loweredType typed, virtualSlot, ?_⟩
    have noted := annotation h
    by_cases need : addressType source.resolved_ty ∨ handleType source.resolved_ty <;>
      simpa [need] using noted
  · simp at h

private theorem schema {source : Slice SourceField} {actual : Slice SchemaField}
    (h : matches_schema source actual = .ok true) :
    actual.val.length = source.val.length ∧ Covers source.val actual.val 0 SchemaSlot := by
  dsimp only [matches_schema] at h
  split at h
  · simp at h
  rename_i size
  have length : source.val.length = actual.val.length := by simpa using size
  refine ⟨length.symm, coverLoop _ _ true _ ?_ h⟩
  intro i hi step
  rw [matches_schema_loop.eq_def, ite_eq_left (show i < source.len from hi)] at step
  obtain ⟨e, re, step⟩ := bindOk step
  obtain ⟨a, ra, step⟩ := bindOk step
  accepted_guard step as checked
  obtain ⟨next, advance, rest⟩ := bindOk step
  exact ⟨⟨e, a, sliceIndex re, by simpa using sliceIndex ra, schemaSlot checked⟩,
    next, increment advance, rest⟩

private theorem alignedMap {expected : List α} {actual : List β} {f : α → β}
    (len : actual.length = expected.length)
    (h : Covers expected actual 0 (fun e a => a = f e)) : actual = expected.map f := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < expected.length
  · obtain ⟨e, a, re, ra, eq⟩ := h i hi
    simp [List.getElem?_map, re, show actual[i]? = some a by simpa using ra, eq]
  · rw [List.getElem?_map, List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    rfl

private theorem artifactDigests {actual : Slice (alloc.vec.Vec U8 × alloc.vec.Vec U8)}
    {expected : Slice Digest} (h : matches_digests actual expected = .ok true) :
    actual.val = expected.val.map (fun d => (d.field, d.state)) := by
  dsimp only [matches_digests] at h
  split at h
  · simp at h
  rename_i size
  refine alignedMap (by simpa using size) (coverLoop _ _ true _ ?_ h)
  intro i hi step
  rw [matches_digests_loop.eq_def, ite_eq_left (show i < expected.len from hi)] at step
  obtain ⟨⟨a, s⟩, ra, step⟩ := bindOk step
  obtain ⟨e, re, step⟩ := bindOk step
  accepted_guard step as field
  accepted_guard step as state
  obtain ⟨next, advance, rest⟩ := bindOk step
  refine ⟨⟨e, (a, s), sliceIndex re, by simpa using sliceIndex ra, ?_⟩, next, increment advance, rest⟩
  rw [namedVec field, namedVec state]

private theorem expansion {source : Source} {actual : Option Expansion}
    (h : matches_expansion source actual = .ok true) :
    ExpansionVerified source actual := by
  cases hd : source.digests with
  | none =>
    cases actual with
    | none => simp [ExpansionVerified, hd]
    | some a =>
      simp [matches_expansion, hd, core.option.Option.is_none] at h
  | some digests =>
    cases actual with
    | none => simp [matches_expansion, hd] at h
    | some a =>
      simp only [matches_expansion, hd] at h
      accepted_guard h as base
      unfold ExpansionVerified
      rw [hd]
      exact ⟨namedVec base, by simpa [alloc.vec.Vec.deref, Slice.from_val] using artifactDigests h⟩

private theorem runtimePrefix {headFields : Slice Generated} {fields : Slice ArtifactField}
    (h : matches_runtime_prefix fields headFields = .ok true) :
    Covers headFields.val fields.val 0 (fun e a => a.name = e.name ∧
      ∃ ty, byteField e.len ty ∧ Wire ty a.ty) := by
  refine coverLoop _ _ true _ ?_ h
  intro i hi step
  rw [matches_runtime_prefix_loop.eq_def, ite_eq_left (show i < headFields.len from hi)] at step
  obtain ⟨e, re, step⟩ := bindOk step
  obtain ⟨a, ra, step⟩ := bindOk step
  accepted_guard step as field
  obtain ⟨ty, bytesTy, step⟩ := bindOk step
  obtain ⟨sil, loweredType, step⟩ := bindOk step
  accepted_guard step as checked
  obtain ⟨next, advance, rest⟩ := bindOk step
  exact ⟨⟨e, a, sliceIndex re, by simpa using sliceIndex ra, namedVec field, ty,
    byteType bytesTy, wire loweredType checked⟩, next, increment advance, rest⟩

private theorem runtimeStorage {source : Slice SourceField} {fields : Slice ArtifactField}
    {offset : Usize} (h : matches_runtime_storage source fields offset = .ok true) :
    Covers source.val fields.val offset.val (fun e a => a.name = e.name ∧ Wire e.ty a.ty) := by
  refine coverLoop _ _ true _ ?_ h
  intro i hi step
  rw [matches_runtime_storage_loop.eq_def, ite_eq_left (show i < source.len from hi)] at step
  obtain ⟨whereAt, added, step⟩ := bindOk step
  obtain ⟨a, ra, step⟩ := bindOk step
  obtain ⟨e, re, step⟩ := bindOk step
  accepted_guard step as field
  obtain ⟨sil, loweredType, step⟩ := bindOk step
  accepted_guard step as checked
  obtain ⟨next, advance, rest⟩ := bindOk step
  exact ⟨⟨e, a, sliceIndex re, sumVal added ▸ sliceIndex ra, namedVec field, wire loweredType checked⟩,
    next, increment advance, rest⟩

private theorem runtimeFields {source : Source} {headFields : Slice Generated} {fields : Slice ArtifactField}
    (h : matches_runtime_fields source fields headFields = .ok true) :
    fields.val.length = headFields.val.length + source.fields.val.length ∧
    Covers headFields.val fields.val 0 (fun e a => a.name = e.name ∧
      ∃ ty, byteField e.len ty ∧ Wire ty a.ty) ∧
    Covers source.fields.val fields.val headFields.val.length
      (fun e a => a.name = e.name ∧ Wire e.ty a.ty) := by
  unfold matches_runtime_fields at h
  obtain ⟨count, added, h⟩ := bindOk h
  split at h
  · rename_i len
    accepted_guard h as headChecked
    exact ⟨(congrArg UScalar.val len).trans (sumVal added), runtimePrefix headChecked,
      by simpa [alloc.vec.Vec.deref, Slice.from_val] using runtimeStorage h⟩
  · simp at h

private theorem sameNames {left right : Slice (alloc.vec.Vec U8)}
    (h : same_names left right = .ok true) : left.val = right.val := by
  dsimp only [same_names] at h
  split at h
  · simp at h
  rename_i size
  have mapped : left.val = right.val.map id := by
    refine alignedMap (by simpa using size) (coverLoop _ _ true _ ?_ h)
    intro i hi step
    rw [same_names_loop.eq_def, ite_eq_left (show i < left.len from by scalar_tac)] at step
    obtain ⟨a, ra, step⟩ := bindOk step
    obtain ⟨e, re, step⟩ := bindOk step
    accepted_guard step as key
    obtain ⟨next, advance, rest⟩ := bindOk step
    exact ⟨⟨e, a, sliceIndex re, by simpa using sliceIndex ra, namedVec key⟩,
      next, increment advance, rest⟩
  simpa using mapped

private theorem runtimeIdentity {source : Source} {actual : RuntimeRole} {role : Role}
    (h : same_role source actual role = .ok true) : RuntimeIdentity source role actual := by
  cases actual <;> cases role <;> simp only [same_role, RuntimeIdentity] at *
  all_goals try solve | simp at h
  · exact namedVec h
  · obtain ⟨family, read, h⟩ := bindOk h
    refine ⟨family, vecIndex read, ?_⟩
    apply vecEq
    simpa [alloc.vec.Vec.deref, Slice.from_val] using sameNames h
  · exact namedVec h

private theorem roleFields {source : Source} {headFields : Slice Generated} {fields : Slice RuntimeSlot}
    (h : matches_role_fields source fields headFields = .ok true) :
    fields.val.length = headFields.val.length ∧ Covers headFields.val fields.val 0
      (fun e a => a.name = e.name ∧ RuntimeIdentity source e.role a.role) := by
  dsimp only [matches_role_fields] at h
  split at h
  · simp at h
  rename_i size
  refine ⟨by simpa using size, coverLoop _ _ true _ ?_ h⟩
  intro i hi step
  rw [matches_role_fields_loop.eq_def, ite_eq_left (show i < headFields.len from hi)] at step
  obtain ⟨e, re, step⟩ := bindOk step
  obtain ⟨a, ra, step⟩ := bindOk step
  accepted_guard step as field
  accepted_guard step as identity
  obtain ⟨next, advance, rest⟩ := bindOk step
  exact ⟨⟨e, a, sliceIndex re, by simpa using sliceIndex ra, namedVec field, runtimeIdentity identity⟩,
    next, increment advance, rest⟩

private theorem runtimePlan {source : Source} {headFields : Slice Generated} {plan : Option RuntimePlan}
    (h : matches_roles source plan headFields = .ok true) :
    RuntimePlanVerified source headFields.val plan := by
  unfold RuntimePlanVerified
  unfold matches_roles at h
  cases plan with
  | none => exact (emptyValue h).mp rfl
  | some p =>
    obtain ⟨empty, tested, h⟩ := bindOk h
    cases empty <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
    · accepted_guard h as src
      exact ⟨fun empty => Bool.noConfusion ((emptyValue tested).mpr empty), namedVec src,
        by simpa [alloc.vec.Vec.deref, Slice.from_val] using roleFields h⟩
    · simp at h

private theorem artifactHandle {source : Source} {headFields : Slice Generated} {handle : Handle}
    (h : matches_handle source handle headFields = .ok true) :
    handle.actor = source.actor ∧ handle.contract = source.actor ∧ handle.state = source.storage ∧
      handle.context_fields.val = headFields.val.map Generated.name := by
  unfold matches_handle at h
  accepted_guard h as actor
  accepted_guard h as contract
  accepted_guard h as state
  split at h
  · simp at h
  rename_i size
  refine ⟨namedVec actor, namedVec contract, namedVec state,
    alignedMap (by simpa using size) (coverLoop _ _ true _ ?_ h)⟩
  intro i hi step
  rw [matches_handle_loop.eq_def, ite_eq_left (show i < headFields.len from hi)] at step
  obtain ⟨a, ra, step⟩ := bindOk step
  obtain ⟨e, re, step⟩ := bindOk step
  accepted_guard step as key
  obtain ⟨next, advance, rest⟩ := bindOk step
  exact ⟨⟨e, a, sliceIndex re, by simpa using vecIndex ra, namedVec key⟩,
    next, increment advance, rest⟩

private theorem artifactChecked {source : Source} {artifact : Artifact}
    (h : check_artifact source artifact = .ok (.Ok ())) :
    ∃ headFields,
      generated_fields source = .ok (some headFields) ∧ ArtifactVerified source headFields.val artifact := by
  unfold check_artifact at h
  accepted_guard h as state
  accepted_guard h as contract
  accepted_guard h as schemaCheck
  accepted_guard h as storageCheck
  accepted_guard h as expansionCheck
  obtain ⟨result, generated, h⟩ := bindOk h
  cases result with
  | none => simp at h
  | some headFields =>
    simp only [lift, bind_ok] at h
    accepted_guard h as src
    accepted_guard h as fields
    accepted_guard h as roles
    obtain ⟨schemaSize, schemaFields⟩ := schema schemaCheck
    obtain ⟨storageSize, storageFields⟩ := schema storageCheck
    obtain ⟨runtimeSize, runtimeHead, runtimeTail⟩ := runtimeFields fields
    accepted_guard h as handleCheck
    obtain ⟨handleActor, handleContract, handleState, handleFields⟩ := artifactHandle handleCheck
    have sourceName : artifact.runtime_source.val = bytes "State" := by
      convert bytesEq src using 1 <;> (first | rfl | simp [alloc.vec.Vec.deref, Slice.from_val])
    refine ⟨headFields, generated, ⟨namedVec state, namedVec contract,
      ?_, ?_, ?_, ?_, expansion expansionCheck, sourceName, ?_, ?_, ?_, ?_,
      handleActor, handleContract, handleState, ?_⟩⟩
    · simpa [alloc.vec.Vec.deref, Slice.from_val] using schemaSize
    · simpa [alloc.vec.Vec.deref, Slice.from_val] using storageSize
    · simpa [alloc.vec.Vec.deref, Slice.from_val] using schemaFields
    · simpa [alloc.vec.Vec.deref, Slice.from_val] using storageFields
    · simpa [alloc.vec.Vec.deref, Slice.from_val] using runtimeSize
    · simpa [alloc.vec.Vec.deref, Slice.from_val] using runtimeHead
    · simpa [alloc.vec.Vec.deref, Slice.from_val] using runtimeTail
    · simpa [alloc.vec.Vec.deref, Slice.from_val] using runtimePlan roles
    · simpa [alloc.vec.Vec.deref, Slice.from_val] using handleFields

/-! The generated prefix depends only on the source route cut.
These lemmas interpret the extracted searches and append loops as ordinary
list operations, including the first matching family and member order. -/

private theorem byteComparison {a : alloc.vec.Vec U8} {b : Slice U8} {value : Bool}
    (h : same_bytes a.deref b = .ok value) : decide (a.val = b.val) = value := by
  rw [bytesValue] at h
  simpa [alloc.vec.Vec.deref, Slice.from_val] using Result.ok_injective h

private theorem scanAny (xs : Slice α) (p : α → Bool) (test : α → Result Bool)
    (loop : Usize → Result Bool)
    (compared : ∀ x b, test x = .ok b → p x = b)
    (unroll : ∀ i, loop i =
      if i < xs.len then do
        let x ← Slice.index_usize xs i
        let b ← test x
        if b then .ok true else
          let next ← i + 1#usize
          loop next
      else .ok false)
    (i : Usize) (value : Bool) (h : loop i = .ok value) :
    (xs.val.drop i.val).any p = value := by
  rw [unroll] at h
  split at h
  · obtain ⟨x, rx, h⟩ := bindOk h
    obtain ⟨b, rb, h⟩ := bindOk h
    rw [dropRead (sliceIndex rx), List.any_cons, compared x b rb]
    cases b with
    | true => exact Result.ok_injective h
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h
      obtain ⟨next, inc, h⟩ := bindOk h
      rw [Bool.false_or, ← increment inc]
      exact scanAny xs p test loop compared unroll next value h
  · rename_i past
    rw [List.drop_eq_nil_of_le (show xs.val.length ≤ i.val from by scalar_tac)]
    exact Result.ok_injective h
termination_by xs.val.length - i.val
decreasing_by
  have bound := inside (sliceIndex rx)
  have advance := increment inc
  omega

private theorem actorInValue {members : Slice Actor} {key : Slice U8} {value : Bool}
    (h : contains_actor members key = .ok value) :
    actorIn members.val key.val = value := by
  unfold actorIn
  exact scanAny members _ (fun a => same_bytes a.name.deref key)
    (contains_actor_loop members key) (fun _ _ => byteComparison)
    (fun i => by rw [contains_actor_loop.eq_def]) 0#usize value h

private theorem tableInValue {table : Slice (alloc.vec.Vec U8)} {key : Slice U8} {value : Bool}
    (h : contains_name table key = .ok value) :
    table.val.any (fun a => decide (a.val = key.val)) = value := by
  exact scanAny table _ (fun a => same_bytes a.deref key)
    (contains_name_loop table key) (fun _ _ => byteComparison)
    (fun i => by rw [contains_name_loop.eq_def]) 0#usize value h

private theorem scanFirst (xs : Slice α) (p : α → Bool) (test : α → Result Bool)
    (loop : Usize → Result (Option Usize))
    (compared : ∀ x b, test x = .ok b → p x = b)
    (unroll : ∀ i, loop i =
      if i < xs.len then do
        let x ← Slice.index_usize xs i
        let b ← test x
        if b then .ok (some i) else
          let next ← i + 1#usize
          loop next
      else .ok none)
    (i : Usize) (value : Option Usize) (h : loop i = .ok value) :
    ((xs.val.drop i.val).findIdx? p).map (fun j => i.val + j) = value.map UScalar.val := by
  rw [unroll] at h
  split at h
  · obtain ⟨x, rx, h⟩ := bindOk h
    obtain ⟨b, rb, h⟩ := bindOk h
    rw [dropRead (sliceIndex rx), List.findIdx?_cons, compared x b rb]
    cases b with
    | true =>
      rw [← Result.ok_injective h]
      simp
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h
      obtain ⟨next, advance, h⟩ := bindOk h
      have rest := scanFirst xs p test loop compared unroll next value h
      rw [increment advance] at rest
      simpa [Option.map_map, Function.comp_def, Nat.add_assoc, Nat.add_comm 1] using rest
  · rename_i past
    rw [List.drop_eq_nil_of_le (show xs.val.length ≤ i.val from by scalar_tac), ← Result.ok_injective h]
    rfl
termination_by xs.val.length - i.val
decreasing_by
  have bound := inside (sliceIndex rx)
  have inc := increment advance
  omega

private theorem ownerSearch {source : Source} {owner : Option Usize}
    (h : own_family source.families.deref source.actor.deref = .ok owner) :
    ownerIndex source = owner.map UScalar.val := by
  have found := scanFirst source.families.deref
    (fun f => actorIn f.members.val source.actor.val)
    (fun f => contains_actor f.members.deref source.actor.deref)
    (own_family_loop source.families.deref source.actor.deref)
    (fun _ _ read => by simpa [alloc.vec.Vec.deref, Slice.from_val] using actorInValue read)
    (fun i => by rw [own_family_loop.eq_def]) 0#usize owner h
  simpa [ownerIndex, alloc.vec.Vec.deref, Slice.from_val] using found

private theorem familySearch {families : alloc.vec.Vec Family} {key : alloc.vec.Vec U8}
    {found : Option Usize} (h : by_family families.deref key.deref = .ok found) :
    familyIndex families.val key.val = found.map UScalar.val := by
  have same := scanFirst families.deref (fun f => decide (f.id.val = key.val))
    (fun f => same_bytes f.id.deref key.deref) (by_family_loop families.deref key.deref)
    (fun _ _ read => by simpa [alloc.vec.Vec.deref, Slice.from_val] using byteComparison read)
    (fun i => by rw [by_family_loop.eq_def]) 0#usize found h
  simpa [familyIndex, alloc.vec.Vec.deref, Slice.from_val] using same

private theorem generatedName {stem suffix : Slice U8} {out : alloc.vec.Vec U8}
    (h : ast.generated stem suffix = .ok out) :
    out.val = bytes "gen__" ++ stem.val ++ suffix.val := by
  simp only [ast.generated, lift, bind_ok] at h
  obtain ⟨p, read, h⟩ := bindOk h
  obtain ⟨mid, appendStem, appendSuffix⟩ := bindOk h
  rw [appended appendSuffix, appended appendStem, copied read]
  rfl

private theorem templateShape {actor : Actor} {g : Generated} (h : template actor = .ok g) :
    routingField g = templateField actor := by
  simp only [template, lift, bind_ok] at h
  obtain ⟨key, keyRead, h⟩ := bindOk h
  obtain ⟨generatedKey, computed, h⟩ := bindOk h
  cases Result.ok_injective h
  have keyEq : key.val = actor.name.val := by
    simpa [alloc.vec.Vec.deref, Slice.from_val] using copied keyRead
  change RoutingField.mk (.template key.val) generatedKey.val 32 = _
  rw [keyEq, generatedName computed]
  simp only [alloc.vec.Vec.deref, Slice.from_val]
  rfl

private theorem appendGenerated {fields next : alloc.vec.Vec Generated} {entry : Option Generated}
    (h : (match entry with | none => Result.ok fields | some g => fields.push g) = .ok next) :
    next.val.map routingField = fields.val.map routingField ++ (entry.map routingField).toList := by
  cases entry with
  | none => cases Result.ok_injective h; simp
  | some g => simp [pushed h]

private theorem templatePushed {actor : Actor} {fields next : alloc.vec.Vec Generated}
    (h : Aeneas.Std.bind (template actor) (fields.push ·) = .ok next) :
    next.val.map routingField = fields.val.map routingField ++ [templateField actor] := by
  obtain ⟨g, formed, pushedField⟩ := bindOk h
  rw [pushed pushedField, List.map_append]
  simp [templateShape formed]

private theorem directLoop {source : Source} (owner : Option Usize) (i : Usize)
    {fields out : alloc.vec.Vec Generated}
    (h : direct_templates_loop source owner fields i = .ok out) :
    out.val.map routingField = fields.val.map routingField ++
      (source.leaves.val.drop i.val).filterMap (directTemplate source (owner.map UScalar.val)) := by
  rw [direct_templates_loop.eq_def] at h
  dsimp only at h
  split at h
  · obtain ⟨leaf, read, h⟩ := bindOk h
    obtain ⟨⟨owner', acc⟩, updated, h⟩ := bindOk h
    obtain ⟨next, advance, h⟩ := bindOk h
    have added : owner' = owner ∧ acc.val.map routingField = fields.val.map routingField ++
        (directTemplate source (owner.map UScalar.val) leaf).toList := by
      cases leaf with
      | Family id =>
        cases Result.ok_injective updated
        simp [directTemplate]
      | Actor actor =>
        obtain ⟨⟨a, member⟩, readMember, updated⟩ := bindOk updated
        obtain ⟨vec, appendedSlot, updated⟩ := bindOk updated
        cases Result.ok_injective updated
        have belongs : a = actor ∧
            (match (owner.map UScalar.val).bind (fun ix => source.families.val[ix]?) with
              | none => false
              | some f => actorIn f.members.val actor.name.val) = member := by
          cases owner with
          | none =>
            obtain ⟨ha, hb⟩ := Prod.mk.inj (Result.ok_injective readMember)
            exact ⟨ha.symm, hb⟩
          | some ix =>
            obtain ⟨family, readFamily, readMember⟩ := bindOk readMember
            obtain ⟨isMember, checked, readMember⟩ := bindOk readMember
            obtain ⟨ha, hb⟩ := Prod.mk.inj (Result.ok_injective readMember)
            refine ⟨ha.symm, ?_⟩
            simp only [Option.map_some, Option.bind_some, vecIndex readFamily, ← hb]
            simpa [alloc.vec.Vec.deref, Slice.from_val] using actorInValue checked
        have shapes : (directTemplate source (owner.map UScalar.val) (.Actor actor)).toList =
            if member then [] else [templateField actor] := by
          simp only [directTemplate]
          cases hf : (owner.map UScalar.val).bind (fun ix => source.families.val[ix]?) with
          | none => simp [hf, ← belongs.2]
          | some family =>
            rw [hf] at belongs
            change (if actorIn family.members.val actor.name.val then none else some (templateField actor)).toList = _
            rw [show actorIn family.members.val actor.name.val = member from belongs.2]
            cases member <;> rfl
        refine ⟨rfl, ?_⟩
        rw [shapes]
        cases member
        · simp only [Bool.false_eq_true, ite_false] at appendedSlot ⊢
          exact templatePushed (by simpa only [belongs.1] using appendedSlot)
        · simp only [ite_true] at appendedSlot ⊢
          cases Result.ok_injective appendedSlot
          simp
    obtain ⟨sameOwner, added⟩ := added
    subst owner'
    have rest := directLoop owner next h
    rw [increment advance, added, List.append_assoc] at rest
    rw [dropRead (vecIndex read), List.filterMap_cons]
    cases checked : directTemplate source (owner.map UScalar.val) leaf <;>
      simpa [checked] using rest
  · rename_i past
    rw [List.drop_eq_nil_of_le (show source.leaves.val.length ≤ i.val from by scalar_tac)]
    cases Result.ok_injective h
    simp
termination_by source.leaves.val.length - i.val
decreasing_by
  have bound := (List.getElem?_eq_some_iff.mp (vecIndex read)).choose
  have inc := increment advance
  omega

private theorem familyTemplateShape {family : Family} {i : Usize} {result : Option Generated}
    (h : family_template family i = .ok result) :
    ∃ actor, family.members.val[i.val]? = some actor ∧
      result.map routingField = familyTemplate family actor := by
  unfold family_template at h
  obtain ⟨actor, read, h⟩ := bindOk h
  obtain ⟨member, tested, h⟩ := bindOk h
  have membership := tableInValue tested
  simp only [alloc.vec.Vec.deref, Slice.from_val] at membership
  refine ⟨actor, vecIndex read, ?_⟩
  unfold familyTemplate
  rw [membership]
  cases member with
  | true =>
    cases Result.ok_injective h
    rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h ⊢
    obtain ⟨g, created, h⟩ := bindOk h
    cases Result.ok_injective h
    simp [templateShape created]

private theorem familyLoop {family : Family} (i : Usize) {fields out : alloc.vec.Vec Generated}
    (h : add_family_templates_loop family fields i = .ok out) :
    out.val.map routingField = fields.val.map routingField ++
      (family.members.val.drop i.val).filterMap (familyTemplate family) := by
  rw [add_family_templates_loop.eq_def] at h
  dsimp only at h
  split at h
  · obtain ⟨entry, checked, h⟩ := bindOk h
    obtain ⟨acc, grown, h⟩ := bindOk h
    obtain ⟨next, advance, h⟩ := bindOk h
    obtain ⟨actor, read, shape⟩ := familyTemplateShape checked
    have rest := familyLoop next h
    rw [increment advance, appendGenerated grown, shape, List.append_assoc] at rest
    rw [dropRead read, List.filterMap_cons]
    cases chosen : familyTemplate family actor <;> simpa [chosen] using rest
  · rename_i past
    rw [List.drop_eq_nil_of_le (show family.members.val.length ≤ i.val from by scalar_tac)]
    cases Result.ok_injective h
    simp
termination_by family.members.val.length - i.val
decreasing_by
  have bound := (List.getElem?_eq_some_iff.mp read).choose
  have inc := increment advance
  omega


private theorem digestShape {source : Source} {owner : Option Usize} {i : Usize}
    {result : Option Generated}
    (h : digest_field source owner i = .ok (.Ok result)) :
    ∃ leaf, source.leaves.val[i.val]? = some leaf ∧
      result.map routingField = digestField source (owner.map UScalar.val) leaf ∧
      ∀ id, leaf = .Family id → (familyIndex source.families.val id.val).isSome = true := by
  unfold digest_field at h
  obtain ⟨leaf, read, h⟩ := bindOk h
  cases leaf with
  | Actor actor =>
    have empty := core.result.Result.Ok.inj (Result.ok_injective h)
    exact ⟨.Actor actor, vecIndex read, empty ▸ rfl, fun _ eq => Leaf.noConfusion eq⟩
  | Family id =>
    obtain ⟨target, lookup, h⟩ := bindOk h
    have searched := familySearch lookup
    cases target with
    | none => simp at h
    | some ix =>
      have located : familyIndex source.families.val id.val = some ix.val := searched
      obtain ⟨own, compared, h⟩ := bindOk h
      have inOwn : (owner.map UScalar.val = some ix.val) ↔ own = true := by
        cases owner with
        | none =>
          have eq : own = false := (Result.ok_injective compared).symm
          simp [eq]
        | some atOwner =>
          by_cases eq : atOwner = ix
          · subst atOwner
            have yes : own = true := (Result.ok_injective (by simpa using compared)).symm
            simp [yes]
          · have no : own = false := (Result.ok_injective (by simpa [eq] using compared)).symm
            have neq : atOwner.val ≠ ix.val := fun key => eq (UScalar.eq_of_val_eq key)
            simp [no, neq]
      refine ⟨.Family id, vecIndex read, ?_, ?_⟩
      · simp only [digestField, located, inOwn]
        cases own with
        | true =>
          have empty : none = result := core.result.Result.Ok.inj (Result.ok_injective h)
          rw [← empty]
          rfl
        | false =>
          simp only [Bool.false_eq_true, ite_false, lift, bind_ok] at h ⊢
          obtain ⟨key, readId, h⟩ := bindOk h
          obtain ⟨family, rf, h⟩ := bindOk h
          obtain ⟨gen, named, h⟩ := bindOk h
          have same := core.result.Result.Ok.inj (Result.ok_injective h)
          rw [← same, vecIndex rf]
          have keyEq : key.val = id.val := by
            simpa [alloc.vec.Vec.deref, Slice.from_val] using copied readId
          simp only [Option.map_some, routingField, keyEq, generatedName named,
            alloc.vec.Vec.deref, Slice.from_val]
          rfl
      · intro query eq
        cases Leaf.Family.inj eq
        simp [located]

private theorem digestsLoop {source : Source} (owner : Option Usize) (i : Usize)
    {fields out : alloc.vec.Vec Generated}
    (h : add_digests_loop source owner fields i = .ok (some out)) :
    out.val.map routingField = fields.val.map routingField ++
      (source.leaves.val.drop i.val).filterMap (digestField source (owner.map UScalar.val)) ∧
    ∀ id, Leaf.Family id ∈ source.leaves.val.drop i.val →
      (familyIndex source.families.val id.val).isSome = true := by
  rw [add_digests_loop.eq_def] at h
  dsimp only at h
  split at h
  · obtain ⟨checked, hChecked, h⟩ := bindOk h
    cases checked with
    | Err err => simp at h
    | Ok entry =>
      obtain ⟨acc, added, h⟩ := bindOk h
      obtain ⟨next, advance, h⟩ := bindOk h
      obtain ⟨leaf, read, shape, valid⟩ := digestShape hChecked
      obtain ⟨rest, allRest⟩ := digestsLoop owner next h
      rw [increment advance, appendGenerated added, shape, List.append_assoc] at rest
      rw [increment advance] at allRest
      rw [dropRead read]
      constructor
      · rw [List.filterMap_cons]
        cases chosen : digestField source (owner.map UScalar.val) leaf <;> simpa [chosen] using rest
      · intro id belongs
        rcases List.mem_cons.mp belongs with first | after
        · exact valid id first.symm
        · exact allRest id after
  · rename_i past
    rw [List.drop_eq_nil_of_le (show source.leaves.val.length ≤ i.val from by scalar_tac)]
    cases Option.some.inj (Result.ok_injective h)
    simp
termination_by source.leaves.val.length - i.val
decreasing_by
  have bound := (List.getElem?_eq_some_iff.mp read).choose
  have inc := increment advance
  omega

/-- The common prefix covers the four source-derived groups in order,
including an owner's route table with 32 bytes per listed actor. -/
theorem generated_prefix {source : Source} {headFields : alloc.vec.Vec Generated}
    (h : generated_fields source = .ok (some headFields)) : RoutingPrefix source headFields.val := by
  unfold generated_fields at h
  obtain ⟨owner, found, h⟩ := bindOk h
  obtain ⟨direct, directRead, h⟩ := bindOk h
  obtain ⟨result, digestRead, h⟩ := bindOk h
  cases result with
  | none => simp at h
  | some fields =>
    have ownerEq := ownerSearch found
    have directEq := directLoop owner 0#usize directRead
    obtain ⟨digestEq, allFamilies⟩ := digestsLoop owner 0#usize digestRead
    simp at directEq digestEq allFamilies
    refine ⟨allFamilies, ?_⟩
    dsimp only
    rw [ownerEq]
    cases owner with
    | none =>
      cases Option.some.inj (Result.ok_injective h)
      simpa [ownFields, directEq] using digestEq
    | some ix =>
      obtain ⟨family, familyRead, h⟩ := bindOk h
      cases hm : family.table.len.checked_mul 32#usize with
      | none => simp [lift, hm] at h
      | some len =>
        simp only [lift, bind_ok, hm] at h
        obtain ⟨locals, formed, h⟩ := bindOk h
        obtain ⟨key, named, h⟩ := bindOk h
        obtain ⟨out, appendedTable, h⟩ := bindOk h
        cases Option.some.inj (Result.ok_injective h)
        have locs := familyLoop 0#usize formed
        have product := Usize.checked_mul_bv_spec family.table.len 32#usize
        rw [hm] at product
        have width : len.val = family.table.val.length * 32 := by simpa using product.2.1
        have shape : routingField { role := .Table ix, «name» := key, len := len } =
            ⟨.table ix.val, routeName family.stem.val "_routes", family.table.val.length * 32⟩ := by
          unfold routingField
          rw [width, generatedName named]
          simp only [alloc.vec.Vec.deref, Slice.from_val]
          rfl
        rw [pushed appendedTable, List.map_append, List.map_singleton, shape, locs, digestEq, directEq]
        simp [ownFields, vecIndex familyRead, List.append_assoc]

/-- Success of the retained-Sil checker covers every constructor parameter
and data member and identifies the nominal-to-physical field projections. -/
theorem contract_sound {source : Source} {plan : layout.SourceLayout}
    {physical : Slice PhysicalField} {contract : Contract}
    (h : check.shell.check source plan physical contract = .ok (.Ok ())) :
    ∃ headFields : List Generated, RoutingPrefix source headFields ∧
      ContractVerified source headFields physical contract ∧ LayoutVerified source headFields plan := by
  obtain ⟨fields, built, retained, layout⟩ := contractChecked h
  exact ⟨fields.val, generated_prefix built, retained, layout⟩

/-- Artifact success gives exact ordered nominal and runtime schemas,
route roles, expansion pairs, and the actor handle's context fields. -/
theorem artifact_sound {source : Source} {artifact : Artifact}
    (h : check_artifact source artifact = .ok (.Ok ())) :
    ∃ headFields : List Generated, RoutingPrefix source headFields ∧
      ArtifactVerified source headFields artifact := by
  obtain ⟨fields, built, portable⟩ := artifactChecked h
  exact ⟨fields.val, generated_prefix built, portable⟩

/-- Both successful roots establish one source-derived routing prefix.
The remaining fields are covered in resolved storage order. -/
theorem sound {source : Source} {plan : layout.SourceLayout}
    {physical : Slice PhysicalField} {contract : Contract} {artifact : Artifact}
    (checkedContract : check.shell.check source plan physical contract = .ok (.Ok ()))
    (checkedArtifact : check_artifact source artifact = .ok (.Ok ())) :
    ∃ headFields : List Generated,
      RoutingPrefix source headFields ∧
      ContractVerified source headFields physical contract ∧
      LayoutVerified source headFields plan ∧
      ArtifactVerified source headFields artifact := by
  obtain ⟨headFields, contractPrefix, retained, layout⟩ := contractChecked checkedContract
  obtain ⟨other, artifactPrefix, portable⟩ := artifactChecked checkedArtifact
  have same := Option.some.inj (Result.ok_injective (contractPrefix.symm.trans artifactPrefix))
  exact ⟨headFields.val, generated_prefix contractPrefix, retained, layout, same.symm ▸ portable⟩

private theorem loweredUnique {source : SourceType} {a b : SilType}
    (la : Lowered source a) (lb : Lowered source b) : a = b := by
  classical
  by_cases special : handleType source ∨ addressType source
  · simp only [Lowered, special, ite_true] at la lb
    obtain ⟨baseA, builtinA, innerA, outerA⟩ := la
    obtain ⟨baseB, builtinB, innerB, outerB⟩ := lb
    have base := vecEq (baseA.trans baseB.symm)
    cases a
    cases b
    simp_all
  · simp only [Lowered, special, ite_false] at la lb
    obtain ⟨baseA, builtinA, innerA, outerA⟩ := la
    obtain ⟨baseB, builtinB, innerB, outerB⟩ := lb
    have builtin : a.builtin = b.builtin := by
      have iff := builtinA.trans builtinB.symm
      cases ha : a.builtin <;> cases hb : b.builtin <;> simp_all
    cases a
    cases b
    simp_all

private theorem runtimeAgrees {contract : Contract} {i : Nat} {generated : Bool}
    {ty : SourceType} {field : ArtifactField} (constructor : ConstructorSlot contract i generated field.name.val ty)
    (runtime : Wire ty field.ty) : RuntimeFieldAgreement contract i field := by
  obtain ⟨param, member, sil, _, paramRead, memberRead, lo, paramTy, memberTy, named, _⟩ :=
    constructor
  obtain ⟨wire, wireRead, loweredWire, _⟩ := runtime
  have same := loweredUnique lo loweredWire
  exact ⟨param, member, wire, paramRead, memberRead, wireRead, same ▸ paramTy, same ▸ memberTy, vecEq named⟩

/-- A resolved storage slot has the physical ID named by its projection,
the stored type and width, and the same retained and artifact runtime type. -/
theorem storage_agrees {source : Source} {headFields : List Generated}
    {physical : Slice PhysicalField} {contract : Contract} {plan : layout.SourceLayout}
    {artifact : Artifact} {i : Nat} (bound : i < source.fields.val.length)
    (retained : ContractVerified source headFields physical contract)
    (layout : LayoutVerified source headFields plan)
    (portable : ArtifactVerified source headFields artifact) :
    ∃ p stored projection runtime,
      physical.val[headFields.length + i]? = some p ∧
      plan.storage_fields.val[i]? = some stored ∧ plan.storage_map.val[i]? = some projection ∧
      artifact.runtime_fields.val[headFields.length + i]? = some runtime ∧
      p.id = projection.physical ∧ p.id = .Storage stored.id ∧ p.ty = stored.ty ∧
      p.packed_len = stored.packed_len ∧ p.name = runtime.name ∧
      RuntimeFieldAgreement contract (headFields.length + i) runtime := by
  obtain ⟨expected, p, re, rp, pId, physId, physicalId, shape, constructor⟩ := retained.storage i bound
  obtain ⟨_, _, _, _, _, _, _, storedSlots, projectedSlots, _⟩ := layout
  obtain ⟨storedExpected, stored, rse, rStored, storedId, storedTy, storedLen⟩ := storedSlots i bound
  obtain ⟨projectionExpected, projection, rpe, rProjection, _, projectionId, projected, projectedId⟩ :=
    projectedSlots i bound
  obtain ⟨runtimeExpected, runtime, rre, rRuntime, runtimeKey, runtimeTy⟩ := portable.runtimeStorage i bound
  have sameStored := Option.some.inj (re.symm.trans rse)
  have sameProjection := Option.some.inj (re.symm.trans rpe)
  have sameRuntime := Option.some.inj (re.symm.trans rre)
  subst storedExpected projectionExpected runtimeExpected
  have sameId (a b : layout.StorageFieldId)
      (left : StorageIdentity source expected a) (right : StorageIdentity source expected b) : a = b := by
    have state := left.1.trans right.1.symm
    have field := left.2.trans right.2.symm
    cases a
    cases b
    simp_all
  refine ⟨p, stored, projection, runtime, rp, by simpa using rStored, by simpa using rProjection,
    rRuntime, ?_, ?_, shape.2.1.trans storedTy.symm, shape.2.2.1.trans storedLen.symm,
    shape.1.trans runtimeKey.symm, ?_⟩
  · rw [physId, projected, sameId pId projectionId physicalId projectedId]
  · rw [physId, sameId pId stored.id physicalId storedId]
  · exact runtimeAgrees (runtimeKey.symm ▸ constructor) runtimeTy

/-- A generated runtime slot agrees with its physical and retained slot,
including the fixed byte-array type dictated by its role's packed width. -/
theorem generated_agrees {source : Source} {headFields : List Generated}
    {physical : Slice PhysicalField} {contract : Contract} {artifact : Artifact} {i : Nat}
    (bound : i < headFields.length) (retained : ContractVerified source headFields physical contract)
    (portable : ArtifactVerified source headFields artifact) :
    ∃ p runtime, physical.val[i]? = some p ∧ artifact.runtime_fields.val[i]? = some runtime ∧
      p.name = runtime.name ∧ RuntimeFieldAgreement contract i runtime := by
  obtain ⟨expected, p, re, rp, _, _, _, ty, shape, ctor⟩ := retained.generated i bound
  obtain ⟨runtimeExpected, runtime, re', rr, key, runtimeSourceType, byteTy, wireTy⟩ :=
    portable.runtimeGenerated i bound
  have same := Option.some.inj (re.symm.trans re')
  subst runtimeExpected
  have tyEq := byteFieldUnique byteTy ty
  exact ⟨p, runtime, rp, by simpa using rr, shape.1.trans key.symm,
    runtimeAgrees (key.symm ▸ ctor) (tyEq ▸ wireTy)⟩

end Shell
