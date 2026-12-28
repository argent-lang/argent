import WireSpec
import ReaderProof

/-! Soundness of the extracted dispatch codec readers. The scan invariants
preserve coverage by position, and the codec derivations preserve the exact
statements, operands and offsets exposed by the readers. -/

open Aeneas Aeneas.Std Aeneas.Std.WP Validator ReaderProof
open Validator.check.codec

namespace Wire

private theorem post {m : Result α} {x : α} {P : α → Prop}
    (h : m = .ok x) (spec : m ⦃ y => P y ⦄) : P x := by
  simpa [h, spec_ok] using spec

private theorem addVal {x y z : Usize} (h : x + y = Result.ok z) :
    z.val = x.val + y.val := by
  change UScalar.add x y = .ok z at h
  rw [UScalar.add] at h
  have valid := UScalar.tryMk_eq .Usize (x.val + y.val)
  rw [h] at valid
  exact valid.1

private theorem subVal {x y z : Usize} (h : x - y = Result.ok z) :
    z.val = x.val - y.val ∧ y.val ≤ x.val := by
  by_cases bound : y.val ≤ x.val
  · exact post (m := x - y) (x := z)
      (P := fun (r : Usize) => r.val = x.val - y.val ∧ y.val ≤ x.val) h (Usize.sub_spec bound)
  · change UScalar.sub x y = .ok z at h
    simp [UScalar.sub, show x.val < y.val by omega] at h

private theorem advance {i j : Usize} (h : i + 1#usize = Result.ok j) : j.val = i.val + 1 :=
  addVal h

private theorem byteNe (lhs rhs : Slice U8) (b : Bool)
    (h : core.cmp.impls.PartialEqShared.ne
      (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) lhs rhs = .ok b) :
    b = false ↔ lhs = rhs := by
  change (do
    let eq ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 lhs rhs
    Result.ok (!eq)) = .ok b at h
  obtain ⟨eq, comp, neg⟩ := bindOk h
  have rel := post comp (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 lhs rhs
    (fun _ _ => by simp [spec_ok]))
  cases b <;> cases eq <;> simp_all

private theorem vecIndex {α : Type*} {vec : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) vec i = .ok x) :
    vec.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize] at h
  split at h <;> simp_all

private theorem vecFull {α : Type*} (vec : alloc.vec.Vec α) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice α) vec () = .ok vec.deref := by
  simp [alloc.vec.Vec.index, alloc.vec.Vec.deref]
  apply Slice.ext
  simp [alloc.vec.Vec.val]

private theorem argList {args : Slice E} {x y z : E}
    (sz : args.len = 3#usize)
    (hx : Slice.index_usize args 0#usize = .ok x)
    (hy : Slice.index_usize args 1#usize = .ok y)
    (hz : Slice.index_usize args 2#usize = .ok z) :
    args.val = [x, y, z] := by
  have len : args.val.length = 3 := congrArg UScalar.val sz
  have h0 := sliceIndex hx
  have h1 := sliceIndex hy
  have h2 := sliceIndex hz
  generalize args.val = xs at len h0 h1 h2 ⊢
  change xs[0]? = some x at h0
  change xs[1]? = some y at h1
  change xs[2]? = some z at h2
  cases xs with
  | nil => simp at len
  | cons u xs =>
    cases xs with
    | nil => simp at len
    | cons v xs =>
      cases xs with
      | nil => simp at len
      | cons w xs =>
        simp_all

section Nodes

variable {A S E : Type*} (view : ast.Sil A S E) (a : A)

private theorem namedSound {expr : E} {id : Slice U8}
    (h : ast.named view a expr id = .ok true) : view.expr a expr = .ok (.Ident id) := by
  unfold ast.named at h
  obtain ⟨node, read, h⟩ := bindOk h
  cases node <;> dsimp at h <;> try (have bad := Result.ok_injective h; contradiction)
  rename_i actual
  obtain ⟨b, compared, h⟩ := bindOk h
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h <;> try (have bad := Result.ok_injective h; contradiction)
  rwa [byteEq actual id compared] at read

private theorem intSound {expr : E} {expected : Usize}
    (h : check.codec.int view a expr expected = .ok true) :
    ∃ n, view.expr a expr = .ok (.Int n) ∧ n.val = expected.val := by
  unfold check.codec.int at h
  simp only [lift, bind_ok] at h
  split at h <;> try (have bad := Result.ok_injective h; contradiction)
  rename_i bound
  obtain ⟨node, read, h⟩ := bindOk h
  cases node <;> dsimp at h <;> try (have bad := Result.ok_injective h; contradiction)
  rename_i n
  split at h <;> try (have bad := Result.ok_injective h; contradiction)
  rename_i eq
  have fit : (expected.val : Int) ≤ IScalar.max .I64 := by
    change expected.val ≤ (IScalar.hcast .Usize core.num.I64.MAX).val at bound
    have maxBound : (IScalar.hcast .Usize core.num.I64.MAX).val ≤ 9223372036854775807 := by
      rw [IScalar.hcast_val_eq, Int.toNat_emod (by decide) (by positivity)]
      exact Nat.mod_le _ _
    rw [IScalar.max_IScalarTy_I64_eq, I64.max_eq]
    omega
  have cast := (spec_ok _).mp (UScalar.hcast_inBounds_spec .I64 expected fit)
  exact ⟨n, read, eq.symm ▸ cast⟩

private theorem sliceSound {expr : E} {buffer : Slice U8} {lo hi : Usize}
    (h : check.codec.slice view a expr buffer lo hi = .ok true) :
    ByteSlice view a expr buffer lo hi := by
  unfold check.codec.slice at h
  obtain ⟨node, read, h⟩ := bindOk h
  cases node <;> dsimp at h <;> try (have bad := Result.ok_injective h; contradiction)
  rename_i source first last
  obtain ⟨b, hn, h⟩ := bindOk h
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h <;> try (have bad := Result.ok_injective h; contradiction)
  obtain ⟨b, hl, h⟩ := bindOk h
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h <;> try (have bad := Result.ok_injective h; contradiction)
  obtain ⟨l, rl, vl⟩ := intSound view a hl
  obtain ⟨r, rr, vr⟩ := intSound view a h
  exact ⟨source, first, last, l, r, read, namedSound view a hn, rl, rr, vl, vr⟩

private theorem frameReadSound {expr : E} {stop : Usize}
    (h : frame_read view a expr stop = .ok true) : FrameRead view a expr stop := by
  unfold frame_read at h
  obtain ⟨node, read, h⟩ := bindOk h
  cases node <;> dsimp at h <;> try (have bad := Result.ok_injective h; contradiction)
  rename_i op args
  simp only [lift, bind_ok] at h
  obtain ⟨same, cmp, h⟩ := bindOk h
  cases same <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h <;> try (have bad := Result.ok_injective h; contradiction)
  split at h <;> try (have bad := Result.ok_injective h; contradiction)
  rename_i sz
  obtain ⟨input, hi, h⟩ := bindOk h
  obtain ⟨b, hn, h⟩ := bindOk h
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h <;> try (have bad := Result.ok_injective h; contradiction)
  obtain ⟨lo, hl, h⟩ := bindOk h
  obtain ⟨b, hzero, h⟩ := bindOk h
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h <;> try (have bad := Result.ok_injective h; contradiction)
  obtain ⟨last, hr, h⟩ := bindOk h
  obtain ⟨l, rl, vl⟩ := intSound view a hzero
  obtain ⟨r, rr, vr⟩ := intSound view a h
  exact ⟨op, args, input, lo, last, l, r, read,
    congrArg Slice.val (byteEq _ _ cmp), argList sz hi hl hr, namedSound view a hn, rl, rr, vl, vr⟩

private theorem equalitySound {stmt : S} {left right : E}
    (h : bytes_equality view a stmt = .ok (some (left, right))) :
    ByteEquality view a stmt left right := by
  unfold bytes_equality at h
  obtain ⟨node, read, h⟩ := bindOk h
  cases node <;> dsimp at h <;> try (have bad := Result.ok_injective h; contradiction)
  rename_i test
  obtain ⟨condition, readTest, h⟩ := bindOk h
  cases condition <;> dsimp at h <;> try (have bad := Result.ok_injective h; contradiction)
  rename_i op lhs rhs
  cases op <;> dsimp at h <;> try (have bad := Result.ok_injective h; contradiction)
  simp only [lift, bind_ok] at h
  obtain ⟨l, readL, h⟩ := bindOk h
  cases l <;> dsimp at h <;> try (have bad := Result.ok_injective h; contradiction)
  obtain ⟨r, readR, h⟩ := bindOk h
  cases r <;> dsimp at h <;> try (have bad := Result.ok_injective h; contradiction)
  have eq := Result.ok_injective h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  exact ⟨test, lhs, rhs, read, readTest, readL, readR⟩

end Nodes


-- Successful branches retain their reader observations as local hypotheses.
local macro "rejectWire " h:ident : tactic =>
  `(tactic| (have mismatch := Result.ok_injective $h; contradiction))

local macro "wireBool " b:ident " in " h:ident : tactic =>
  `(tactic| cases ($b) <;> simp only [Bool.false_eq_true, ite_false, ite_true] at $h:ident <;>
    try rejectWire $h)

local macro "wireCase " x:ident " in " h:ident : tactic =>
  `(tactic| cases ($x) <;> dsimp at $h:ident <;> try rejectWire $h)

-- The mutually recursive width scan gives a structural sizing derivation
-- even for nested records. Its partial specification concerns successful runs.
private def WidthPost (schema : Schema) (limit : Usize) (result : Option Usize) : Prop :=
  ∀ n, result = some n → SchemaWidth schema n.val ∧ 0 < n.val ∧ n.val ≤ limit.val

private def FieldsPost (fields : alloc.vec.Vec check.codec.Field) (offset i : Usize)
    (result : Usize × Usize) : Prop :=
  result.2 = fields.len → ∃ n, result.1.val = offset.val + n ∧
    SchemaWidths ((fields.val.drop i.val).map check.codec.Field.schema) n

private def Accepts (m : Result α) (P : α → Prop) : Prop :=
  ∀ x, m = .ok x → P x

-- A chain with a successful supremum contains that same return, so recursive
-- proofs can reason about successes while permitting reader failures.
section
unseal Result

private theorem acceptsAdmissible (P : α → Prop) :
    Lean.Order.admissible (fun m : Result α => Accepts m P) := by
  intro chain ordered each x returned
  have member := Aeneas.Data.Coinductive.ITree.csup_ret_mem ordered returned
  exact each _ member x rfl

end

private theorem acceptsThree {α β γ R : Type*} (P : α → β → γ → R → Prop) :
    Lean.Order.admissible (fun f : α → β → γ → Result R =>
      ∀ x y z, Accepts (f x y z) (P x y z)) :=
  Lean.Order.admissible_pi_apply (fun x (f : β → γ → Result R) => ∀ y z, Accepts (f y z) (P x y z))
    (fun x => Lean.Order.admissible_pi_apply (fun y (f : γ → Result R) => ∀ z, Accepts (f z) (P x y z))
      (fun y => Lean.Order.admissible_pi_apply (fun z r => Accepts r (P x y z))
        (fun _ => acceptsAdmissible _)))

private theorem acceptsFour {α β γ δ R : Type*} (P : α → β → γ → δ → R → Prop) :
    Lean.Order.admissible (fun f : α → β → γ → δ → Result R =>
      ∀ x y z w, Accepts (f x y z w) (P x y z w)) :=
  Lean.Order.admissible_pi_apply
    (fun x (f : β → γ → δ → Result R) => ∀ y z w, Accepts (f y z w) (P x y z w))
    (fun x => acceptsThree (P x))

private theorem dropRead {α : Type*} {xs : List α} {i : Nat} {x : α}
    (read : xs[i]? = some x) : xs.drop i = x :: xs.drop (i + 1) := by
  obtain ⟨bound, eq⟩ := List.getElem?_eq_some_iff.mp read
  rw [List.drop_eq_getElem_cons bound, eq]

private theorem widthSound (schema : Schema) (limit actual : Usize)
    (accepted : width schema limit = .ok (some actual)) :
    SchemaWidth schema actual.val ∧ 0 < actual.val ∧ actual.val ≤ limit.val := by
  let postFields := fun scan : alloc.vec.Vec check.codec.Field → Usize → Usize → Usize →
      Result (Usize × Usize) => ∀ fields limit offset i,
    Accepts (scan fields limit offset i) (FieldsPost fields offset i)
  let postWidth := fun sizeOf : Schema → Usize → Result (Option Usize) => ∀ t lim,
    Accepts (sizeOf t lim) (WidthPost t lim)
  have spec : postWidth width := by
    apply width.fixpoint_induct postFields postWidth
    · exact acceptsFour (fun fields (_ : Usize) offset i => FieldsPost fields offset i)
    · exact Lean.Order.admissible_pi_apply
        (fun t (f : Usize → Result (Option Usize)) => ∀ lim, Accepts (f lim) (WidthPost t lim))
        (fun t => Lean.Order.admissible_pi_apply (fun lim r => Accepts r (WidthPost t lim))
          (fun _ => acceptsAdmissible _))
    · intro scan readSize scanSpec sizeSpec fields cap offset i
      rintro ⟨stop, j⟩ h allFields
      dsimp only at h
      have finish : (stop, j) = (offset, i) → ∃ n, stop.val = offset.val + n ∧
          SchemaWidths ((fields.val.drop i.val).map check.codec.Field.schema) n := by
        intro same
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
        rw [show j.val = fields.val.length from congrArg UScalar.val allFields,
          List.drop_length]
        exact ⟨0, by simp, .nil⟩
      split at h
      · rename_i live
        obtain ⟨field, atField, h⟩ := bindOk h
        obtain ⟨room, _, h⟩ := bindOk h
        obtain ⟨w, wRead, h⟩ := bindOk h
        cases w with
        | none =>
          have eq := (Prod.mk.inj (Result.ok_injective h)).2.trans allFields
          exact (Nat.ne_of_lt (show i.val < fields.val.length from live) (congrArg UScalar.val eq)).elim
        | some w =>
          obtain ⟨nextOffset, summed, h⟩ := bindOk h
          obtain ⟨nextI, increment, h⟩ := bindOk h
          have sized := sizeSpec field.schema room (some w) wRead w rfl
          obtain ⟨n, after, rest⟩ :=
            scanSpec fields cap nextOffset nextI (stop, j) h allFields
          have nextOffsetVal := addVal summed
          have nextIVal := advance increment
          refine ⟨w.val + n, by omega, ?_⟩
          rw [dropRead (vecIndex atField), List.map_cons, ← nextIVal]
          exact .cons sized.1 rest
      · exact finish (Result.ok_injective h).symm
    · intro scan scanSpec schema limit value h
      cases value with
      | none => intro n impossible; contradiction
      | some n =>
        intro reported same
        have eq := Option.some.inj same
        subst reported
        cases schema <;> dsimp at h
        case Struct label fields =>
          obtain ⟨⟨size, i⟩, scanned, h⟩ := bindOk h
          simp only [uncurry_apply_pair] at h
          split at h <;> try rejectWire h
          rename_i complete
          split at h <;> try rejectWire h
          rename_i pos
          split at h <;> try rejectWire h
          rename_i bound
          have same := Option.some.inj (Result.ok_injective h)
          subst n
          have endEq : i = fields.len := by scalar_tac
          obtain ⟨w, sizeEq, widths⟩ := scanSpec fields limit 0#usize 0#usize (size, i) scanned endEq
          have valEq : size.val = w := Nat.zero_add w ▸ sizeEq
          exact ⟨valEq.symm ▸ .structure fields label widths, pos, bound⟩
        all_goals
          split at h <;> try rejectWire h
          try (split at h <;> try rejectWire h)
          have same := Option.some.inj (Result.ok_injective h)
          subst n
          exact ⟨by first | exact .bool | exact .int | exact .byte | exact .fixed _, by first | assumption | decide,
            by assumption⟩
  exact spec schema limit (some actual) accepted actual rfl

private theorem argumentEndWidths (params : Slice Schema) (limit i offset stop : Usize)
    (h : argument_end_loop params limit i offset = .ok (params.len, stop)) :
    ∃ n, stop.val = offset.val + n ∧ SchemaWidths (params.val.drop i.val) n := by
  generalize steps : params.val.length - i.val = n
  induction n generalizing i offset with
  | zero =>
    rw [argument_end_loop.eq_def, ite_eq_right (show ¬ i < params.len by
      change ¬ i.val < params.val.length
      omega)] at h
    rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨0, by simpa using (congrArg (fun p : Usize × Usize => p.2.val) (Result.ok_injective h)).symm, .nil⟩
  | succ n ih =>
    have live : i.val < params.val.length := by omega
    rw [argument_end_loop.eq_def, ite_eq_left (show i < params.len from live)] at h
    obtain ⟨schema, read, h⟩ := bindOk h
    obtain ⟨remaining, _, h⟩ := bindOk h
    obtain ⟨size, readWidth, h⟩ := bindOk h
    cases size with
    | none =>
      have idx := (Prod.mk.inj (Result.ok_injective h)).1
      exact (Nat.ne_of_lt live (congrArg UScalar.val idx)).elim
    | some w =>
      obtain ⟨nextOffset, added, h⟩ := bindOk h
      obtain ⟨next, increment, h⟩ := bindOk h
      have step := advance increment
      have offsetStep := addVal added
      obtain ⟨k, stopEq, rest⟩ := ih next nextOffset h (by omega)
      rw [dropRead (sliceIndex read), ← step]
      exact ⟨w.val + k, by omega, .cons (widthSound _ _ _ readWidth).1 rest⟩

private theorem payloadSound {method : Method} {resultOffset : Usize}
    (h : result_offset method = .ok (some resultOffset)) : PayloadBoundary method resultOffset := by
  unfold result_offset at h
  split at h <;> try rejectWire h
  dsimp at h
  split at h <;> try rejectWire h
  rename_i header
  simp only [lift, bind_ok] at h
  obtain ⟨b, fitsFrame, h⟩ := bindOk h
  wireBool b in h
  obtain ⟨off, args, h⟩ := bindOk h
  wireCase off in h
  rename_i offset
  obtain ⟨remaining, subtract, h⟩ := bindOk h
  obtain ⟨size, checkedWidth, h⟩ := bindOk h
  wireCase size in h
  rename_i size
  split at h <;> try rejectWire h
  rename_i sameSize
  have same := Option.some.inj (Result.ok_injective h)
  subst resultOffset
  unfold argument_end at args
  obtain ⟨⟨i, stop⟩, scan, args⟩ := bindOk args
  change (if i = method.params.deref.len then Result.ok (some stop)
    else Result.ok none) = .ok (some offset) at args
  split at args <;> try rejectWire args
  have same := Option.some.inj (Result.ok_injective args)
  subst stop
  rename_i finished
  have complete : i = method.params.deref.len := finished
  subst i
  obtain ⟨argsWidth, offsetEq, argsLayout⟩ := argumentEndWidths _ _ _ _ _ scan
  obtain ⟨resultLayout, pos, _⟩ := widthSound _ _ _ checkedWidth
  have sub := subVal subtract
  unfold fits at fitsFrame
  split at fitsFrame <;> try rejectWire fitsFrame
  obtain ⟨room, roomSub, accepted⟩ := bindOk fitsFrame
  have roomEq := subVal roomSub
  have roomBound : method.push_header.val.length ≤ room.val := by
    have eq := Result.ok_injective accepted
    simpa only [decide_eq_true_eq, UScalar.le_equiv, Usize.ofNatCore_val_eq] using eq
  have castMax : (UScalar.cast .Usize core.num.U32.MAX).val ≤ U32.max := by
    rw [UScalar.cast_val_eq]
    have bound : core.num.U32.MAX.val ≤ U32.max := by
      simp [core.num.U32.MAX, U32.rMax, U32.max, U32.numBits, UScalarTy.numBits]
    exact (Nat.mod_le _ _).trans bound
  have sameSizeVal := congrArg UScalar.val sameSize
  have hdr : method.push_header.val.length ≤ 5 := by
    change ¬ 5 < method.push_header.val.length at header
    omega
  exact ⟨by omega, by omega, hdr, by omega, argsWidth, size.val,
    by simpa [alloc.vec.Vec.deref, Slice.from_val] using argsLayout, resultLayout, offsetEq, by omega⟩


private theorem pushedValue {α : Type*} {vec updated : alloc.vec.Vec α} {x : α}
    (h : vec.push x = .ok updated) : updated.val = vec.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · obtain rfl := Result.ok_injective h
    simp [alloc.vec.Vec.from_val]
  · simp at h

private theorem appendBytes {vec out : alloc.vec.Vec U8} {bytes : Slice U8}
    (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 vec bytes = .ok out) :
    out.val = vec.val ++ bytes.val := by
  unfold alloc.vec.Vec.extend_from_slice at h
  split at h
  · obtain ⟨copy, read, h⟩ := bindOk h
    have same := (post read (List.clone_spec (clone := core.clone.CloneU8.clone)
      (l := bytes.val) (fun _ _ => rfl))).1
    obtain rfl := Result.ok_injective h
    simp [alloc.vec.Vec.from_val, same]
  · simp at h

private def PathEnd (path : Slice U8) (stop : Nat) : Prop :=
  stop = 0 ∨ path.val[stop - 1]? = some 0#u8

private theorem delimiterScan (path : Slice U8) (endAt first : Usize)
    (h : value_loop0_loop0 path endAt = .ok first) :
    first.val ≤ endAt.val ∧ PathEnd path first.val ∧
      ∀ i, first.val ≤ i → i < endAt.val → path.val[i]? ≠ some 0#u8 := by
  generalize steps : endAt.val = n
  induction n generalizing endAt with
  | zero =>
    rw [value_loop0_loop0.eq_def, ite_eq_right (show ¬ endAt > 0#usize by
      change ¬ 0 < endAt.val
      omega)] at h
    have same := Result.ok_injective h
    subst first
    exact ⟨by omega, Or.inl steps, fun _ lo hi => by omega⟩
  | succ n ih =>
    rw [value_loop0_loop0.eq_def, ite_eq_left (show endAt > 0#usize by
      change 0 < endAt.val
      omega)] at h
    obtain ⟨prev, subtract, h⟩ := bindOk h
    obtain ⟨byte, indexed, h⟩ := bindOk h
    have step : prev.val = endAt.val - 1 := (subVal subtract).1
    split at h
    · rename_i nonzero
      have neq : byte ≠ 0#u8 := by simpa using nonzero
      obtain ⟨lo, delim, other⟩ := ih prev h (by omega)
      refine ⟨by omega, delim, ?_⟩
      intro i low hi
      by_cases atPrev : i = prev.val
      · rw [atPrev, sliceIndex indexed]
        exact fun eq => neq (Option.some.inj eq)
      · exact other i low (by omega)
    · rename_i found
      have zero : byte = 0#u8 := by scalar_tac
      have same := Result.ok_injective h
      subst first
      exact ⟨by omega, Or.inr (by rw [← step, sliceIndex indexed, zero]),
        fun _ lo hi => by omega⟩

private theorem fieldPath (path label : Slice U8) (out : alloc.vec.Vec U8)
    (h : field_path path label = .ok out) : out.deref.val = path.val ++ label.val ++ [0#u8] := by
  unfold field_path at h
  obtain ⟨base, read, h⟩ := bindOk h
  obtain ⟨ext, added, h⟩ := bindOk h
  have repr := appendBytes added
  have baseEq := post read (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 path (fun _ _ => rfl))
  have baseVal : base.val = path.val := congrArg Slice.val baseEq.symm
  simp [alloc.vec.Vec.deref, Slice.from_val, pushedValue h, repr, baseVal]

private theorem appendedPathEnd (base label : List U8) :
    (base ++ label ++ [0#u8])[(base ++ label ++ [0#u8]).length - 1]? = some 0#u8 := by
  simp

section Encode
variable {A S E : Type*} (view : ast.Sil A S E) (a : A)

private theorem accessLoop (expr : E) (root path : Slice U8) (stop : Usize)
    (bound : stop.val ≤ path.val.length) (terminated : PathEnd path stop.val)
    (h : value_loop0 view a expr root path stop = .ok true) :
    Accesses view a root (path.val.take stop.val) expr := by
  generalize steps : stop.val = n
  induction n using Nat.strong_induction_on generalizing expr stop with
  | ind n ih =>
    cases n with
    | zero =>
      rw [value_loop0.eq_def, ite_eq_right (show ¬ stop > 0#usize by
        change ¬ 0 < stop.val
        omega)] at h
      exact .root (namedSound _ _ h)
    | succ n =>
      rw [value_loop0.eq_def, ite_eq_left (show stop > 0#usize by
        change 0 < stop.val
        omega)] at h
      obtain ⟨node, read, h⟩ := bindOk h
      wireCase node in h
      rename_i parent label
      obtain ⟨beforeZero, subtract, h⟩ := bindOk h
      obtain ⟨first, delim, h⟩ := bindOk h
      obtain ⟨segment, range, h⟩ := bindOk h
      obtain ⟨b, compared, h⟩ := bindOk h
      wireBool b in h
      have step : beforeZero.val = stop.val - 1 := (subVal subtract).1
      obtain ⟨ordered, startEnd, clean⟩ := delimiterScan path beforeZero first delim
      have ancestry : Accesses view a root (path.val.take first.val) parent := by
        exact ih first.val (by omega) parent first (by omega) startEnd h rfl
      have rangeSpec := core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        { start := first, «end» := beforeZero } path ordered (by change beforeZero.val ≤ path.val.length; omega)
      have segmentVal : segment.val = path.val.slice first.val beforeZero.val := (post range rangeSpec).1
      have labelVal := congrArg Slice.val ((byteNe _ _ _ compared).mp rfl)
      have noZero : 0#u8 ∉ label.val := by
        intro inside
        rw [labelVal, segmentVal, List.slice] at inside
        obtain ⟨i, indexed⟩ := List.mem_iff_getElem?.mp inside
        have size := (List.getElem?_eq_some_iff.mp indexed).1
        rw [List.length_take] at size
        have offset : i < beforeZero.val - first.val := by omega
        rw [List.getElem?_take_of_lt offset, List.getElem?_drop] at indexed
        exact clean (first.val + i) (by omega) (by omega) indexed
      have zero : path.val[beforeZero.val]? = some 0#u8 := by
        rcases terminated with impossible | atEnd
        · omega
        · simpa only [step] using atEnd
      have prefixEq : path.val.take beforeZero.val = path.val.take first.val ++ label.val := by
        rw [labelVal, segmentVal, List.slice, ← List.drop_take]
        have firstTake : (path.val.take beforeZero.val).take first.val = path.val.take first.val := by
          simp [List.take_take, Nat.min_eq_left ordered]
        rw [← firstTake]
        exact (List.take_append_drop first.val (path.val.take beforeZero.val)).symm
      have repr : path.val.take (n + 1) = path.val.take first.val ++ label.val ++ [0#u8] := by
        have e : n = beforeZero.val := by omega
        rw [e, List.take_add_one, prefixEq, zero]
        rfl
      rw [repr]
      exact .field ancestry read noZero

private theorem accessSound (expr : E) (root path : Slice U8)
    (terminated : PathEnd path path.val.length)
    (h : check.codec.value view a expr root path = .ok true) :
    Accesses view a root path.val expr := by
  simpa only [Slice.len_val, Slice.length, List.take_length] using
    accessLoop view a expr root path path.len (Nat.le_refl _) terminated h

private theorem pathExtension (path label : Slice U8) (out : alloc.vec.Vec U8)
    (h : field_path path label = .ok out) :
    out.deref.val = path.val ++ label.val ++ [0#u8] ∧ PathEnd out.deref out.deref.val.length := by
  have flat := fieldPath path label out h
  exact ⟨flat, Or.inr (by rw [flat]; exact appendedPathEnd _ _)⟩

set_option maxHeartbeats 900000 in
private theorem encodeSound (expr : E) (schema : Schema) (root path : Slice U8)
    (terminated : PathEnd path path.val.length)
    (h : encode view a expr schema root path = .ok true) : Encoded view a root path.val expr schema := by
  let encodePost := fun (expr : E) (schema : Schema) (path : Slice U8) (b : Bool) =>
    PathEnd path path.val.length → b = true → Encoded view a root path.val expr schema
  let fieldsPost := fun (expr : E) (fields : Slice check.codec.Field) (path : Slice U8) (b : Bool) =>
    PathEnd path path.val.length → b = true →
      EncodedFields view a root path.val fields.val fields.val.length expr
  let loopPost := fun (expr : E) (fields : Slice check.codec.Field) (path : Slice U8) (n : Usize) (b : Bool) =>
    PathEnd path path.val.length → b = true →
      EncodedFields view a root path.val fields.val n.val expr
  have spec : ∀ expr schema path, Accepts (encode view a expr schema root path) (encodePost expr schema path) := by
    apply encode.fixpoint_induct view a root
      (fun f => ∀ x s p, Accepts (f x s p) (encodePost x s p))
      (fun f => ∀ x fs p, Accepts (f x fs p) (fieldsPost x fs p))
      (fun f => ∀ x fs p n, Accepts (f x fs p n) (loopPost x fs p n))
      (acceptsThree encodePost) (acceptsThree fieldsPost) (acceptsFour loopPost)
    · intro f fieldsSpec expr schema path b h endAt success
      subst b
      cases schema
      case Bool =>
        simp only [lift, bind_ok] at h
        obtain ⟨castExpr, outer, h⟩ := bindOk h
        wireCase castExpr in h
        obtain ⟨operand, inner, h⟩ := bindOk h
        wireCase operand in h
        exact .bool outer inner (accessSound _ _ _ _ _ endAt h)
      case Int =>
        simp only [lift, bind_ok] at h
        obtain ⟨operand, castRead, h⟩ := bindOk h
        wireCase operand in h
        exact .int castRead (accessSound _ _ _ _ _ endAt h)
      case Byte =>
        simp only [lift, bind_ok] at h
        obtain ⟨operand, castRead, h⟩ := bindOk h
        wireCase operand in h
        exact .byte castRead (accessSound _ _ _ _ _ endAt h)
      case FixedBytes size =>
        simp only [lift, bind_ok] at h
        obtain ⟨operand, castRead, h⟩ := bindOk h
        wireCase operand in h
        exact .fixed castRead (accessSound _ _ _ _ _ endAt h)
      case Struct label fields =>
        have packed := fieldsSpec expr fields.deref path true h endAt rfl
        exact .structure (by simpa [alloc.vec.Vec.deref, Slice.from_val] using packed)
    · intro f loopSpec expr fields path b h endAt success
      exact loopSpec expr fields path fields.len b h endAt success
    · intro enc loop valueSpec loopSpec expr fields path count b h endAt success
      subst b
      dsimp only at h
      split at h
      · rename_i many
        obtain ⟨node, exprRead, h⟩ := bindOk h
        wireCase node in h
        rename_i op left right
        wireCase op in h
        obtain ⟨prev, subtract, h⟩ := bindOk h
        obtain ⟨field, read, h⟩ := bindOk h
        obtain ⟨child, childRead, h⟩ := bindOk h
        obtain ⟨b, encoded, h⟩ := bindOk h
        wireBool b in h
        obtain ⟨flat, childEnd⟩ := pathExtension path field.name.deref child childRead
        have lens : child.deref.val = path.val ++ field.name.val ++ [0#u8] := by
          simpa [alloc.vec.Vec.deref, Slice.from_val] using flat
        have suffix := valueSpec right field.schema child.deref true encoded childEnd rfl
        have prefixCode := loopSpec left fields path prev true h endAt rfl
        have next : count.val = prev.val + 1 := by
          have eq := subVal subtract
          have one : (1#usize).val = 1 := rfl
          omega
        rw [next]
        exact .next (sliceIndex read) prefixCode exprRead (lens ▸ suffix)
      · split at h <;> try rejectWire h
        rename_i one
        obtain ⟨field, read, h⟩ := bindOk h
        obtain ⟨child, childRead, h⟩ := bindOk h
        obtain ⟨flat, childEnd⟩ := pathExtension path field.name.deref child childRead
        have lens : child.deref.val = path.val ++ field.name.val ++ [0#u8] := by
          simpa [alloc.vec.Vec.deref, Slice.from_val] using flat
        have full := valueSpec expr field.schema child.deref true h childEnd rfl
        have len : count.val = 1 := by simpa using one
        rw [len]
        exact .first (sliceIndex read) (lens ▸ full)
  exact spec expr schema path true h terminated rfl

private theorem encodeRoot (expr : E) (schema : Schema) (root : Slice U8)
    (h : encode view a expr schema root (Array.to_slice (Aeneas.Std.Array.empty U8)) = .ok true) :
    Encoded view a root [] expr schema :=
  encodeSound view a expr schema root _ (Or.inl rfl) h

set_option maxHeartbeats 900000 in
private theorem widthGuardSound (body : Slice S) (root path : Slice U8) (schema : Schema)
    (start stop : Usize) (terminated : PathEnd path path.val.length)
    (h : width_guards view a body start schema root path = .ok (some stop)) :
    GuardedWidth view a body root path.val schema start stop := by
  let fieldsPost := fun (fields : alloc.vec.Vec check.codec.Field) (path : Slice U8)
      (start i : Usize) (r : Option Usize) =>
    PathEnd path path.val.length → ∀ stop, r = some stop →
      GuardedFields view a body root path.val (fields.val.drop i.val) start stop
  let guardPost := fun (start : Usize) (schema : Schema) (path : Slice U8) (r : Option Usize) =>
    PathEnd path path.val.length → ∀ stop, r = some stop →
      GuardedWidth view a body root path.val schema start stop
  have sound : ∀ i s p, Accepts (width_guards view a body i s root p) (guardPost i s p) := by
    apply width_guards.fixpoint_induct view a body root
      (fun f => ∀ fs p start i, Accepts (f fs p start i) (fieldsPost fs p start i))
      (fun f => ∀ start s p, Accepts (f start s p) (guardPost start s p))
      (acceptsFour fieldsPost) (acceptsThree guardPost)
    · intro scan checkOne scanSpec oneSpec fields path start i result h endAt stop someResult
      subst result
      dsimp only at h
      split at h
      · obtain ⟨field, readField, h⟩ := bindOk h
        obtain ⟨child, childRead, h⟩ := bindOk h
        obtain ⟨mid, readGuard, h⟩ := bindOk h
        wireCase mid in h
        rename_i mid
        obtain ⟨k, increment, h⟩ := bindOk h
        obtain ⟨flat, childEnd⟩ := pathExtension path field.name.deref child childRead
        have lens : child.deref.val = path.val ++ field.name.val ++ [0#u8] := by
          simpa [alloc.vec.Vec.deref, Slice.from_val] using flat
        have guarded := oneSpec start field.schema child.deref (some mid) readGuard childEnd mid rfl
        have rest := scanSpec fields path mid k (some stop) h endAt stop rfl
        rw [dropRead (vecIndex readField), ← advance increment]
        exact .cons (lens ▸ guarded) rest
      · rename_i done
        have eq := Option.some.inj (Result.ok_injective h)
        subst stop
        rw [List.drop_eq_nil_of_le (Nat.le_of_not_gt done)]
        exact .nil
    · intro scan scanSpec start schema path result h endAt stop someResult
      subst result
      cases schema
      case Bool =>
        have eq := Option.some.inj (Result.ok_injective h)
        subst stop
        exact .bool
      case Int =>
        have eq := Option.some.inj (Result.ok_injective h)
        subst stop
        exact .int
      case Struct label fields =>
        exact .structure (scanSpec fields path start 0#usize (some stop) h endAt stop rfl)
      all_goals
        dsimp only at h
        split at h <;> try rejectWire h
        obtain ⟨stmt, readStmt, h⟩ := bindOk h
        obtain ⟨node, readNode, h⟩ := bindOk h
        wireCase node in h
        rename_i test
        obtain ⟨testNode, readTest, h⟩ := bindOk h
        wireCase testNode in h
        rename_i op lhs rhs
        wireCase op in h
        obtain ⟨lengthNode, readLength, h⟩ := bindOk h
        wireCase lengthNode in h
        rename_i castExpr
        simp only [lift, bind_ok] at h
        obtain ⟨operand, castRead, h⟩ := bindOk h
        wireCase operand in h
        rename_i operand
        obtain ⟨b, pathRead, h⟩ := bindOk h
        wireBool b in h
        obtain ⟨b, literal, h⟩ := bindOk h
        wireBool b in h
        obtain ⟨next, increment, h⟩ := bindOk h
        have eq := Option.some.inj (Result.ok_injective h)
        subst stop
        obtain ⟨n, readWidth, widthVal⟩ := intSound _ _ literal
        have accessed := accessSound view a operand root path endAt pathRead
        first
        | exact .byte (sliceIndex readStmt)
            ⟨test, lhs, rhs, castExpr, operand, n, readNode, readTest, readLength, castRead,
              accessed, readWidth, widthVal⟩ (advance increment)
        | exact .fixed (sliceIndex readStmt)
            ⟨test, lhs, rhs, castExpr, operand, n, readNode, readTest, readLength, castRead,
              accessed, readWidth, widthVal⟩ (advance increment)
  exact sound start schema path (some stop) h terminated stop rfl

private theorem widthGuardRoot (body : Slice S) (root : Slice U8) (schema : Schema)
    (start stop : Usize)
    (h : width_guards view a body start schema root (Array.to_slice (Aeneas.Std.Array.empty U8)) =
      .ok (some stop)) :
    GuardedWidth view a body root [] schema start stop :=
  widthGuardSound view a body root _ schema start stop (Or.inl rfl) h

private theorem argumentGuardsScan (body : Slice S) (params : Slice Schema) (i start stop : Usize)
    (h : argument_guards_loop view a body params start i = .ok (stop, params.len)) :
    GuardedArguments view a body i.val (params.val.drop i.val) start stop := by
  generalize count : params.val.length - i.val = n
  induction n generalizing i start with
  | zero =>
    rw [argument_guards_loop.eq_def, ite_eq_right (show ¬ i < params.len by
      change ¬ i.val < params.val.length
      omega)] at h
    have eq := (Prod.mk.inj (Result.ok_injective h)).1
    subst stop
    rw [List.drop_eq_nil_of_le (by omega)]
    exact .nil
  | succ n ih =>
    have live : i.val < params.val.length := by omega
    rw [argument_guards_loop.eq_def, ite_eq_left (show i < params.len from live)] at h
    obtain ⟨root, argRead, h⟩ := bindOk h
    obtain ⟨schema, read, h⟩ := bindOk h
    simp only [lift, bind_ok] at h
    obtain ⟨mid, checked, h⟩ := bindOk h
    cases mid with
    | none =>
      have eq := (Prod.mk.inj (Result.ok_injective h)).2
      exact (Nat.ne_of_lt live (congrArg UScalar.val eq)).elim
    | some mid =>
      obtain ⟨next, increment, h⟩ := bindOk h
      have step := advance increment
      have rest := ih next mid h (by omega)
      rw [dropRead (sliceIndex read)]
      exact .cons i argRead (widthGuardRoot _ _ _ _ _ _ _ checked) (step ▸ rest)

private theorem argumentGuardsSound (body : Slice S) (params : Slice Schema) (start stop : Usize)
    (h : argument_guards view a body params start = .ok (some stop)) :
    GuardedArguments view a body 0 params.val start stop := by
  unfold argument_guards at h
  obtain ⟨⟨pos, i⟩, scanned, h⟩ := bindOk h
  simp only [uncurry_apply_pair] at h
  split at h <;> try rejectWire h
  rename_i done
  have same := Option.some.inj (Result.ok_injective h)
  subst pos
  subst i
  exact argumentGuardsScan view a body params 0#usize start stop scanned

end Encode

section Pack
variable {A S E : Type*} (view : ast.Sil A S E) (a : A)

private theorem readLiteralLoop (values : Slice E) (i : Usize) (acc out : alloc.vec.Vec U8)
    (h : ast.bytes_loop view a values acc i = .ok (some out)) :
    ∃ bytes, out.val = acc.val ++ bytes ∧
      List.Forall₂ (fun value byte => view.expr a value = .ok (.Byte byte)) (values.val.drop i.val) bytes := by
  generalize steps : values.val.length - i.val = n
  induction n generalizing i acc with
  | zero =>
    rw [ast.bytes_loop.eq_def, ite_eq_right (show ¬ i < values.len by
      change ¬ i.val < values.val.length
      omega)] at h
    have same := Option.some.inj (Result.ok_injective h)
    subst out
    rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨[], by simp, .nil⟩
  | succ n ih =>
    rw [ast.bytes_loop.eq_def, ite_eq_left (show i < values.len by
      change i.val < values.val.length
      omega)] at h
    obtain ⟨value, read, h⟩ := bindOk h
    obtain ⟨node, byteRead, h⟩ := bindOk h
    wireCase node in h
    rename_i byte
    obtain ⟨nextAcc, pushed, h⟩ := bindOk h
    obtain ⟨next, increment, h⟩ := bindOk h
    have step := advance increment
    obtain ⟨bytes, result, rest⟩ := ih next nextAcc h (by omega)
    rw [dropRead (sliceIndex read), ← step]
    exact ⟨byte :: bytes, by rw [result, pushedValue pushed]; simp, .cons byteRead rest⟩

private theorem readLiteral {expr : E} {bytes : alloc.vec.Vec U8}
    (h : ast.bytes view a expr = .ok (some bytes)) : LiteralBytes view a expr bytes.val := by
  unfold ast.bytes at h
  obtain ⟨node, read, h⟩ := bindOk h
  wireCase node in h
  rename_i ty vals
  wireCase ty in h
  rename_i size
  split at h <;> try rejectWire h
  rename_i same
  obtain ⟨result, out, repr⟩ := readLiteralLoop view a vals 0#usize _ bytes h
  have outEq : bytes.val = result := by
    simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.from_val] using out
  have len : size.val = vals.val.length := by simpa using same
  have lists : List.Forall₂ (fun value byte => view.expr a value = .ok (.Byte byte))
      vals.val result := repr
  exact ⟨size, vals, read, by rw [outEq, ← lists.length_eq]; exact len, outEq ▸ lists⟩

private theorem packLoopSound (method : Method) (expr : E) (i : Usize)
    (h : pack_loop view a expr method.method_id method.push_header method.params i = .ok true) :
    PackedPrefix view a method i.val expr := by
  generalize count : i.val = n
  induction n generalizing i expr with
  | zero =>
    rw [pack_loop.eq_def, ite_eq_right (show ¬ i > 0#usize by
      change ¬ 0 < i.val
      omega)] at h
    obtain ⟨literal, read, h⟩ := bindOk h
    wireCase literal in h
    rename_i literal
    rw [vecFull, bind_ok] at h
    obtain ⟨header, headerRead, h⟩ := bindOk h
    simp only [lift, bind_ok, vecFull] at h
    obtain ⟨expected, appended, cmp⟩ := bindOk h
    have methodHeader := appendBytes appended
    have headerEq := post headerRead
      (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 method.push_header.deref (fun _ _ => rfl))
    have actualEq := congrArg Slice.val (byteEq _ _ cmp)
    have packedEq : literal.val = method.push_header.val ++ method.method_id.val := by
      have headerVal : header.val = method.push_header.val := by
        simpa [alloc.vec.Vec.val, alloc.vec.Vec.deref, Slice.from_val] using
          congrArg Slice.val headerEq.symm
      have eq : expected.val = literal.val := by
        simpa [alloc.vec.Vec.deref, Slice.from_val] using actualEq
      rw [← eq, methodHeader, headerVal, Array.val_to_slice]
    exact .header (packedEq ▸ readLiteral view a read)
  | succ n ih =>
    rw [pack_loop.eq_def, ite_eq_left (show i > 0#usize by
      change 0 < i.val
      omega)] at h
    obtain ⟨node, observed, h⟩ := bindOk h
    wireCase node in h
    rename_i op base operand
    wireCase op in h
    obtain ⟨prev, subtract, h⟩ := bindOk h
    obtain ⟨schema, paramRead, h⟩ := bindOk h
    obtain ⟨root, argRead, h⟩ := bindOk h
    simp only [lift, bind_ok] at h
    obtain ⟨b, codec, h⟩ := bindOk h
    wireBool b in h
    have step : prev.val = i.val - 1 := (subVal subtract).1
    have prevEq : prev.val = n := by omega
    have basePacked : PackedPrefix view a method prev.val base := by
      rw [prevEq]
      exact ih base prev h prevEq
    rw [← prevEq]
    exact .arg prev basePacked observed (vecIndex paramRead) argRead (encodeRoot _ _ _ _ _ codec)

private theorem packSound (method : Method) (expr : E)
    (h : pack view a expr method = .ok true) :
    PackedPrefix view a method method.params.val.length expr :=
  packLoopSound view a method expr method.params.len h

end Pack

section Syntax
variable {A Field F C Entry Input Output Auth Route S E : Type*}
variable (api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E) (a : A)

private theorem indexSound (operand : E) (buffer : Slice U8) (start : Usize)
    (read : api.index a operand = .ok (some (source, index)))
    (named : ast.named (sil api) a source buffer = .ok true)
    (literal : check.codec.int (sil api) a index start = .ok true) :
    IndexedByte api a operand buffer start := by
  obtain ⟨n, observed, eq⟩ := intSound _ _ literal
  exact ⟨source, index, n, read, namedSound _ _ named, observed, eq⟩

private def DecodePost (buffer : Slice U8) (expr : E) (schema : Schema) (start : Usize)
    (returned : Option Usize) : Prop :=
  ∀ stop, returned = some stop → Decoded api a buffer expr schema start stop

private def DecodeFieldsPost (buffer : Slice U8) (fields : alloc.vec.Vec check.codec.Field)
    (nodes : Slice Field) (start i : Usize) (returned : Usize × Usize) : Prop :=
  nodes.val.length = fields.val.length → returned.2 = fields.len →
    DecodedFields api a buffer (fields.val.drop i.val) (nodes.val.drop i.val) start returned.1

set_option maxHeartbeats 1000000 in
/-- Successful decoding observes adjacent fields and proves the exact
subscripts or slice endpoints at each primitive leaf. -/
theorem decodeSound (expr : E) (schema : Schema) (buffer : Slice U8) (start limit stop : Usize)
    (h : decode api a expr schema buffer start limit = .ok (some stop)) :
    Decoded api a buffer expr schema start stop := by
  let fieldsSpec := fun f : alloc.vec.Vec check.codec.Field → Slice Field → Usize → Usize →
      Result (Usize × Usize) => ∀ fields nodes start i,
    Accepts (f fields nodes start i) (DecodeFieldsPost api a buffer fields nodes start i)
  let decodeSpec := fun f : E → Schema → Usize → Result (Option Usize) => ∀ expr schema start,
    Accepts (f expr schema start) (DecodePost api a buffer expr schema start)
  have result : decodeSpec (fun v s i => decode api a v s buffer i limit) := by
    apply decode.fixpoint_induct api a buffer limit fieldsSpec decodeSpec
    · exact acceptsFour (DecodeFieldsPost api a buffer)
    · exact acceptsThree (DecodePost api a buffer)
    · intro loop decodeField loopSpec fieldSpec fields nodes start i
      rintro ⟨stop, j⟩ h count complete
      dsimp only at h
      split at h
      · rename_i live
        have noEarlyStop : (start, i) ≠ (stop, j) := by
          intro same
          have idx := (Prod.mk.inj same).2.trans complete
          exact Nat.ne_of_lt (show i.val < fields.val.length from live) (congrArg UScalar.val idx)
        obtain ⟨field, readField, h⟩ := bindOk h
        obtain ⟨node, readNode, h⟩ := bindOk h
        obtain ⟨⟨key, value⟩, readValue, h⟩ := bindOk h
        simp only [uncurry_apply_pair, vecFull, bind_ok] at h
        obtain ⟨b, compared, h⟩ := bindOk h
        cases b with
        | true => exact (noEarlyStop (Result.ok_injective h)).elim
        | false =>
          have keyEq := (byteNe _ _ _ compared).mp rfl
          rw [keyEq] at readValue
          obtain ⟨next, readDecode, h⟩ := bindOk h
          cases next with
          | none => exact (noEarlyStop (Result.ok_injective h)).elim
          | some next =>
            obtain ⟨k, increment, h⟩ := bindOk h
            have advanced := advance increment
            have this := fieldSpec value field.schema start (some next) readDecode next rfl
            have rest := loopSpec fields nodes next k (stop, j) h count complete
            rw [dropRead (vecIndex readField), dropRead (sliceIndex readNode), ← advanced]
            exact .cons readValue this rest
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have idx : i.val = fields.val.length := congrArg UScalar.val complete
        rw [idx, ← count, List.drop_length, count, List.drop_length]
        exact .nil
    · intro loop loopSpec expr schema start returned h stop isSome
      subst returned
      cases schema
      case Bool =>
        dsimp only at h
        obtain ⟨b, _, h⟩ := bindOk h
        wireBool b in h
        simp only [lift, bind_ok] at h
        obtain ⟨operand, unaryRead, h⟩ := bindOk h
        wireCase operand in h
        rename_i operand
        obtain ⟨view, indexRead, h⟩ := bindOk h
        wireCase view in h
        rename_i view
        rcases view with ⟨source, index⟩
        simp only [uncurry_apply_pair] at h
        obtain ⟨b, named, h⟩ := bindOk h
        wireBool b in h
        obtain ⟨b, literal, h⟩ := bindOk h
        wireBool b in h
        obtain ⟨last, added, h⟩ := bindOk h
        have same := Option.some.inj (Result.ok_injective h)
        subst last
        exact .bool unaryRead (indexSound api a _ _ _ indexRead named literal) (advance added)
      case Int =>
        simp only [lift, bind_ok] at h
        obtain ⟨operand, unaryRead, h⟩ := bindOk h
        wireCase operand in h
        obtain ⟨b, _, h⟩ := bindOk h
        wireBool b in h
        obtain ⟨last, added, h⟩ := bindOk h
        obtain ⟨b, sliced, h⟩ := bindOk h
        wireBool b in h
        have same := Option.some.inj (Result.ok_injective h)
        subst last
        exact .int unaryRead (sliceSound _ _ sliced) (addVal added)
      case Byte =>
        dsimp only at h
        obtain ⟨b, _, h⟩ := bindOk h
        wireBool b in h
        obtain ⟨view, indexRead, h⟩ := bindOk h
        wireCase view in h
        rename_i view
        rcases view with ⟨source, index⟩
        simp only [uncurry_apply_pair] at h
        obtain ⟨b, named, h⟩ := bindOk h
        wireBool b in h
        obtain ⟨b, literal, h⟩ := bindOk h
        wireBool b in h
        obtain ⟨last, added, h⟩ := bindOk h
        have same := Option.some.inj (Result.ok_injective h)
        subst last
        exact .byte (indexSound api a _ _ _ indexRead named literal) (advance added)
      case FixedBytes width =>
        simp only [lift, bind_ok] at h
        obtain ⟨castName, castRead, h⟩ := bindOk h
        obtain ⟨operand, unaryRead, h⟩ := bindOk h
        wireCase operand in h
        obtain ⟨b, _, h⟩ := bindOk h
        wireBool b in h
        obtain ⟨last, added, h⟩ := bindOk h
        obtain ⟨b, sliced, h⟩ := bindOk h
        wireBool b in h
        have same := Option.some.inj (Result.ok_injective h)
        subst last
        exact .fixed castRead unaryRead (sliceSound _ _ sliced) (addVal added)
      case Struct label fields =>
        dsimp only at h
        obtain ⟨view, structureRead, h⟩ := bindOk h
        wireCase view in h
        rename_i view
        rcases view with ⟨actual, nodes⟩
        simp only [uncurry_apply_pair, vecFull, bind_ok] at h
        obtain ⟨b, labelRead, h⟩ := bindOk h
        wireBool b in h
        split at h <;> try rejectWire h
        rename_i count
        have size : nodes.val.length = fields.val.length := by simpa using count
        obtain ⟨⟨last, i⟩, readFields, h⟩ := bindOk h
        simp only [uncurry_apply_pair] at h
        split at h <;> try rejectWire h
        rename_i complete
        have same := Option.some.inj (Result.ok_injective h)
        subst last
        have eq := (byteNe _ _ _ labelRead).mp rfl
        rw [eq] at structureRead
        exact .structure nodes structureRead (loopSpec fields nodes start 0#usize (stop, i) readFields size complete)
  exact result expr schema start (some stop) h stop rfl

/-- Every decoded leaf consumes the width of its schema, and field spans
combine in wire order. -/
theorem decodeExtent {expr : E} {schema : Schema} {buffer : Slice U8} {first last : Usize}
    (h : Decoded api a buffer expr schema first last) :
    ∃ n, SchemaWidth schema n ∧ last.val = first.val + n := by
  refine Decoded.rec
    (motive_1 := fun _ s start stop _ => ∃ n, SchemaWidth s n ∧ stop.val = start.val + n)
    (motive_2 := fun fs _ start stop _ =>
      ∃ n, SchemaWidths (fs.map check.codec.Field.schema) n ∧ stop.val = start.val + n)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro _ _ _ _ eq
    exact ⟨1, .byte, eq⟩
  · intro _ _ _ _ _ _ eq
    exact ⟨1, .bool, eq⟩
  · intro _ _ _ _ _ _ eq
    exact ⟨8, .int, eq⟩
  · intro size _ _ _ _ _ _ _ _ eq
    exact ⟨size.val, .fixed size, eq⟩
  · intro _ _ _ label fields _ _ _ ih
    obtain ⟨n, widths, eq⟩ := ih
    exact ⟨n, .structure fields label widths, eq⟩
  · intro off
    exact ⟨0, .nil, by simp⟩
  · intro _ _ first middle _ _ last _ _ _ _ leaf tail
    obtain ⟨n, one, step⟩ := leaf
    obtain ⟨m, rest, finish⟩ := tail
    exact ⟨n + m, .cons one rest, by omega⟩

/-- A packed argument region cannot leave a gap or overlap between binders. -/
theorem argumentsExtent {bus : Slice U8} {binders : List (alloc.vec.Vec U8)}
    {params : List Schema} {statements : List S} {first last : Usize}
    (h : DecodedArguments api a bus binders params statements first last) :
    ∃ n, SchemaWidths params n ∧ last.val = first.val + n := by
  induction h with
  | nil => exact ⟨0, .nil, by simp⟩
  | cons read busDistinct answerDistinct typed decoded rest ih =>
    obtain ⟨n, one, step⟩ := decodeExtent api a decoded
    obtain ⟨m, remaining, finish⟩ := ih
    exact ⟨n + m, .cons one remaining, by omega⟩

private theorem binderSound (stmt : S) (binder : Slice U8) (schema : Schema) (bus : Slice U8)
    (start limit stop : Usize)
    (h : decode_binder api a stmt binder schema bus start limit = .ok (some stop)) :
    ∃ kind expr, api.«local» a stmt = .ok (some (binder, kind, 0#usize, expr)) ∧
      binder ≠ bus ∧ binder ≠ ANSWER ∧ matches_type kind schema = .ok true ∧
      Decoded api a bus expr schema start stop := by
  unfold decode_binder at h
  obtain ⟨localRead, seen, h⟩ := bindOk h
  wireCase localRead in h
  rename_i localRead
  rcases localRead with ⟨label, kind, extras, expr⟩
  simp only [uncurry_apply_pair] at h
  split at h <;> try rejectWire h
  rename_i untypedExtra
  obtain ⟨b, cmp, h⟩ := bindOk h
  wireBool b in h
  have same := (byteNe _ _ _ cmp).mp rfl
  subst label
  obtain ⟨b, cmpBus, h⟩ := bindOk h
  wireBool b in h
  obtain ⟨b, cmpAnswer, h⟩ := bindOk h
  wireBool b in h
  obtain ⟨b, ty, h⟩ := bindOk h
  wireBool b in h
  have zero : extras = 0#usize := by scalar_tac
  have noAlias (label : Slice U8)
      (read : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 binder label = .ok false) :
      binder ≠ label := by
    intro equal
    have obs := post read (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 binder label
      (fun _ _ => by simp [spec_ok]))
    exact Bool.false_ne_true (obs.mpr equal)
  exact ⟨kind, expr, zero ▸ seen, noAlias bus cmpBus, noAlias ANSWER cmpAnswer, ty,
    decodeSound api a expr schema bus start limit stop h⟩

private theorem bindersScan (body : Slice S) (serve : Serve) (bus : Slice U8)
    (limit i start stop j : Usize) (names : alloc.vec.Vec (alloc.vec.Vec U8))
    (count : serve.binders.val.length = serve.method.params.val.length)
    (complete : j = names.len)
    (h : decode_binders_loop api a body serve bus limit i start = .ok (names, j, stop)) :
    DecodedArguments api a bus (serve.binders.val.drop i.val) (serve.method.params.val.drop i.val)
      (body.val.drop i.val) start stop := by
  generalize steps : serve.binders.val.length - i.val = n
  induction n generalizing i start with
  | zero =>
    rw [decode_binders_loop.eq_def, ite_eq_right (show ¬ i < serve.binders.len by
      change ¬ i.val < serve.binders.val.length
      omega)] at h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h) |>.imp_right Prod.mk.inj
    have idx : i.val = serve.binders.val.length := congrArg UScalar.val complete
    rw [idx, List.drop_length, count, List.drop_length]
    exact .nil
  | succ n ih =>
    have bound : i.val < serve.binders.val.length := by omega
    rw [decode_binders_loop.eq_def, ite_eq_left (show i < serve.binders.len from bound)] at h
    obtain ⟨stmt, readStmt, h⟩ := bindOk h
    obtain ⟨binder, readBinder, h⟩ := bindOk h
    obtain ⟨schema, readSchema, h⟩ := bindOk h
    obtain ⟨nextOffset, decodeRead, h⟩ := bindOk h
    cases nextOffset with
    | none =>
      have eq := Prod.mk.inj (Result.ok_injective h)
      have same := (Prod.mk.inj eq.2).1.trans (complete.trans (congrArg alloc.vec.Vec.len eq.1.symm))
      exact (Nat.ne_of_lt bound (congrArg UScalar.val same)).elim
    | some nextOffset =>
      obtain ⟨next, increment, h⟩ := bindOk h
      have step := advance increment
      obtain ⟨ty, expr, read, distinctBus, distinctAnswer, typed, decoded⟩ :=
        binderSound api a stmt binder.deref schema bus start limit nextOffset decodeRead
      have rest := ih next nextOffset h (by omega)
      rw [dropRead (vecIndex readBinder), dropRead (vecIndex readSchema),
        dropRead (sliceIndex readStmt), ← step]
      exact .cons read distinctBus distinctAnswer typed decoded rest

private theorem bindersSound (body : Slice S) (serve : Serve) (bus : Slice U8) (resultStart : Usize)
    (count : serve.binders.val.length = serve.method.params.val.length)
    (h : decode_binders api a body serve bus resultStart = .ok true) :
    DecodedArguments api a bus serve.binders.val serve.method.params.val body.val
      METHOD_ID_WIDTH resultStart := by
  unfold decode_binders at h
  obtain ⟨⟨names, j, stop⟩, scanned, h⟩ := bindOk h
  simp only [uncurry_apply_pair] at h
  split at h <;> try rejectWire h
  rename_i done
  have same : stop = resultStart := decide_eq_true_eq.mp (Result.ok_injective h)
  subst stop
  exact bindersScan api a body serve bus resultStart 0#usize METHOD_ID_WIDTH resultStart j names
    count done scanned

private theorem parameterSound (fn : F) (schema : Schema) (i : Usize)
    (h : parameter api a fn schema i = .ok true) :
    ∃ (slot : Usize) (root : alloc.vec.Vec U8) (paramTy : check.codec.Type),
      slot.val = i.val + 1 ∧ arg i = .ok root ∧
      api.codec_param a fn slot = .ok (some (root.deref, paramTy)) ∧
      matches_type paramTy schema = .ok true := by
  unfold parameter at h
  obtain ⟨slot, increment, h⟩ := bindOk h
  obtain ⟨picked, read, h⟩ := bindOk h
  wireCase picked in h
  rename_i picked
  rcases picked with ⟨label, ty⟩
  simp only [uncurry_apply_pair] at h
  obtain ⟨root, rootRead, h⟩ := bindOk h
  rw [vecFull, bind_ok] at h
  obtain ⟨b, compared, h⟩ := bindOk h
  wireBool b in h
  rw [byteEq _ _ compared] at read
  exact ⟨slot, root, ty, advance increment, rootRead, read, h⟩

private theorem parameterScan (fn : F) (params : Slice Schema) (i : Usize)
    (h : parameters_loop api a fn params i = .ok params.len) :
    ∀ (j : Usize) schema, i.val ≤ j.val → params.val[j.val]? = some schema →
      parameter api a fn schema j = .ok true := by
  generalize count : params.val.length - i.val = n
  induction n generalizing i with
  | zero =>
    intro j schema later read
    have bound := (List.getElem?_eq_some_iff.mp read).1
    omega
  | succ n ih =>
    have live : i.val < params.val.length := by omega
    rw [parameters_loop.eq_def, ite_eq_left (show i < params.len from live)] at h
    obtain ⟨seen, indexed, h⟩ := bindOk h
    obtain ⟨b, checked, h⟩ := bindOk h
    cases b with
    | false => exact (Nat.ne_of_lt live (congrArg UScalar.val (Result.ok_injective h))).elim
    | true =>
      obtain ⟨next, increment, h⟩ := bindOk h
      have step := advance increment
      intro j schema later read
      by_cases equal : j = i
      · subst j
        have same := Option.some.inj ((sliceIndex indexed).symm.trans read)
        exact same ▸ checked
      · have diff : j.val ≠ i.val := fun eq => equal (by scalar_tac)
        exact ih next h (by omega) j schema (by omega) read

set_option maxHeartbeats 600000 in
private theorem signatureSound (fn : F) (helper : Helper)
    (h : signature api a fn helper = .ok true) : ReaderSignature api a fn helper := by
  unfold signature at h
  obtain ⟨⟨extras, flag, results, ty⟩, observed, h⟩ := bindOk h
  simp only [uncurry_apply_pair] at h
  split at h <;> try rejectWire h
  rename_i noExtras
  wireBool flag in h
  split at h <;> try rejectWire h
  rename_i oneResult
  wireCase ty in h
  rename_i ty
  rw [vecFull, bind_ok] at h
  obtain ⟨entrypoint, readEntry, h⟩ := bindOk h
  wireBool entrypoint in h
  obtain ⟨tyOK, checkedType, h⟩ := bindOk h
  wireBool tyOK in h
  obtain ⟨count, readCount, h⟩ := bindOk h
  obtain ⟨expected, sum, h⟩ := bindOk h
  split at h <;> try rejectWire h
  rename_i sameCount
  have countEq : count.val = expected.val := by simpa using sameCount
  have countStep := advance sum
  obtain ⟨selector, selectorRead, h⟩ := bindOk h
  have firstAndRest :
      (match helper.target with
        | .Covenant => api.codec_param a fn 0#usize = .ok (some (PEER, .FixedBytes 32#usize))
        | .P2sh => api.codec_param a fn 0#usize = .ok (some (INPUT, .Int))) ∧
      parameters api a fn helper.method.params.deref = .ok true := by
    cases target : helper.target <;> simp only [target] at h
    case Covenant =>
      wireCase selector in h
      rename_i selector
      rcases selector with ⟨label, selectorTy⟩
      simp only [uncurry_apply_pair] at h
      wireCase selectorTy in h
      rename_i size
      split at h <;> try rejectWire h
      rename_i selectorWidth
      have widthEq : size = 32#usize := by scalar_tac
      obtain ⟨b, compared, h⟩ := bindOk h
      wireBool b in h
      exact ⟨by simpa only [byteEq _ _ compared, widthEq] using selectorRead, h⟩
    case P2sh =>
      wireCase selector in h
      rename_i selector
      rcases selector with ⟨label, selectorTy⟩
      simp only [uncurry_apply_pair] at h
      wireCase selectorTy in h
      obtain ⟨b, compared, h⟩ := bindOk h
      wireBool b in h
      exact ⟨by simpa only [byteEq _ _ compared] using selectorRead, h⟩
  obtain ⟨first, rest⟩ := firstAndRest
  unfold parameters at rest
  obtain ⟨j, scanned, rest⟩ := bindOk rest
  have complete : j = helper.method.params.deref.len := decide_eq_true_eq.mp (Result.ok_injective rest)
  subst j
  have zero : extras = 0#usize := by scalar_tac
  have one : results = 1#usize := by scalar_tac
  refine ⟨ty, count, by simpa only [zero, one] using observed, readEntry, checkedType, readCount,
    ?_, first, ?_⟩
  · rw [countEq, countStep]
    simp [alloc.vec.Vec.deref, Slice.from_val]
  · intro i schema read
    exact parameterSound api a fn schema i (parameterScan api a fn helper.method.params.deref 0#usize
      scanned i schema (Nat.zero_le _) (by simpa [alloc.vec.Vec.deref, Slice.from_val] using read))

private theorem covenantSetupSound (init guard : S)
    (h : covenant_input api a init guard = .ok true) : CovenantSetup api a init guard := by
  unfold covenant_input at h
  obtain ⟨localView, localRead, h⟩ := bindOk h
  wireCase localView in h
  rename_i localView
  rcases localView with ⟨label, ty, extras, lookup⟩
  simp only [uncurry_apply_pair] at h
  wireCase ty in h
  split at h <;> try rejectWire h
  rename_i noExtras
  obtain ⟨node, observed, h⟩ := bindOk h
  wireCase node in h
  rename_i op args
  simp only [lift, bind_ok] at h
  obtain ⟨b, comparedName, h⟩ := bindOk h
  wireBool b in h
  obtain ⟨b, comparedOp, h⟩ := bindOk h
  wireBool b in h
  split at h <;> try rejectWire h
  rename_i two
  obtain ⟨peer, peerAt, h⟩ := bindOk h
  obtain ⟨b, peerRead, h⟩ := bindOk h
  wireBool b in h
  obtain ⟨zero, zeroAt, h⟩ := bindOk h
  obtain ⟨b, indexRead, h⟩ := bindOk h
  wireBool b in h
  obtain ⟨stmtNode, guardRead, h⟩ := bindOk h
  wireCase stmtNode in h
  rename_i test
  obtain ⟨exprNode, testRead, h⟩ := bindOk h
  wireCase exprNode in h
  rename_i cmp selected active
  wireCase cmp in h
  obtain ⟨b, selectedRead, h⟩ := bindOk h
  wireBool b in h
  unfold ast.active at h
  obtain ⟨activeNode, activeRead, h⟩ := bindOk h
  wireCase activeNode in h
  have inputName := (byteNe _ _ _ comparedName).mp rfl
  have opName := congrArg Slice.val ((byteNe _ _ _ comparedOp).mp rfl)
  have none : extras = 0#usize := by scalar_tac
  obtain ⟨n, ordinal, value⟩ := intSound _ _ indexRead
  refine ⟨lookup, op, args, peer, zero, n, test, selected, active,
    by simpa only [inputName, none] using localRead, observed, opName, ?_,
    namedSound _ _ peerRead, ordinal, value, guardRead, testRead, namedSound _ _ selectedRead, activeRead⟩
  have len : args.val.length = 2 := by simpa using two
  have first : args.val[0]? = some peer := sliceIndex peerAt
  have second : args.val[1]? = some zero := sliceIndex zeroAt
  generalize args.val = xs at len first second ⊢
  cases xs with
  | nil => simp at len
  | cons x xs => cases xs <;> simp_all

private theorem oneValue {values : Slice E} {ret : E} (sz : values.len = 1#usize)
    (read : values.index_usize 0#usize = .ok ret) : values.val = [ret] := by
  have len : values.val.length = 1 := congrArg UScalar.val sz
  have idx : values.val[0]? = some ret := sliceIndex read
  generalize values.val = xs at len idx ⊢
  cases xs <;> simp_all

set_option maxHeartbeats 1000000 in
/-- Both target kinds share the frame, guard, and result tail after input setup. -/
theorem readerSound (fn : F) (helper : Helper) (h : reader api a fn helper = .ok true) :
    ReaderBoundary api a fn helper := by
  unfold reader at h
  obtain ⟨b, sig, h⟩ := bindOk h
  wireBool b in h
  obtain ⟨offset, layout, h⟩ := bindOk h
  wireCase offset in h
  rename_i offset
  obtain ⟨resultStart, resultStartAdd, h⟩ := bindOk h
  obtain ⟨frameEnd, frameEndAdd, h⟩ := bindOk h
  obtain ⟨body, bodyRead, h⟩ := bindOk h
  have bounds := payloadSound layout
  have startEq : resultStart.val = helper.method.push_header.val.length + offset.val := by
    simpa only [alloc.vec.Vec.len, Usize.ofNatCore_val_eq] using addVal resultStartAdd
  have endEq : frameEnd.val = helper.method.push_header.val.length + helper.method.statement_len.val := by
    simpa only [alloc.vec.Vec.len, Usize.ofNatCore_val_eq] using addVal frameEndAdd
  cases targetRead : helper.target <;> rw [targetRead] at h <;> dsimp only at h
  case' Covenant =>
    by_cases short : body.len < 2#usize
    · rw [ite_eq_left short] at h
      rejectWire h
    rw [ite_eq_right short] at h
    obtain ⟨init, readInit, h⟩ := bindOk h
    obtain ⟨guard, readGuard, h⟩ := bindOk h
    obtain ⟨b, checked, h⟩ := bindOk h
    wireBool b in h
    let start := 2#usize
    have setup : InputSetup api a body helper.target start := by
      simp only [InputSetup, targetRead]
      exact ⟨rfl, init, guard, sliceIndex readInit, sliceIndex readGuard, covenantSetupSound api a init guard checked⟩
  case' P2sh =>
    let start := 0#usize
    have setup : InputSetup api a body helper.target start := by simp [InputSetup, targetRead, start]
  all_goals
    split at h <;> try rejectWire h
    obtain ⟨frameStmt, readFrameStmt, h⟩ := bindOk h
    obtain ⟨localView, frameLocal, h⟩ := bindOk h
    wireCase localView in h
    rename_i localView
    rcases localView with ⟨frameName, frameKind, extra, read⟩
    simp only [uncurry_apply_pair] at h
    wireCase frameKind in h
    split at h <;> try rejectWire h
    rename_i noExtra
    obtain ⟨different, compared, h⟩ := bindOk h
    wireBool different in h
    have nameEq := (byteNe _ _ _ compared).mp rfl
    have zero : extra = 0#usize := by scalar_tac
    have frameLocal : api.«local» a frameStmt = .ok (some (FRAME, .Bytes, 0#usize, read)) := by
      simpa only [nameEq, zero] using frameLocal
    obtain ⟨b, frame, h⟩ := bindOk h
    wireBool b in h
    obtain ⟨guardStart, guardStartAdd, h⟩ := bindOk h
    obtain ⟨guardsEnd, guarded, h⟩ := bindOk h
    wireCase guardsEnd in h
    rename_i guardsEnd
    obtain ⟨remaining, tailSize, h⟩ := bindOk h
    split at h <;> try rejectWire h
    rename_i tailCheck
    have rem : remaining.val = 3 := by simpa using tailCheck
    have tail : body.val.length = guardsEnd.val + 3 := by
      have eq := subVal tailSize
      have len : body.len.val = body.val.length := Slice.len_val body
      omega
    obtain ⟨prefixStmt, prefixIndex, h⟩ := bindOk h
    obtain ⟨eqArgs, eqRead, h⟩ := bindOk h
    wireCase eqArgs in h
    rename_i eqArgs
    rcases eqArgs with ⟨prefixExpr, packed⟩
    simp only [uncurry_apply_pair] at h
    obtain ⟨b, prefixSlice, h⟩ := bindOk h
    wireBool b in h
    obtain ⟨b, packedArgs, h⟩ := bindOk h
    wireBool b in h
    obtain ⟨answerAt, answerAtAdd, h⟩ := bindOk h
    obtain ⟨answerStmt, answerIndex, h⟩ := bindOk h
    obtain ⟨ansView, ansLocal, h⟩ := bindOk h
    wireCase ansView in h
    rename_i ansView
    rcases ansView with ⟨answerName, ty, extras, answer⟩
    simp only [uncurry_apply_pair] at h
    split at h <;> try rejectWire h
    rename_i noExtras
    obtain ⟨different, compared, h⟩ := bindOk h
    wireBool different in h
    have ansNameEq := (byteNe _ _ _ compared).mp rfl
    have ansZero : extras = 0#usize := by scalar_tac
    have ansLocal : api.«local» a answerStmt = .ok (some (ANSWER, ty, 0#usize, answer)) := by
      simpa only [ansNameEq, ansZero] using ansLocal
    obtain ⟨b, ansType, h⟩ := bindOk h
    wireBool b in h
    obtain ⟨next, decoded, h⟩ := bindOk h
    wireCase next in h
    rename_i next
    split at h <;> try rejectWire h
    rename_i atEnd
    obtain ⟨retAt, retAtAdd, h⟩ := bindOk h
    obtain ⟨retStmt, retIndex, h⟩ := bindOk h
    obtain ⟨vals, retRead, h⟩ := bindOk h
    wireCase vals in h
    rename_i values
    split at h <;> try rejectWire h
    rename_i one
    obtain ⟨ret, retVal, h⟩ := bindOk h
    refine ⟨signatureSound api a fn helper sig, body, start, guardsEnd, offset, resultStart, frameEnd, frameStmt, prefixStmt,
      answerStmt, retStmt, read, prefixExpr, packed, answer, ret, ty, bodyRead, setup, bounds,
      startEq, endEq, sliceIndex readFrameStmt, frameLocal, frameReadSound _ _ frame,
      ⟨guardStart, advance guardStartAdd, ?_⟩, tail, sliceIndex prefixIndex,
      equalitySound _ _ eqRead, sliceSound _ _ prefixSlice, packSound _ _ _ _ packedArgs, ?_, ansLocal, ansType,
      decodeSound api a answer helper.method.result FRAME resultStart frameEnd frameEnd (atEnd ▸ decoded), ?_, ⟨values, retRead, oneValue one retVal⟩, namedSound _ _ h⟩
    · simpa [sil, alloc.vec.Vec.deref, Slice.from_val] using
        argumentGuardsSound _ _ _ helper.method.params.deref _ _ guarded
    · simpa only [advance answerAtAdd] using sliceIndex answerIndex
    · have next : retAt.val = guardsEnd.val + 2 := addVal retAtAdd
      simpa only [next] using sliceIndex retIndex


private theorem answerScan (body : Slice S) (bus : Slice U8) (start stop : Usize)
    (h : answer_position_loop (sil api) a body start bus = .ok stop) :
    start.val ≤ stop.val ∧ ∀ i stmt, start.val ≤ i → i < stop.val →
      body.val[i]? = some stmt → preserves_bus_and_answer (sil api) a stmt bus = .ok true := by
  generalize steps : body.val.length - start.val = n
  induction n generalizing start with
  | zero =>
    rw [answer_position_loop.eq_def, ite_eq_right (show ¬ start < body.len by
      change ¬ start.val < body.val.length
      omega)] at h
    have same := Result.ok_injective h
    subst stop
    exact ⟨Nat.le_refl _, fun _ _ lo hi _ => by omega⟩
  | succ n ih =>
    rw [answer_position_loop.eq_def, ite_eq_left (show start < body.len by
      change start.val < body.val.length
      omega)] at h
    obtain ⟨stmt, read, h⟩ := bindOk h
    obtain ⟨b, checked, h⟩ := bindOk h
    cases b with
    | false =>
      have same := Result.ok_injective h
      subst stop
      exact ⟨Nat.le_refl _, fun _ _ lo hi _ => by omega⟩
    | true =>
      obtain ⟨next, increment, h⟩ := bindOk h
      have step := advance increment
      obtain ⟨after, preserved⟩ := ih next h (by omega)
      refine ⟨by omega, ?_⟩
      intro i s lo hi readS
      by_cases atStart : i = start.val
      · subst i
        rw [sliceIndex read] at readS
        exact (Option.some.inj readS) ▸ checked
      · exact preserved i s (by omega) hi readS

private theorem answerPositionSound (body : Slice S) (bus : Slice U8) (start stop : Usize)
    (h : answer_position (sil api) a body start bus = .ok (some stop)) :
    start.val ≤ stop.val ∧ (∀ i stmt, start.val ≤ i → i < stop.val →
      body.val[i]? = some stmt → preserves_bus_and_answer (sil api) a stmt bus = .ok true) ∧
    ∃ stmt ty init, body.val[stop.val]? = some stmt ∧
      (sil api).stmt a stmt = .ok (.Let ANSWER ty init) := by
  unfold answer_position at h
  obtain ⟨pos, scanned, h⟩ := bindOk h
  dsimp only at h
  split at h <;> try rejectWire h
  obtain ⟨stmt, indexed, h⟩ := bindOk h
  obtain ⟨b, checked, h⟩ := bindOk h
  wireBool b in h
  have same := Option.some.inj (Result.ok_injective h)
  subst pos
  obtain ⟨lo, scanned⟩ := answerScan api a body bus start stop scanned
  unfold is_answer at checked
  obtain ⟨node, read, checked⟩ := bindOk checked
  wireCase node in checked
  rename_i label ty init
  obtain ⟨b, compared, checked⟩ := bindOk checked
  wireBool b in checked
  rw [byteEq _ _ compared] at read
  exact ⟨lo, scanned, stmt, ty, init, sliceIndex indexed, read⟩

set_option maxHeartbeats 700000 in
/-- The exposed region is the exact intervening slice and the answer initializer. -/
theorem serveBlockSound (block : S) (serve : Serve) (bus : Slice U8) (region : ServeBody S E)
    (h : serve_block api a block serve bus = .ok (some region)) :
    ServeBoundary api a block serve bus region := by
  unfold serve_block at h
  obtain ⟨node, blockRead, h⟩ := bindOk h
  wireCase node in h
  rename_i body
  split at h <;> try rejectWire h
  rename_i sameCount
  split at h <;> try rejectWire h
  obtain ⟨b, busCompare, h⟩ := bindOk h
  wireBool b in h
  have busDistinct : bus ≠ ANSWER := by
    rintro rfl
    have self := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 ANSWER ANSWER
      (fun _ _ => by simp [spec_ok])
    exact (post busCompare self).mpr rfl |> Bool.false_ne_true
  obtain ⟨off, layout, h⟩ := bindOk h
  wireCase off in h
  rename_i resultStart
  obtain ⟨b, binders, h⟩ := bindOk h
  wireBool b in h
  obtain ⟨pos, answerScanRead, h⟩ := bindOk h
  wireCase pos in h
  rename_i answerAt
  obtain ⟨answerStmt, answerIndex, h⟩ := bindOk h
  obtain ⟨answerNode, localRead, h⟩ := bindOk h
  wireCase answerNode in h
  rename_i answerNode
  rcases answerNode with ⟨label, kind, extras, answer⟩
  simp only [uncurry_apply_pair] at h
  split at h <;> try rejectWire h
  rename_i extrasZero
  obtain ⟨b, answerTy, h⟩ := bindOk h
  wireBool b in h
  obtain ⟨guardStart, guardAdd, h⟩ := bindOk h
  simp only [lift, bind_ok] at h
  obtain ⟨guardEnd, answerGuards, h⟩ := bindOk h
  wireCase guardEnd in h
  rename_i guardEnd
  obtain ⟨tailLen, remaining, h⟩ := bindOk h
  split at h <;> try rejectWire h
  rename_i isOne
  obtain ⟨assertion, assertionIndex, h⟩ := bindOk h
  obtain ⟨terms, equality, h⟩ := bindOk h
  wireCase terms in h
  rename_i terms
  rcases terms with ⟨packed, suffix⟩
  simp only [uncurry_apply_pair] at h
  obtain ⟨b, encoded, h⟩ := bindOk h
  wireBool b in h
  obtain ⟨b, suffixSlice, h⟩ := bindOk h
  wireBool b in h
  obtain ⟨statements, rangeRead, h⟩ := bindOk h
  have same := Option.some.inj (Result.ok_injective h)
  subst region
  obtain ⟨lo, preserved, stmt, ty, init, mapped, isLet⟩ :=
    answerPositionSound api a body bus serve.binders.len answerAt answerScanRead
  have stmtEq := Option.some.inj ((sliceIndex answerIndex).symm.trans mapped)
  subst stmt
  have hi := (List.getElem?_eq_some_iff.mp (sliceIndex answerIndex)).1
  have rangeSpec := core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    { start := serve.binders.len, «end» := answerAt } body
    (show serve.binders.len ≤ answerAt from lo)
    (show answerAt ≤ body.length from Nat.le_of_lt hi)
  have rangeEq := (post rangeRead rangeSpec).1
  have count : serve.binders.val.length = serve.method.params.val.length := by simpa using sameCount
  have zero : extras = 0#usize := by scalar_tac
  have tail : body.val.length = guardEnd.val + 1 := by
    have eq := subVal remaining
    have one : tailLen.val = 1 := by simpa using isOne
    have len : body.len.val = body.val.length := Slice.len_val body
    omega
  refine ⟨body, resultStart, answerAt, guardEnd, kind, answerStmt, assertion, packed, suffix,
    blockRead, count, busDistinct, payloadSound layout, bindersSound api a body serve bus resultStart count binders,
    lo, ?_, preserved,
    sliceIndex answerIndex, ⟨ty, init, isLet⟩, ⟨label, zero ▸ localRead⟩,
    answerTy, ⟨guardStart, advance guardAdd, widthGuardRoot _ _ _ _ _ _ _ answerGuards⟩, tail, sliceIndex assertionIndex,
    equalitySound _ _ equality, encodeRoot _ _ _ _ _ encoded, sliceSound _ _ suffixSlice⟩
  exact rangeEq

end Syntax

/-- An optional position records every match in the scanned prefix. -/
private def OnlyBefore (P : Nat → Prop) (i : Nat) (found : Option Usize) : Prop :=
  ∀ j, (j < i ∧ P j) ↔ found.map UScalar.val = some j

private theorem onlyBeforeEmpty (P : Nat → Prop) : OnlyBefore P 0 none := by
  intro j
  simp

private theorem onlyBeforeSkip {P : Nat → Prop} {i : Nat} {found : Option Usize}
    (prior : OnlyBefore P i found) (miss : ¬ P i) : OnlyBefore P (i + 1) found := by
  intro j
  rw [← prior j]
  constructor
  · rintro ⟨hj, matchJ⟩
    have ne : j ≠ i := by rintro rfl; exact miss matchJ
    exact ⟨by omega, matchJ⟩
  · exact fun ⟨hj, matchJ⟩ => ⟨by omega, matchJ⟩

private theorem onlyBeforeHit {P : Nat → Prop} {i : Usize}
    (prior : OnlyBefore P i.val none) (hit : P i.val) : OnlyBefore P (i.val + 1) (some i) := by
  intro j
  simp only [Option.map_some, Option.some.injEq]
  constructor
  · rintro ⟨hj, yes⟩
    by_contra ne
    have impossible := (prior j).mp ⟨by omega, yes⟩
    contradiction
  · rintro rfl
    exact ⟨by omega, hit⟩

private theorem onlyBeforeComplete {P : Nat → Prop} {i : Nat} {found : Option Usize}
    (prior : OnlyBefore P i found) (bounded : ∀ j, P j → j < i) :
    ∀ j, P j ↔ found.map UScalar.val = some j := by
  intro j
  exact ⟨fun h => (prior j).mp ⟨bounded _ h, h⟩, fun h => ((prior j).mpr h).2⟩

section Authored

variable {A AE AI AO AU AR AS AX : Type*}
variable (src : ast.Source A AE AI AO AU AR AS AX) (a : A)

private def authoredAt (body : Slice AU) (i : Nat) : Prop :=
  ∃ stmt, body.val[i]? = some stmt ∧ src.authored a stmt = .ok .Serve

private theorem isServeView (stmt : AU) (b : Bool)
    (h : is_serve src a stmt = .ok b) :
    b = true ↔ src.authored a stmt = .ok .Serve := by
  unfold is_serve at h
  obtain ⟨node, read, h⟩ := bindOk h
  cases node <;> simp [read, ← Result.ok_injective h]

private theorem authoredScan (body : Slice AU) (i : Usize) (found result : Option Usize)
    (prior : OnlyBefore (authoredAt src a body) i.val found)
    (h : authored_serve_loop src a body found i = .ok (some result)) :
    ∀ j, authoredAt src a body j ↔ result.map UScalar.val = some j := by
  generalize steps : body.val.length - i.val = n
  induction n generalizing i found with
  | zero =>
    rw [authored_serve_loop.eq_def, ite_eq_right (show ¬ i < body.len by
      change ¬ i.val < body.val.length
      omega)] at h
    have same := Option.some.inj (Result.ok_injective h)
    subst result
    apply onlyBeforeComplete prior
    rintro j ⟨stmt, atJ, _⟩
    have bound := (List.getElem?_eq_some_iff.mp atJ).1
    omega
  | succ n ih =>
    rw [authored_serve_loop.eq_def, ite_eq_left (show i < body.len by
      change i.val < body.val.length
      omega)] at h
    obtain ⟨stmt, read, h⟩ := bindOk h
    obtain ⟨b, observed, h⟩ := bindOk h
    have here : authoredAt src a body i.val ↔ b = true := by
      simp [authoredAt, sliceIndex read, isServeView src a stmt b observed]
    cases b with
    | false =>
      obtain ⟨next, increment, h⟩ := bindOk h
      have step := advance increment
      apply ih next found _ h (by omega)
      rw [step]
      exact onlyBeforeSkip prior (by simp [here])
    | true =>
      cases found with
      | some old => rejectWire h
      | none =>
        obtain ⟨next, increment, h⟩ := bindOk h
        have step := advance increment
        apply ih next (some i) _ h (by omega)
        rw [step]
        exact onlyBeforeHit prior (here.mpr rfl)

end Authored

section SyntaxCoverage

variable {A Field F C Entry Input Output Auth Route S E : Type*}
variable (api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E) (a : A)

private def entryAt (funcs : Slice F) (label : Slice U8) (i : Nat) : Prop :=
  ∃ fn, funcs.val[i]? = some fn ∧ api.astProgramInst.entrypoint a fn = .ok true ∧
    api.astProgramInst.func_name a fn = .ok label

private theorem entryScan (funcs : Slice F) (label : Slice U8) (i result : Usize)
    (found : Option Usize) (prior : OnlyBefore (entryAt api a funcs label) i.val found)
    (h : check.matching.unique_loop api.astProgramInst a label funcs found i = .ok (some result)) :
    ∀ j, entryAt api a funcs label j ↔ j = result.val := by
  generalize steps : funcs.val.length - i.val = n
  induction n generalizing i found with
  | zero =>
    rw [check.matching.unique_loop.eq_def, ite_eq_right (show ¬ i < funcs.len by
      change ¬ i.val < funcs.val.length
      omega)] at h
    have same := Result.ok_injective h
    subst found
    have every := onlyBeforeComplete prior (by
      rintro j ⟨fn, atJ, _, _⟩
      have bound := (List.getElem?_eq_some_iff.mp atJ).1
      omega)
    intro j
    simpa only [Option.map_some, Option.some.injEq, eq_comm] using every j
  | succ n ih =>
    rw [check.matching.unique_loop.eq_def, ite_eq_left (show i < funcs.len by
      change i.val < funcs.val.length
      omega)] at h
    obtain ⟨fn, read, h⟩ := bindOk h
    obtain ⟨b, entry, h⟩ := bindOk h
    have skip (miss : ¬ entryAt api a funcs label i.val)
        (rest : (do
          let next ← i + 1#usize
          check.matching.unique_loop api.astProgramInst a label funcs found next) =
            .ok (some result)) :
        ∀ j, entryAt api a funcs label j ↔ j = result.val := by
      obtain ⟨next, increment, rest⟩ := bindOk rest
      have step := advance increment
      apply ih next found _ rest (by omega)
      rw [step]
      exact onlyBeforeSkip prior miss
    cases b with
    | false => exact skip (by simp [entryAt, sliceIndex read, entry]) h
    | true =>
      obtain ⟨actual, nameRead, h⟩ := bindOk h
      obtain ⟨same, compared, h⟩ := bindOk h
      have cmp := post compared (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8
        actual label (fun _ _ => by simp [spec_ok]))
      have here : entryAt api a funcs label i.val ↔ same = true := by
        simp [entryAt, sliceIndex read, entry, nameRead, cmp]
      cases same with
      | false => exact skip (by simp [here]) h
      | true =>
        cases found with
        | some old => rejectWire h
        | none =>
          obtain ⟨next, increment, h⟩ := bindOk h
          have step := advance increment
          apply ih next (some i) _ h (by omega)
          rw [step]
          exact onlyBeforeHit prior (here.mpr rfl)

private def siteAt (body : Slice S) (serve : Serve) (i : Nat) : Prop :=
  ∃ stmt, body.val[i]? = some stmt ∧ api.block_site a stmt = .ok (some serve.site)

private theorem siteComparison (site : Option (Usize × Usize)) (serve : Serve)
    (observed : (match site with
      | none => Result.ok (serve, false)
      | some p =>
        let (start, stop) := p
        let (first, last) := serve.site
        do
        let matchedSite ← if start = first then
          if stop = last then Result.ok true else Result.ok false
          else Result.ok false
        Result.ok (serve, matchedSite)) = .ok (original, b)) :
    original = serve ∧ (b = true ↔ site = some serve.site) := by
  cases site with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective observed)
    simp
  | some site =>
    obtain ⟨start, stop⟩ := site
    rcases hs : serve.site with ⟨first, last⟩
    simp only [hs] at observed
    by_cases left : start = first <;> by_cases right : stop = last <;>
      simp only [left, right, ite_true, ite_false, bind_ok] at observed <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective observed) <;>
      simp [left, right]


private def ObservedSite (stmt : S) (serve : Serve) (bus : Slice U8) (selected : Prop) : Prop :=
  (selected → api.block_site a stmt = .ok (some serve.site)) ∧
    (¬ selected → (∃ site, api.block_site a stmt = .ok site ∧ site ≠ some serve.site) ∧
      preserves_bus_and_answer (sil api) a stmt bus = .ok true)

private theorem siteScan (body : Slice S) (serve : Serve) (bus : Slice U8)
    (i position : Usize) (found : Option Usize)
    (pastFound : ∀ k : Usize, found = some k → k.val < i.val)
    (before : ∀ j stmt, j < i.val → body.val[j]? = some stmt →
      ObservedSite api a stmt serve bus (found.map UScalar.val = some j))
    (h : serve_position_loop api a body serve bus found i = .ok (some position, body.len)) :
    ∀ j stmt, body.val[j]? = some stmt → ObservedSite api a stmt serve bus (j = position.val) := by
  classical
  generalize steps : body.val.length - i.val = n
  induction n generalizing i found with
  | zero =>
    rw [serve_position_loop.eq_def, ite_eq_right (show ¬ i < body.len by
      change ¬ i.val < body.val.length
      omega)] at h
    have same := (Prod.mk.inj (Result.ok_injective h)).1
    subst found
    intro j stmt read
    have bound := (List.getElem?_eq_some_iff.mp read).1
    simpa only [Option.map_some, Option.some.injEq, eq_comm] using before j stmt (by omega) read
  | succ n ih =>
    have hi : i.val < body.val.length := by omega
    rw [serve_position_loop.eq_def, ite_eq_left (show i < body.len from hi)] at h
    obtain ⟨stmt, read, h⟩ := bindOk h
    obtain ⟨site, readSite, h⟩ := bindOk h
    obtain ⟨⟨original, b⟩, compared, h⟩ := bindOk h
    obtain ⟨originalEq, classification⟩ := siteComparison site serve compared
    subst original
    simp only [uncurry_apply_pair] at h
    have resumeScan (new : Option Usize)
        (remembered : ∀ k : Usize, new = some k → k.val ≤ i.val)
        (old : ∀ j stmt, j < i.val → body.val[j]? = some stmt →
          ObservedSite api a stmt serve bus (new.map UScalar.val = some j))
        (current : ObservedSite api a stmt serve bus (new.map UScalar.val = some i.val))
        (rest : (do
          let next ← i + 1#usize
          serve_position_loop api a body serve bus new next) =
            .ok (some position, body.len)) :
        ∀ j stmt, body.val[j]? = some stmt → ObservedSite api a stmt serve bus (j = position.val) := by
      obtain ⟨next, increment, rest⟩ := bindOk rest
      have step := advance increment
      apply ih next new _ _ rest (by omega)
      · intro k hk
        have earlier := remembered k hk
        omega
      · intro j s hj atJ
        by_cases past : j < i.val
        · exact old j s past atJ
        · have same : j = i.val := by omega
          subst j
          rw [sliceIndex read] at atJ
          exact (Option.some.inj atJ) ▸ current
    cases b with
    | true =>
      cases found with
      | some old =>
        have atEnd := (Prod.mk.inj (Result.ok_injective h)).2
        exact (Nat.ne_of_lt hi (congrArg UScalar.val atEnd)).elim
      | none =>
        apply resumeScan (some i) _ _ _ h
        · intro k hk
          have same := Option.some.inj hk
          subst k
          exact Nat.le_refl _
        · intro j s hj readJ
          have diff : i.val ≠ j := by omega
          have noOld : (none : Option Usize).map UScalar.val ≠ some j := by simp
          simp only [Option.map_some, Option.some.injEq, diff]
          simpa only [noOld] using before j s hj readJ
        · have same := classification.mp rfl
          simp [ObservedSite, readSite, same]
    | false =>
      obtain ⟨preserved, preserveRead, h⟩ := bindOk h
      cases preserved with
      | false =>
        have atEnd := (Prod.mk.inj (Result.ok_injective h)).2
        exact (Nat.ne_of_lt hi (congrArg UScalar.val atEnd)).elim
      | true =>
        apply resumeScan found (fun k hk => Nat.le_of_lt (pastFound k hk)) before _ h
        have notSelected : found.map UScalar.val ≠ some i.val := by
          cases found with
          | none => simp
          | some old =>
            have earlier := pastFound old rfl
            simp
            omega
        exact ⟨fun yes => (notSelected yes).elim, fun _ =>
          ⟨⟨site, readSite, fun same => Bool.false_ne_true (classification.mpr same)⟩, preserveRead⟩⟩

private theorem retainedServeSound (entry : F) (serve : Serve)
    (h : retained_serve api a entry serve = .ok true) :
    ∃ (body : Slice S) (blockAt : Usize) (block : S) (bus : Slice U8) (region : ServeBody S E),
      api.codec_param a entry 0#usize = .ok (some (bus, .Bytes)) ∧
      api.astProgramInst.body a entry = .ok body ∧ body.val[blockAt.val]? = some block ∧
      (∀ j stmt, body.val[j]? = some stmt → ObservedSite api a stmt serve bus (j = blockAt.val)) ∧
      ServeBoundary api a block serve bus region := by
  unfold retained_serve at h
  obtain ⟨param, readParam, h⟩ := bindOk h
  wireCase param in h
  rename_i param
  rcases param with ⟨bus, kind⟩
  simp only [uncurry_apply_pair] at h
  wireCase kind in h
  obtain ⟨body, readBody, h⟩ := bindOk h
  obtain ⟨pos, posRead, h⟩ := bindOk h
  wireCase pos in h
  rename_i pos
  obtain ⟨block, readBlock, h⟩ := bindOk h
  obtain ⟨region, compared, h⟩ := bindOk h
  wireCase region in h
  rename_i region
  unfold serve_position at posRead
  obtain ⟨⟨found, i⟩, scanned, posRead⟩ := bindOk posRead
  simp only [uncurry_apply_pair] at posRead
  split at posRead <;> try rejectWire posRead
  rename_i done
  have matchPos := Result.ok_injective posRead
  subst found
  subst i
  exact ⟨body, pos, block, bus, region, readParam, readBody, sliceIndex readBlock,
    siteScan api a body serve bus 0#usize pos none (by simp) (by intro j _ bound; exact (Nat.not_lt_zero j bound).elim) scanned,
    serveBlockSound api a block serve bus region compared⟩

/-- An accepted server covers the sole unconditional authored serve and binds
its frame check to the retained block and the exact exposed authored region. -/
theorem serveSound {M SE SI SO SA SR SS SX Id Err EM : Type*}
    (src : ast.Source A SE SI SO SA SR SS SX) (modelApi : ServeSource M SA Id Err SE EM)
    (model : M) (source : SE) (resolved : EM) (authored : Slice SA) (contract : C)
    (h : check_serve api src modelApi a model source resolved authored contract = .ok true) :
    ServeCoverage api a src modelApi model source resolved authored contract := by
  unfold check_serve at h
  obtain ⟨pos, authoredRead, h⟩ := bindOk h
  wireCase pos in h
  rename_i pos
  have authoredOnly := authoredScan src a authored 0#usize none pos
    (onlyBeforeEmpty _) authoredRead
  cases pos with
  | none =>
    apply Or.inl
    intro i hit
    have impossible := (authoredOnly i).mp hit
    contradiction
  | some sourceAt =>
    obtain ⟨stmt, readStmt, h⟩ := bindOk h
    obtain ⟨serve, readServe, h⟩ := bindOk h
    wireCase serve in h
    rename_i serve
    obtain ⟨label, readLabel, h⟩ := bindOk h
    obtain ⟨retained, unique, h⟩ := bindOk h
    wireCase retained in h
    rename_i entryAt
    obtain ⟨funcs, readFuncs, h⟩ := bindOk h
    obtain ⟨entry, readEntry, h⟩ := bindOk h
    unfold check.matching.unique at unique
    rw [readFuncs, bind_ok] at unique
    have entryOnly := entryScan api a funcs label 0#usize entryAt none (onlyBeforeEmpty _) unique
    obtain ⟨body, blockAt, block, bus, region, param, entryBody, blockRead, sites, boundary⟩ :=
      retainedServeSound api a entry serve h
    refine Or.inr ⟨sourceAt, stmt, serve, label, funcs, entryAt, entry, body, blockAt, block, bus,
      region, sliceIndex readStmt, ?_, readServe, readLabel, readFuncs, sliceIndex readEntry,
      entryOnly, param, entryBody, blockRead, ?_, boundary⟩
    · intro i
      change authoredAt src a authored i ↔ i = sourceAt.val
      simpa only [Option.map_some, Option.some.injEq, eq_comm] using authoredOnly i
    · intro i s read
      obtain ⟨hit, miss⟩ := sites i s read
      by_cases same : i = blockAt.val
      · rw [ite_eq_left same]
        exact hit same
      · rw [ite_eq_right same]
        exact miss same

end SyntaxCoverage

private theorem isReaderName (label : Slice U8) (b : Bool)
    (h : is_reader_name label = .ok b) :
    b = true ↔ label.val.take READER_PREFIX.val.length = READER_PREFIX.val := by
  unfold is_reader_name at h
  dsimp only at h
  split at h
  · rename_i enough
    obtain ⟨start, read, comp⟩ := bindOk h
    have spec := core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      { «end» := READER_PREFIX.len } label (show READER_PREFIX.len ≤ label.length from enough)
    have repr : start.val = label.val.take READER_PREFIX.val.length := by
      simpa [List.slice, Slice.len_val, Slice.length] using (post read spec).1
    have eq := post comp (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 start READER_PREFIX
      (fun _ _ => by simp [spec_ok]))
    rw [eq, ← repr]
    exact ⟨fun same => congrArg Slice.val same, Slice.ext _ _⟩
  · rename_i short
    have noPrefix : label.val.take READER_PREFIX.val.length ≠ READER_PREFIX.val := by
      intro same
      have len := congrArg List.length same
      rw [List.length_take] at len
      change ¬ READER_PREFIX.val.length ≤ label.val.length at short
      omega
    have same := Result.ok_injective h
    simp [← same, noPrefix]

private theorem helperIndexLoop (label : Slice U8) (helpers : Slice Helper) (i index : Usize)
    (live : index.val < helpers.val.length)
    (h : helper_index_loop label helpers i = .ok index) :
    ∃ helper, helpers.val[index.val]? = some helper ∧ label.val = helper.name.val := by
  generalize steps : helpers.val.length - i.val = n
  induction n generalizing i with
  | zero =>
    rw [helper_index_loop.eq_def, ite_eq_right (show ¬ i < helpers.len by
      change ¬ i.val < helpers.val.length
      omega)] at h
    have same := Result.ok_injective h
    subst i
    omega
  | succ n ih =>
    rw [helper_index_loop.eq_def, ite_eq_left (show i < helpers.len by
      change i.val < helpers.val.length
      omega)] at h
    obtain ⟨helper, read, h⟩ := bindOk h
    rw [vecFull, bind_ok] at h
    obtain ⟨b, compared, h⟩ := bindOk h
    cases b with
    | false =>
      have same := Result.ok_injective h
      subst index
      have named := congrArg Slice.val ((byteNe _ _ _ compared).mp rfl)
      exact ⟨helper, sliceIndex read, by simpa [alloc.vec.Vec.deref, Slice.from_val] using named⟩
    | true =>
      obtain ⟨next, increment, h⟩ := bindOk h
      have step := advance increment
      exact ih next h (by omega)

private theorem helperIndexSound (label : Slice U8) (helpers : Slice Helper) (index : Usize)
    (h : helper_index label helpers = .ok (some index)) :
    ∃ helper, helpers.val[index.val]? = some helper ∧ label.val = helper.name.val := by
  unfold helper_index at h
  obtain ⟨i, scanned, h⟩ := bindOk h
  dsimp only at h
  split at h <;> try rejectWire h
  rename_i live
  have same := Option.some.inj (Result.ok_injective h)
  subst i
  exact helperIndexLoop label helpers 0#usize index live scanned

private theorem initializeMatched (helpers : Slice Helper) (matched result : alloc.vec.Vec Bool)
    (unset : true ∉ matched.val) (h : check_loop0 helpers matched = .ok result) :
    true ∉ result.val := by
  generalize steps : helpers.val.length - matched.val.length = n
  induction n generalizing matched with
  | zero =>
    rw [check_loop0.eq_def, ite_eq_right (show ¬ matched.len < helpers.len by
      change ¬ matched.val.length < helpers.val.length
      omega)] at h
    have same := Result.ok_injective h
    exact same ▸ unset
  | succ n ih =>
    have live : matched.val.length < helpers.val.length := by omega
    rw [check_loop0.eq_def, ite_eq_left (show matched.len < helpers.len from live)] at h
    obtain ⟨next, pushed, h⟩ := bindOk h
    have bound : helpers.val.length ≤ Usize.max := helpers.property
    have pushedFalse := post pushed (alloc.vec.Vec.push_spec matched false (by omega))
    have stillUnset : true ∉ next.val := by simp [pushedFalse, unset]
    apply ih next stillUnset h
    simp only [pushedFalse, List.length_append, List.length_singleton]
    omega

private theorem markMatched (flags : alloc.vec.Vec Bool) (index : Usize)
    (read : flags.val[index.val]? = some false)
    {old : Bool} {back : Bool → alloc.vec.Vec Bool}
    (mutation : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) flags index =
      .ok (old, back)) :
    (back true).val = flags.val.set index.val true := by
  rw [alloc.vec.Vec.index_mut_slice_index] at mutation
  have live := (List.getElem?_eq_some_iff.mp read).1
  have facts := post mutation (alloc.vec.Vec.index_mut_usize_spec flags index live)
  rw [facts.2, alloc.vec.Vec.set_val_eq]

section ReaderCoverage

variable {A Field F C Entry Input Output Auth Route S E : Type*}
variable (api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E) (a : A)

private def HelperAt (funcs : Slice F) (helpers : Slice Helper) (i j : Nat) : Prop :=
  ∃ fn label helper, ReaderAt api a funcs i fn label ∧ helpers.val[j]? = some helper ∧
      label.val = helper.name.val ∧ ReaderBoundary api a fn helper

/-- One list witnesses both directions of reader coverage. The bit vector
remembers exactly the helper positions used by the scanned functions. -/
private structure ReaderScan (funcs : Slice F) (helpers : Slice Helper)
    (flags : alloc.vec.Vec Bool) (i seen : Nat) (pairs : List (Nat × Nat)) : Prop where
  count : seen = pairs.length
  noDuplicateFunctions : (pairs.map Prod.fst).Nodup
  noDuplicateHelpers : (pairs.map Prod.snd).Nodup
  readBefore : ∀ j, j ∈ pairs.map Prod.fst → j < i
  covered : ∀ j fn label, j < i → ReaderAt api a funcs j fn label → j ∈ pairs.map Prod.fst
  witnesses : ∀ j k, (j, k) ∈ pairs → HelperAt api a funcs helpers j k
  flagsMatch : ∀ k, k ∈ pairs.map Prod.snd ↔ flags.val[k]? = some true

private theorem readerScanSkip (funcs : Slice F) (helpers : Slice Helper) (flags : alloc.vec.Vec Bool)
    (i seen : Nat) (pairs : List (Nat × Nat))
    (prior : ReaderScan api a funcs helpers flags i seen pairs)
    (miss : ∀ fn label, ¬ ReaderAt api a funcs i fn label) :
    ReaderScan api a funcs helpers flags (i + 1) seen pairs := by
  refine ⟨prior.count, prior.noDuplicateFunctions, prior.noDuplicateHelpers, ?_, ?_,
    prior.witnesses, prior.flagsMatch⟩
  · intro j hj
    have before := prior.readBefore j hj
    omega
  · intro j fn label hj readerAtJ
    by_cases earlier : j < i
    · exact prior.covered j fn label earlier readerAtJ
    · have same : j = i := by omega
      subst j
      exact (miss fn label readerAtJ).elim

private theorem readerScanHit (funcs : Slice F) (helpers : Slice Helper) (flags : alloc.vec.Vec Bool)
    (i seen : Nat) (pairs : List (Nat × Nat))
    (prior : ReaderScan api a funcs helpers flags i seen pairs)
    (index : Usize) (newFlags : alloc.vec.Vec Bool)
    (read : flags.val[index.val]? = some false)
    (marked : newFlags.val = flags.val.set index.val true)
    (found : HelperAt api a funcs helpers i index.val) :
    ReaderScan api a funcs helpers newFlags (i + 1) (seen + 1) ((i, index.val) :: pairs) := by
  have unused : index.val ∉ pairs.map Prod.snd := by simp [prior.flagsMatch, read]
  have fresh : i ∉ pairs.map Prod.fst := fun inside => (Nat.lt_irrefl i) (prior.readBefore i inside)
  refine ⟨by simp [prior.count], by simp [fresh, prior.noDuplicateFunctions],
    by simp [unused, prior.noDuplicateHelpers], ?_, ?_, ?_, ?_⟩
  · intro j
    simp only [List.map_cons, List.mem_cons]
    rintro (rfl | old)
    · omega
    · have before := prior.readBefore j old
      omega
  · intro j fn label hj valid
    simp only [List.map_cons, List.mem_cons]
    by_cases earlier : j < i
    · exact Or.inr (prior.covered j fn label earlier valid)
    · exact Or.inl (by omega)
  · intro j k
    simp only [List.mem_cons]
    rintro (same | old)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      exact found
    · exact prior.witnesses j k old
  · intro k
    by_cases same : k = index.val
    · subst k
      have inBounds := (List.getElem?_eq_some_iff.mp read).1
      simp [marked, inBounds]
    · simp [marked, same, Ne.symm same, prior.flagsMatch]

set_option maxHeartbeats 700000 in
private theorem readerScanComplete (funcs : Slice F) (helpers : Slice Helper)
    (flags : alloc.vec.Vec Bool) (i seen endSeen : Usize) (pairs : List (Nat × Nat))
    (prior : ReaderScan api a funcs helpers flags i.val seen.val pairs)
    (h : check_loop1 api a helpers funcs flags seen i = .ok (endSeen, funcs.len)) :
    ∃ lastFlags out, ReaderScan api a funcs helpers lastFlags funcs.val.length endSeen.val out := by
  generalize steps : funcs.val.length - i.val = n
  induction n generalizing i seen flags pairs with
  | zero =>
    rw [check_loop1.eq_def, ite_eq_right (show ¬ i < funcs.len by
      change ¬ i.val < funcs.val.length
      omega)] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨flags, pairs, prior⟩
  | succ n ih =>
    have hi : i.val < funcs.val.length := by omega
    have progress : i = funcs.len → False := by
      intro eq
      exact Nat.ne_of_lt hi (congrArg UScalar.val eq)
    rw [check_loop1.eq_def, ite_eq_left (show i < funcs.len from hi)] at h
    obtain ⟨fn, read, h⟩ := bindOk h
    obtain ⟨label, readName, h⟩ := bindOk h
    obtain ⟨b, namespaceRead, h⟩ := bindOk h
    have here (fn' : F) (label' : Slice U8) :
        ReaderAt api a funcs i.val fn' label' ↔
          fn = fn' ∧ label = label' ∧ b = true := by
      simp only [ReaderAt, sliceIndex read, Option.some.injEq]
      constructor
      · rintro ⟨rfl, nameEq, pref⟩
        have labelEq := Result.ok_injective (readName.symm.trans nameEq)
        subst label'
        exact ⟨rfl, rfl, (isReaderName label b namespaceRead).mpr pref⟩
      · rintro ⟨rfl, rfl, hb⟩
        exact ⟨rfl, readName, (isReaderName label b namespaceRead).mp hb⟩
    cases b with
    | false =>
      obtain ⟨next, advanced, h⟩ := bindOk h
      have step := advance advanced
      apply ih flags next seen pairs _ h (by omega)
      rw [step]
      exact readerScanSkip api a funcs helpers flags _ _ pairs prior (by simp [here])
    | true =>
      obtain ⟨index, readIndex, h⟩ := bindOk h
      cases index with
      | none => exact (progress (Prod.mk.inj (Result.ok_injective h)).2).elim
      | some index =>
        obtain ⟨used, readUsed, h⟩ := bindOk h
        cases used with
        | true => exact (progress (Prod.mk.inj (Result.ok_injective h)).2).elim
        | false =>
          obtain ⟨helper, readHelper, h⟩ := bindOk h
          obtain ⟨accepted, checked, h⟩ := bindOk h
          cases accepted with
          | false => exact (progress (Prod.mk.inj (Result.ok_injective h)).2).elim
          | true =>
            obtain ⟨⟨old, back⟩, mutated, h⟩ := bindOk h
            obtain ⟨seenNext, counted, h⟩ := bindOk h
            obtain ⟨next, increment, h⟩ := bindOk h
            have step := advance increment
            have countEq := advance counted
            have available := vecIndex readUsed
            have marked := markMatched flags index available mutated
            obtain ⟨declared, declRead, sameName⟩ := helperIndexSound label helpers index readIndex
            have same := Option.some.inj ((sliceIndex readHelper).symm.trans declRead)
            subst declared
            have found : HelperAt api a funcs helpers i.val index.val :=
              ⟨fn, label, helper, (here fn label).mpr ⟨rfl, rfl, rfl⟩, sliceIndex readHelper,
                sameName, readerSound api a fn helper checked⟩
            apply ih (back true) next seenNext ((i.val, index.val) :: pairs) _ h (by omega)
            rw [step, countEq]
            exact readerScanHit api a funcs helpers flags _ _ pairs prior index _ available marked found

private theorem allHelperPositions (pairs : List (Nat × Nat)) (n : Nat)
    (nodup : (pairs.map Prod.snd).Nodup) (length : pairs.length = n)
    (inside : ∀ j k, (j, k) ∈ pairs → k < n) :
    ∀ k, k < n → k ∈ pairs.map Prod.snd := by
  have sub : (pairs.map Prod.snd).toFinset ⊆ Finset.range n := by
    intro k member
    obtain ⟨⟨j, k'⟩, pair, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
    exact Finset.mem_range.mpr (inside j k' pair)
  have same : (pairs.map Prod.snd).toFinset = Finset.range n := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [List.toFinset_card_of_nodup nodup, List.length_map, length, Finset.card_range]
  intro k live
  apply List.mem_toFinset.mp
  rw [same]
  exact Finset.mem_range.mpr live

/-- Accepted generated readers cover the declared helper list bijectively
and establish the wire boundary at every matched retained definition. -/
theorem sound (contract : C) (helpers : Slice Helper)
    (h : check.codec.check api a contract helpers = .ok true) :
    ReaderCoverage api a contract helpers := by
  unfold check.codec.check at h
  obtain ⟨funcs, readFuncs, h⟩ := bindOk h
  obtain ⟨flags, initial, h⟩ := bindOk h
  obtain ⟨⟨seen, i⟩, scanned, h⟩ := bindOk h
  simp only [uncurry_apply_pair] at h
  split at h <;> try rejectWire h
  rename_i done
  have count : seen = helpers.len := by
    exact decide_eq_true_eq.mp (Result.ok_injective h)
  have cleared := initializeMatched helpers _ flags (by
    simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.from_val]) initial
  have start : ReaderScan api a funcs helpers flags 0 0 [] := by
    refine ⟨rfl, by simp, by simp, by simp, by simp, by simp, ?_⟩
    intro k
    simp only [List.map_nil, List.not_mem_nil, false_iff]
    exact fun read => cleared (List.mem_of_getElem? read)
  subst i
  obtain ⟨_, pairs, complete⟩ := readerScanComplete api a funcs helpers flags
    0#usize 0#usize seen [] start scanned
  refine ⟨funcs, readFuncs, pairs, complete.noDuplicateFunctions, complete.noDuplicateHelpers,
    ?_, ?_, complete.witnesses⟩
  · intro j fn label atJ
    exact complete.covered j fn label (List.getElem?_eq_some_iff.mp atJ.1).1 atJ
  · apply allHelperPositions pairs helpers.val.length complete.noDuplicateHelpers
    · exact complete.count.symm.trans (congrArg UScalar.val count)
    · intro j k pair
      obtain ⟨_, _, helper, _, index, _, _⟩ := complete.witnesses j k pair
      exact (List.getElem?_eq_some_iff.mp index).1

end ReaderCoverage

/-- Compose the two wire boundaries with the bus prelude. The header shifts
the reader's offsets by its actual byte length. The server sees the
unshifted argument and result regions. -/
theorem frameAgreement (method : Method) (resultAt : Usize)
    (script bus arguments answer : List U8) (layout : PayloadBoundary method resultAt)
    (run : FrameObservations method resultAt script bus arguments answer) :
    FrameAgreement method resultAt script bus arguments answer := by
  obtain ⟨low, high, _, _, argBytes, resultBytes, argsWidth, resultWidth, resultAtEq, totalEq⟩ := layout
  obtain ⟨busWidth, ⟨rest, rfl⟩, compared, returned⟩ := run
  have splitAt : method.push_header.val.length + resultAt.val - method.push_header.val.length =
      resultAt.val := by omega
  have prefixBytes : bus.take resultAt.val = method.method_id.val ++ arguments := by
    rw [List.append_assoc] at compared
    rw [List.take_append, (List.take_eq_self_iff _).mpr (by omega), splitAt,
      List.take_append_of_le_length (by omega : resultAt.val ≤ bus.length)] at compared
    exact List.append_cancel_left compared
  have tailBytes : bus.drop resultAt.val = answer := by
    have enough : (bus.drop resultAt.val).length ≤ method.statement_len.val - resultAt.val := by
      simp [busWidth]
    simpa only [List.slice, (List.take_eq_self_iff _).mpr enough] using returned
  have idWidth : method.method_id.val.length = METHOD_ID_WIDTH.val := by
    rw [Array.length_eq, METHOD_ID_WIDTH]
  have argsLength := congrArg List.length prefixBytes
  simp only [List.length_take, List.length_append, min_eq_left (by omega : resultAt.val ≤ bus.length),
    idWidth] at argsLength
  have resultLength := congrArg List.length tailBytes
  simp only [List.length_drop, busWidth] at resultLength
  have argsEq : arguments.length = argBytes := by omega
  have answerEq : answer.length = resultBytes := by omega
  refine ⟨?_, argsEq ▸ argsWidth, answerEq ▸ resultWidth, ?_⟩
  · rw [← List.take_append_drop resultAt.val bus, prefixBytes, tailBytes]
  · have difference : method.push_header.val.length + method.statement_len.val -
        (method.push_header.val.length + resultAt.val) = method.statement_len.val - resultAt.val := by omega
    rw [List.slice, List.append_assoc, List.drop_append, splitAt, List.drop_eq_nil_of_le (by omega), List.nil_append,
      List.drop_append_of_le_length (by omega : resultAt.val ≤ bus.length), difference]
    rw [List.take_append_of_le_length (by rw [List.length_drop, busWidth])]
    exact returned

end Wire
