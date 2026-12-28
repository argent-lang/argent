import BackendSpec
import ReaderProof

open Aeneas Aeneas.Std Aeneas.Std.WP Validator ReaderProof
open Validator.check.backend

namespace Backend

private theorem post {m : Result α} {x : α} {P : α → Prop}
    (h : m = .ok x) (spec : m ⦃ y => P y ⦄) : P x := by
  simpa only [h, spec_ok] using spec

private theorem addVal {x y z : Usize} (h : (x + y : Result Usize) = .ok z) :
    z.val = x.val + y.val := by
  have spec := UScalar.add_equiv x y
  rw [h] at spec
  exact spec.2.1

private theorem advance {i j : Usize} (h : (i + 1#usize : Result Usize) = .ok j) :
    j.val = i.val + 1 := by
  simpa using addVal h

private theorem rejectIf {p : Prop} [Decidable p] {bad : Err} {x : α}
    {rest : Result (core.result.Result α Err)}
    (h : (if p then .ok (.Err bad) else rest) = .ok (.Ok x)) :
    ¬ p ∧ rest = .ok (.Ok x) := by
  by_cases hp : p <;> simp_all

private theorem guardEqual {left right : Usize} {bad : Err} {x : α}
    {rest : Result (core.result.Result α Err)}
    (h : (if left != right then .ok (.Err bad) else rest) = .ok (.Ok x)) :
    left = right ∧ rest = .ok (.Ok x) := by
  obtain ⟨same, accepted⟩ := rejectIf h
  exact ⟨UScalar.eq_of_val_eq (by simpa using same), accepted⟩

private theorem guardFalse {α Err : Type*} {test : Result Bool} {bad : Err} {x : α}
    {rest : Result (core.result.Result α Err)}
    (h : Aeneas.Std.bind test (fun b => if b then .ok (.Err bad) else rest) = .ok (.Ok x)) :
    test = .ok false ∧ rest = .ok (.Ok x) := by
  obtain ⟨b, compared, accepted⟩ := bindOk h
  cases b <;> simp_all

private theorem guardTrue {α Err : Type*} {test : Result Bool} {bad : Err} {x : α}
    {rest : Result (core.result.Result α Err)}
    (h : Aeneas.Std.bind test (fun b => if b then rest else .ok (.Err bad)) = .ok (.Ok x)) :
    test = .ok true ∧ rest = .ok (.Ok x) := by
  obtain ⟨b, compared, accepted⟩ := bindOk h
  cases b <;> simp_all

private theorem byteNe {x y : Slice U8}
    (h : core.cmp.impls.PartialEqShared.ne
      (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) x y = .ok false) : x = y := by
  change (do let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 x y
             Result.ok (!b)) = .ok false at h
  obtain ⟨b, compared, negated⟩ := bindOk h
  cases b
  · simp at negated
  · exact byteEq x y compared

private theorem digestEq {x y : Digest}
    (h : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 x y = .ok true) : x = y := by
  have eq := byteEq x.to_slice y.to_slice (by
    simpa only [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq,
      Slice.length, Array.val_to_slice] using h)
  exact Aeneas.Std.Array.ext x y (by simpa only [Array.val_to_slice] using congrArg Slice.val eq)

private theorem digestNe {x y : Digest}
    (h : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 x y = .ok false) : x = y := by
  obtain ⟨b, checked, negated⟩ := bindOk h
  cases b
  · simp at negated
  · exact digestEq checked

private theorem span {n offset len stop : Usize}
    (h : check.frames.checked_span_end n offset len = .ok (some stop)) :
    stop.val = offset.val + len.val ∧ stop.val ≤ n.val := by
  unfold check.frames.checked_span_end at h
  split at h
  · simp at h
  · rename_i inBounds
    obtain ⟨remaining, sub, h⟩ := bindOk h
    have subEq := (post sub (Usize.sub_spec (Nat.le_of_not_gt inBounds))).1
    change ¬ n.val < offset.val at inBounds
    split at h
    · simp at h
    · rename_i fits
      change ¬ remaining.val < len.val at fits
      obtain ⟨stop', added, h⟩ := bindOk h
      cases Option.some.inj (Result.ok_injective h)
      have shape := addVal added
      exact ⟨shape, by omega⟩

private theorem sameFrame {left right : check.frames.CompiledFrame}
    (bytes : left.bytecode = right.bytecode) (offset : left.offset = right.offset)
    (len : left.len = right.len) : left = right := by
  cases left
  cases right
  simp_all

open core.slice.index in
private theorem takeBytes {xs out : Slice U8} {n : Usize} (inside : n.val ≤ xs.val.length)
    (h : Slice.index (SliceIndexRangeToUsizeSlice U8) xs ⟨n⟩ = .ok out) :
    out.val = xs.val.take n.val := by
  rw [Slice.index_SliceIndexRangeToUsizeSliceInst] at h
  have spec := post h (SliceIndexRangeToUsizeSlice.index.step_spec ⟨n⟩ xs (by exact inside))
  simpa [List.slice] using spec.1

open core.slice.index in
private theorem dropBytes {xs out : Slice U8} {n : Usize} (inside : n.val ≤ xs.val.length)
    (h : Slice.index (SliceIndexRangeFromUsizeSlice U8) xs ⟨n⟩ = .ok out) :
    out.val = xs.val.drop n.val := by
  rw [Slice.index_SliceIndexRangeFromUsizeSliceInst] at h
  exact (post h (SliceIndexRangeFromUsizeSlice.index.step_spec ⟨n⟩ xs inside)).1

open core.slice.index in
private theorem rangeBytes {xs out : Slice U8} {start stop : Usize}
    (ordered : start.val ≤ stop.val) (inside : stop.val ≤ xs.val.length)
    (h : Slice.index (SliceIndexRangeUsizeSlice U8) xs ⟨start, stop⟩ = .ok out) :
    out.val = xs.val.slice start.val stop.val := by
  rw [Slice.index_SliceIndexRangeUsizeSliceInst] at h
  exact (post h (SliceIndexRangeUsizeSlice.index.step_spec ⟨start, stop⟩ xs ordered inside)).1

private theorem pathBytes {path label : Slice U8} (h : source_path path label = .ok true) :
    path.val = [115#u8, 105#u8, 108#u8, 47#u8] ++ label.val ++ [46#u8, 115#u8, 105#u8, 108#u8] := by
  unfold source_path at h
  simp only [lift, bind_ok] at h
  obtain ⟨minLen, added, h⟩ := bindOk h
  have len : minLen.val = 8 := by simpa using addVal added
  split at h
  · simp at h
  · rename_i enough
    obtain ⟨stop, sub, h⟩ := bindOk h
    have room : 8 ≤ path.val.length := by
      change ¬ path.val.length < minLen.val at enough
      omega
    have stopVal : stop.val = path.val.length - 4 := by
      exact (post sub (Usize.sub_spec (show 4 ≤ path.val.length by omega))).1
    obtain ⟨dir, dirRead, h⟩ := bindOk h
    obtain ⟨sameDir, dirEq, h⟩ := bindOk h
    cases sameDir <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
    · simp at h
    obtain ⟨middle, middleRead, h⟩ := bindOk h
    obtain ⟨sameMiddle, middleEq, h⟩ := bindOk h
    cases sameMiddle <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
    · simp at h
    obtain ⟨ext, extRead, h⟩ := bindOk h
    have first := takeBytes (h := dirRead) (by change 4 ≤ path.val.length; omega)
    have center := rangeBytes (h := middleRead)
      (by change 4 ≤ stop.val; omega) (by omega)
    have last := dropBytes (show stop.val ≤ path.val.length by omega) extRead
    rw [byteEq _ _ dirEq] at first
    rw [byteEq _ _ middleEq] at center
    rw [byteEq _ _ h] at last
    change [115#u8, 105#u8, 108#u8, 47#u8] = path.val.take 4 at first
    change label.val = (path.val.drop 4).take (stop.val - 4) at center
    change [46#u8, 115#u8, 105#u8, 108#u8] = path.val.drop stop.val at last
    rw [first, center, last, ← List.take_add, show 4 + (stop.val - 4) = stop.val by omega]
    exact (List.take_append_drop stop.val path.val).symm

private theorem matchFrame {receipt : Receipt} {pre post : Slice U8} {hash : Digest}
    (h : matches_frame receipt pre post hash = .ok true) :
    receipt.prefix = pre ∧ receipt.suffix = post ∧ receipt.hash = hash := by
  unfold matches_frame at h
  obtain ⟨prefixEq, comparedPrefix, h⟩ := bindOk h
  cases prefixEq <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
  · simp at h
  obtain ⟨suffixEq, comparedSuffix, h⟩ := bindOk h
  cases suffixEq <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
  · simp at h
  exact ⟨byteEq _ _ comparedPrefix, byteEq _ _ comparedSuffix, digestEq h⟩


section Context

variable {A S E P ActorId Err : Type*}
variable (sil : ast.Sil A S E) (copyId : core.marker.Copy ActorId)
  (api : Products P ActorId Err E) (a : A) (products : P) (id : ActorId)

-- At each position the generated count describes all fields already read.
private theorem fieldsLoop (index generated : Usize) {fields : Usize}
    (bound : generated.val ≤ index.val)
    (seen : ∀ i : Usize, i.val < index.val →
      api.physical_field_is_generated products id i = .ok (.Ok (some (decide (i.val < generated.val)))))
    (h : context_fields_loop api index products id generated = .ok (.Ok fields)) :
    LeadingFields api products id fields.val := by
  rw [context_fields_loop.eq_def] at h
  obtain ⟨field, observed, h⟩ := bindOk h
  cases field with
  | Err error => simp at h
  | Ok field =>
    cases field with
    | none =>
      cases core.result.Result.Ok.inj (Result.ok_injective h)
      exact ⟨index, bound, observed, seen⟩
    | some flag =>
      cases flag with
      | false =>
        simp only [Bool.false_eq_true, ite_false] at h
        obtain ⟨next, step, h⟩ := bindOk h
        have nextVal := advance step
        apply fieldsLoop next generated (by omega) _ h
        intro i hi
        by_cases previous : i.val < index.val
        · exact seen i previous
        · have same : i = index := UScalar.eq_of_val_eq (by omega)
          subst i
          simpa [show ¬ index.val < generated.val by omega] using observed
      | true =>
        simp only [ite_true] at h
        split at h
        · rename_i same
          subst generated
          obtain ⟨generated, generatedStep, h⟩ := bindOk h
          obtain ⟨next, indexStep, h⟩ := bindOk h
          have generatedVal := advance generatedStep
          have nextVal := advance indexStep
          apply fieldsLoop next generated (by omega) _ h
          intro i hi
          by_cases previous : i.val < index.val
          · simpa [previous, show i.val < generated.val by omega] using seen i previous
          · have same : i = index := UScalar.eq_of_val_eq (by omega)
            subst i
            simpa [show index.val < generated.val by omega] using observed
        · simp at h
termination_by Usize.max - index.val
decreasing_by
  all_goals
    have maxBound : next.val ≤ Usize.max := by scalar_tac
    omega

private theorem dropRead {xs : List α} {i : Nat} {x : α} (read : xs[i]? = some x) :
    xs.drop i = x :: xs.drop (i + 1) := by
  obtain ⟨bound, eq⟩ := List.getElem?_eq_some_iff.mp read
  rw [List.drop_eq_getElem_cons bound, eq]

private theorem pushed {v next : alloc.vec.Vec U8} {b : U8}
    (h : v.push b = .ok next) : next.val = v.val ++ [b] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · obtain rfl := Result.ok_injective h
    simp [alloc.vec.Vec.from_val]
  · simp at h

private theorem literalLoop (leaves : Slice E) (i : Usize) (acc out : alloc.vec.Vec U8)
    (h : ast.bytes_loop sil a leaves acc i = .ok (some out)) :
    ∃ bytes, out.val = acc.val ++ bytes ∧
      List.Forall₂ (fun leaf byte => sil.expr a leaf = .ok (.Byte byte)) (leaves.val.drop i.val) bytes := by
  rw [ast.bytes_loop.eq_def] at h
  dsimp only at h
  split at h
  · obtain ⟨leaf, read, h⟩ := bindOk h
    obtain ⟨node, interpreted, h⟩ := bindOk h
    cases node <;> try (solve | simp at h)
    rename_i byte
    obtain ⟨nextAcc, added, h⟩ := bindOk h
    obtain ⟨next, step, h⟩ := bindOk h
    have nextVal := advance step
    obtain ⟨bytes, output, rest⟩ := literalLoop leaves next nextAcc out h
    rw [dropRead (sliceIndex read), ← nextVal]
    exact ⟨byte :: bytes, by rw [output, pushed added]; simp, .cons interpreted rest⟩
  · rename_i done
    change ¬ i.val < leaves.val.length at done
    cases Option.some.inj (Result.ok_injective h)
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_gt done)]
    exact ⟨[], by simp, .nil⟩
termination_by leaves.val.length - i.val
decreasing_by
  have bound := (List.getElem?_eq_some_iff.mp (sliceIndex read)).choose
  omega

private theorem literal {expr : E} {payload : alloc.vec.Vec U8}
    (h : ast.bytes sil a expr = .ok (some payload)) :
    ∃ size leaves, sil.expr a expr = .ok (.Array (.FixedBytes size) leaves) ∧
      size.val = payload.val.length ∧
      List.Forall₂ (fun leaf byte => sil.expr a leaf = .ok (.Byte byte)) leaves.val payload.val := by
  unfold ast.bytes at h
  obtain ⟨node, read, h⟩ := bindOk h
  cases node <;> dsimp only at h <;> try (solve | simp at h)
  rename_i ty leaves
  cases ty <;> dsimp only at h <;> try (solve | simp at h)
  rename_i size
  split at h
  · simp at h
  · rename_i sized
    obtain ⟨bytes, result, content⟩ := literalLoop sil a leaves 0#usize _ payload h
    have payloadEq : payload.val = bytes := by
      simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.from_val] using result
    have allBytes : List.Forall₂ (fun leaf byte => sil.expr a leaf = .ok (.Byte byte)) leaves.val bytes := by
      simpa using content
    refine ⟨size, leaves, read, ?_, payloadEq ▸ allBytes⟩
    rw [payloadEq, ← allBytes.length_eq]
    simp at sized
    exact sized

private theorem fullVec {v : alloc.vec.Vec U8} {out : Slice U8}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) v () = .ok out) :
    out.val = v.val := by
  have same : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) v () = .ok v.deref := by
    simp [alloc.vec.Vec.index, alloc.vec.Vec.deref]
    apply Slice.ext
    simp [alloc.vec.Vec.val]
  have eq : out = v.deref := Result.ok_injective (h.symm.trans same)
  have bytes := congrArg Slice.val eq
  simpa only [alloc.vec.Vec.deref, Slice.from_val] using bytes

-- The reads below preserve the identity of the argument and its exact push.
private theorem pushSound (script : Slice U8) (offset i : Usize) {next : Usize}
    (h : context_push_end sil copyId api a products id script offset i = .ok (some next)) :
    ∃ bytes, EncodedArg sil api a products id i bytes ∧ next.val = offset.val + bytes.length ∧
      next.val ≤ script.val.length ∧ script.val.slice offset.val next.val = bytes := by
  unfold context_push_end at h
  obtain ⟨_ | arg, argRead, h⟩ := bindOk h
  · simp at h
  obtain ⟨_ | payload, payloadRead, h⟩ := bindOk h
  · simp at h
  obtain ⟨_ | push, pushRead, h⟩ := bindOk h
  · simp at h
  obtain ⟨_ | stop, stopRead, h⟩ := bindOk h
  · simp at h
  obtain ⟨range, rangeRead, h⟩ := bindOk h
  obtain ⟨encoded, encodedRead, h⟩ := bindOk h
  obtain ⟨same, compared, h⟩ := bindOk h
  cases same <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
  · simp at h
  cases Option.some.inj (Result.ok_injective h)
  obtain ⟨atEnd, inBounds⟩ := span stopRead
  obtain ⟨size, leaves, tree, sized, content⟩ := literal sil a payloadRead
  have exactRange := rangeBytes (h := rangeRead) (by omega) inBounds
  rw [byteEq _ _ compared, fullVec encodedRead] at exactRange
  exact ⟨push.val, ⟨arg, size, leaves, payload, push, argRead, tree, sized, content, pushRead, rfl⟩,
    atEnd, inBounds, exactRange.symm⟩

private theorem sliceJoin (bytes : List U8) {start mid stop : Nat}
    (lo : start ≤ mid) (hi : mid ≤ stop) :
    bytes.slice start mid ++ bytes.slice mid stop = bytes.slice start stop := by
  unfold List.slice
  conv_rhs => rw [show stop - start = (mid - start) + (stop - mid) by omega, List.take_add, List.drop_drop]
  rw [show start + (mid - start) = mid by omega]

private theorem sliceTake (bytes : List U8) {start stop limit : Nat} (inside : stop ≤ limit) :
    (bytes.take limit).slice start stop = bytes.slice start stop := by
  simp [List.slice, List.drop_take, List.take_take, Nat.min_eq_left (show stop - start ≤ limit - start by omega)]

-- The accumulated chunks occupy one contiguous segment of the state span.
private theorem cutLoop (script : Slice U8) (fields i offset : Usize) {cut : Usize}
    (room : offset.val ≤ script.val.length)
    (h : context_cut_loop sil copyId api a products id script offset fields i = .ok (some cut)) :
    ∃ pushes : List (List U8),
      pushes.length = fields.val - i.val ∧ cut.val = offset.val + pushes.flatten.length ∧
      cut.val ≤ script.val.length ∧ script.val.slice offset.val cut.val = pushes.flatten ∧
      ∀ j : Usize, i.val ≤ j.val → ∀ push, pushes[j.val - i.val]? = some push →
        EncodedArg sil api a products id j push := by
  rw [context_cut_loop.eq_def] at h
  split at h
  · rename_i live
    change i.val < fields.val at live
    obtain ⟨result, checked, h⟩ := bindOk h
    cases result with
    | none => simp at h
    | some next =>
      obtain ⟨nextIndex, step, h⟩ := bindOk h
      have nextVal := advance step
      obtain ⟨head, argument, endHead, within, headBytes⟩ :=
        pushSound sil copyId api a products id script offset i checked
      obtain ⟨tail, tailLen, atEnd, inBounds, tailBytes, ordered⟩ :=
        cutLoop script fields nextIndex next within h
      refine ⟨head :: tail, ?_, ?_, inBounds, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · simp only [List.flatten_cons, List.length_append]
        omega
      · rw [List.flatten_cons, ← headBytes, ← tailBytes, sliceJoin _ (by omega) (by omega)]
      · intro j hj push read
        by_cases first : j = i
        · subst j
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at read
          exact read ▸ argument
        · have later : i.val < j.val := by
            by_contra! le
            exact first (UScalar.eq_of_val_eq (by omega))
          apply ordered j (by omega) push
          rw [show j.val - i.val = (j.val - nextIndex.val) + 1 by omega] at read
          exact read
  · rename_i done
    change ¬ i.val < fields.val at done
    cases Option.some.inj (Result.ok_injective h)
    refine ⟨[], ?_, by simp, room, by simp [List.slice], ?_⟩
    · simpa using Nat.sub_eq_zero_of_le (Nat.le_of_not_gt done)
    · simp
termination_by fields.val - i.val
decreasing_by omega

end Context

/-- Inserting the original state bytes after the receipt's cut reconstructs
the backend script byte-for-byte, in both the base and concrete context cases. -/
theorem receipt_reassembles {A S E P ActorId Err : Type*}
    {sil : ast.Sil A S E} {api : Products P ActorId Err E} {a : A}
    {products : P} {id : ActorId} {label pre post : Slice U8} {base : Compiled}
    {embedded : Embedded} {receipt : Receipt} {context : Option Compiled}
    (baseBound : BaseBinding api products base embedded receipt pre post)
    (bound : ContextBinding sil api a products id label pre post receipt context) :
    let frame := (context.map Compiled.frame).getD base.frame
    ∃ cut : Nat, cut ≤ stateEnd frame ∧
      receipt.prefix.val ++ frame.bytecode.val.slice cut (stateEnd frame) ++ receipt.suffix.val =
        frame.bytecode.val := by
  have rebuild {frame : check.frames.CompiledFrame} {cut : Nat} (ordered : cut ≤ stateEnd frame)
      (preEq : receipt.prefix.val = frame.bytecode.val.take cut)
      (postEq : receipt.suffix.val = frame.bytecode.val.drop (stateEnd frame)) :
      receipt.prefix.val ++ frame.bytecode.val.slice cut (stateEnd frame) ++ receipt.suffix.val =
        frame.bytecode.val := by
    rw [preEq, postEq, List.slice, ← List.take_add, Nat.add_sub_of_le ordered]
    exact List.take_append_drop _ _
  obtain ⟨suffixEq, _, shape⟩ := bound
  cases context with
  | none =>
    obtain ⟨_, prefixEq⟩ := shape
    have ordered : base.frame.offset.val ≤ stateEnd base.frame := Nat.le_add_right _ _
    exact ⟨base.frame.offset.val, ordered,
      rebuild ordered (prefixEq ▸ baseBound.prefixBytes) (suffixEq ▸ baseBound.suffix)⟩
  | some concrete =>
    obtain ⟨_, _, _, _, postEq, cut, _, _, _, ordered, preEq, _, _⟩ := shape
    exact ⟨cut, ordered, rebuild ordered preEq (suffixEq ▸ postEq)⟩

private theorem checkedActor {A S E P ActorId Err : Type*}
    (sil : ast.Sil A S E) (copyId : core.marker.Copy ActorId)
    (api : Products P ActorId Err E) (a : A) (products : P) (id : ActorId) (key : Str)
    {found : Usize}
    (h : check_actor sil copyId api a products id key = .ok (.Ok found)) :
    ∃ flag, found.val = (if flag then 1 else 0) ∧ ActorBinding sil api a products id key flag := by
  unfold check_actor at h
  obtain ⟨_ | base, readBase, h⟩ := bindOk h
  · simp at h
  obtain ⟨_ | embedded, readEmbedded, h⟩ := bindOk h
  · simp at h
  obtain ⟨_ | link, readLink, h⟩ := bindOk h
  · simp at h
  obtain ⟨_ | receipt, readReceipt, h⟩ := bindOk h
  · simp at h
  obtain ⟨label, readLabel, h⟩ := bindOk h
  obtain ⟨cmpBaseName, h⟩ := guardFalse h
  obtain ⟨cmpLink, h⟩ := guardFalse h
  obtain ⟨cmpActor, h⟩ := guardFalse h
  obtain ⟨cmpContract, h⟩ := guardFalse h
  obtain ⟨cmpPath, h⟩ := guardTrue h
  obtain ⟨_ | endBase, readEndBase, h⟩ := bindOk h
  · simp at h
  obtain ⟨pre, readPre, h⟩ := bindOk h
  obtain ⟨post, readPost, h⟩ := bindOk h
  obtain ⟨baseHash, readBaseHash, h⟩ := bindOk h
  obtain ⟨cmpBytecode, h⟩ := guardFalse h
  obtain ⟨sameOffset, h⟩ := guardEqual h
  obtain ⟨sameLength, h⟩ := guardEqual h
  obtain ⟨cmpTemplateHash, h⟩ := guardFalse h
  obtain ⟨cmpSilHash, h⟩ := guardFalse h
  obtain ⟨result, readFields, h⟩ := bindOk h
  cases result with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at h
  | Ok fields =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨sameFields, h⟩ := guardEqual h
    have generated := fieldsLoop api products id 0#usize 0#usize (by simp) (by simp) readFields
    rw [← sameFields] at generated
    obtain ⟨baseEnd, baseInside⟩ := span readEndBase
    change endBase.val ≤ base.frame.bytecode.val.length at baseInside
    have baseStart : base.frame.offset.val ≤ base.frame.bytecode.val.length := by omega
    have baseSuffix := dropBytes baseInside readPost
    have embeddedHash := digestNe cmpTemplateHash
    have silHash := digestNe cmpSilHash
    have baseBound : BaseBinding api products base embedded receipt pre post := by
      refine ⟨?_, ?_, takeBytes baseStart readPre, ?_, embeddedHash ▸ readBaseHash,
        silHash.trans embeddedHash.symm⟩
      · exact sameFrame (byteNe cmpBytecode) sameOffset sameLength
      · simpa only [stateEnd, ← baseEnd] using baseInside
      · simpa only [stateEnd, ← baseEnd] using baseSuffix
    obtain ⟨context, readContext, h⟩ := bindOk h
    have bindActor (contextOk : ContextBinding sil api a products id label pre post receipt context) :
        ActorBinding sil api a products id key context.isSome := by
      have abiLink := byteNe cmpLink
      refine ⟨label, base, embedded, receipt, pre, post, context, readLabel, readBase, readEmbedded,
        readReceipt, abiLink ▸ readLink, byteNe cmpBaseName,
        byteNe cmpActor, byteNe cmpContract,
        pathBytes cmpPath, baseBound, generated, readContext, rfl, contextOk⟩
    split at h
    · rename_i zero
      obtain ⟨missing, h⟩ := rejectIf h
      cases context with
      | some _ => exact (missing rfl).elim
      | none =>
        obtain ⟨matched, h⟩ := guardTrue h
        obtain ⟨prefixEq, suffixEq, hashEq⟩ := matchFrame matched
        have foundZero := core.result.Result.Ok.inj (Result.ok_injective h)
        exact ⟨false, by simp [← foundZero], bindActor
          ⟨suffixEq, by simpa only [prefixEq, suffixEq, hashEq] using readBaseHash,
            by rw [sameFields, zero]; rfl, prefixEq⟩⟩
    · rename_i nonzero
      cases context with
      | none => simp at h
      | some compiled =>
        obtain ⟨_ | stop, readStop, h⟩ := bindOk h
        · simp at h
        obtain ⟨suffix, readSuffix, h⟩ := bindOk h
        obtain ⟨cmpName, h⟩ := guardFalse h
        obtain ⟨common, readCommon, h⟩ := bindOk h
        obtain ⟨cmpPrefix, h⟩ := guardFalse h
        obtain ⟨cmpSuffix, h⟩ := guardFalse h
        obtain ⟨stateBytes, readState, h⟩ := bindOk h
        obtain ⟨_ | cut, readCut, h⟩ := bindOk h
        · simp at h
        obtain ⟨finalPrefix, readFinalPrefix, h⟩ := bindOk h
        obtain ⟨hash, readHash, h⟩ := bindOk h
        obtain ⟨matched, h⟩ := guardTrue h
        have foundOne := core.result.Result.Ok.inj (Result.ok_injective h)
        obtain ⟨prefixEq, suffixEq, hashEq⟩ := matchFrame matched
        obtain ⟨stopVal, stopBound⟩ := span readStop
        change stop.val ≤ compiled.frame.bytecode.val.length at stopBound
        have stateRepr := takeBytes stopBound readState
        have stateLength : stateBytes.val.length = stop.val := by
          rw [stateRepr, List.length_take, Nat.min_eq_left stopBound]
        have startBound : compiled.frame.offset.val ≤ stateBytes.val.length := by omega
        obtain ⟨pushes, length, cutVal, cutBound, content, arguments⟩ :=
          cutLoop sil copyId api a products id stateBytes fields 0#usize compiled.frame.offset startBound readCut
        rw [stateRepr, sliceTake _ (by omega)] at content
        have preEq := byteNe cmpPrefix
        have postEq := byteNe cmpSuffix
        have pos : 0 < receipt.context_fields.val := by
          rw [sameFields]
          exact Nat.pos_of_ne_zero (fun z => nonzero (UScalar.eq_of_val_eq z))
        refine ⟨true, by simp [← foundOne], bindActor ⟨suffixEq.trans postEq, ?_, ?_⟩⟩
        · simpa only [prefixEq, suffixEq, hashEq] using readHash
        · refine ⟨pos, byteNe cmpName, by simpa only [stateEnd, ← stopVal] using stopBound,
            preEq ▸ takeBytes (by omega) readCommon, ?_, cut.val, pushes, by simpa [sameFields] using length,
            cutVal, by simpa only [stateEnd, ← stopVal, ← stateLength] using cutBound, ?_, content, ?_⟩
          · rw [← postEq, stateEnd, ← stopVal]
            exact dropBytes stopBound readSuffix
          · rw [prefixEq]
            exact takeBytes (by omega) readFinalPrefix
          · intro i push read
            exact arguments i (by simp) push (by simpa using read)

section Coverage

variable {A S E M ActorId Err Entry Resolved P : Type*}
variable (sil : ast.Sil A S E) (modelApi : check.Model M ActorId Err Entry Resolved)
  (api : Products P ActorId Err E) (a : A) (model : M) (products : P)

private theorem actorAt (i : Usize) {found : Usize}
    (h : check_actor_at sil modelApi api a model products i = .ok (.Ok found)) :
    ∃ id key flag, modelApi.actor model i = .ok (some (id, key)) ∧
      found.val = (if flag then 1 else 0) ∧ ActorBinding sil api a products id key flag := by
  unfold check_actor_at at h
  obtain ⟨_ | actor, readActor, h⟩ := bindOk h
  · simp at h
  obtain ⟨id, key⟩ := actor
  obtain ⟨flag, weight, binding⟩ := checkedActor sil modelApi.coremarkerCopyInst api a products id key h
  exact ⟨id, key, flag, readActor, weight, binding⟩

-- The count is derived from the same list that witnesses actor coverage.
private theorem actorsLoop (count acc index : Usize) {total : Usize}
    (h : check_actors_loop sil modelApi api a model products count acc index = .ok (.Ok total)) :
    ∃ contexts : List Bool, contexts.length = count.val - index.val ∧
      total.val = acc.val + contexts.count true ∧
      ∀ i : Usize, index.val ≤ i.val → i.val < count.val →
        ∃ id key flag, modelApi.actor model i = .ok (some (id, key)) ∧
          contexts[i.val - index.val]? = some flag ∧ ActorBinding sil api a products id key flag := by
  rw [check_actors_loop.eq_def] at h
  split at h
  · rename_i live
    change index.val < count.val at live
    obtain ⟨result, checked, h⟩ := bindOk h
    cases result with
    | Err _ => simp at h
    | Ok found =>
      obtain ⟨nextAcc, added, h⟩ := bindOk h
      obtain ⟨next, step, h⟩ := bindOk h
      have nextVal := advance step
      obtain ⟨id, key, flag, readActor, weight, binding⟩ := actorAt sil modelApi api a model products index checked
      obtain ⟨tail, size, tailCount, covers⟩ := actorsLoop count nextAcc next h
      refine ⟨flag :: tail, ?_, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · rw [tailCount, addVal added, weight]
        cases flag <;> simp [Nat.add_assoc, Nat.add_comm]
      · intro i after within
        by_cases first : i = index
        · subst i
          exact ⟨id, key, flag, readActor, by simp, binding⟩
        · have strictlyAfter : index.val < i.val := by
            by_contra! le
            exact first (UScalar.eq_of_val_eq (by omega))
          obtain ⟨id, key, flag', atActor, indexed, holds⟩ := covers i (by omega) within
          refine ⟨id, key, flag', atActor, ?_, holds⟩
          rw [show i.val - index.val = (i.val - next.val) + 1 by omega]
          exact indexed
  · rename_i done
    change ¬ index.val < count.val at done
    cases core.result.Result.Ok.inj (Result.ok_injective h)
    exact ⟨[], by simp [show count.val ≤ index.val by omega], by simp, fun _ _ _ => by omega⟩
termination_by count.val - index.val
decreasing_by omega

/-- Backend success binds every selected actor and checked context to the
artifact's exact contract identity, bytecode, span and template receipt. -/
theorem sound (h : check.backend.check sil modelApi api a model products = .ok (.Ok ())) :
    Verified sil modelApi api a model products := by
  unfold check.backend.check at h
  obtain ⟨app, readApp, h⟩ := bindOk h
  obtain ⟨counts, readCounts, h⟩ := bindOk h
  obtain ⟨baseCount, h⟩ := guardEqual h
  obtain ⟨actorCount, h⟩ := guardEqual h
  obtain ⟨contractCount, h⟩ := guardEqual h
  obtain ⟨receiptCount, h⟩ := guardEqual h
  obtain ⟨result, scanned, h⟩ := bindOk h
  cases result with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at h
  | Ok total =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨contextCount, h⟩ := guardEqual h
    obtain ⟨requestCount, _⟩ := guardEqual h
    obtain ⟨flags, size, count, covered⟩ :=
      actorsLoop sil modelApi api a model products app.actor_count 0#usize 0#usize scanned
    refine ⟨app, counts, flags, readApp, readCounts, baseCount,
      actorCount, contractCount, receiptCount,
      by simpa using size, by simpa [contextCount] using count, ?_, ?_⟩
    · exact requestCount.trans contextCount.symm
    · intro i within
      simpa using covered i (by simp) within

end Coverage

end Backend
