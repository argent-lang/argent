import ObservedSpec
import ReaderProof

open Aeneas Aeneas.Std Aeneas.Std.WP Validator ReaderProof Result
open Validator.check.observe (Field Group Input Layout Output Range Selection Side Slot Slotted Syntax Template)

namespace Observed

variable {A S E : Type*}

-- Expose one successful option or boolean guard from a generated bind.
local macro "read_some " value:ident ", " read:ident " at " h:ident : tactic => do
  let loc ← `(Lean.Parser.Tactic.locationHyp| $h:term)
  `(tactic| (
    obtain ⟨candidate, $read, $h⟩ := bindOk $h
    rcases candidate with _ | $value:ident
    · simp at $(⟨loc.raw⟩)
    try dsimp only at $(⟨loc.raw⟩)))
local macro "read_true " read:ident " at " h:ident : tactic => do
  let loc ← `(Lean.Parser.Tactic.locationHyp| $h:term)
  `(tactic| (
    obtain ⟨passed, $read, $h⟩ := bindOk $h
    cases passed
    case false => simp at $(⟨loc.raw⟩)
    case' true => simp only [Bool.true_eq, ↓reduceIte] at $(⟨loc.raw⟩)))

private theorem someEq {x y : α} (h : Result.ok (some x) = .ok (some y)) : x = y :=
  Option.some.inj (Result.ok_injective h)

private theorem addVal {i n j : Usize} (h : (i + n : Result Usize) = .ok j) :
    j.val = i.val + n.val := by
  have value := UScalar.add_equiv i n
  rw [h] at value
  exact value.2.1

private theorem addOne {i j : Usize} (h : (i + 1#usize : Result Usize) = .ok j) :
    j.val = i.val + 1 := by simpa using addVal h

private theorem addThree {i j : Usize} (h : (i + 3#usize : Result Usize) = .ok j) :
    j.val = i.val + 3 := by simpa using addVal h

private theorem atIndex {body : Slice S} {i : Usize} {stmt : S}
    (h : check.observe.at body i = .ok (some stmt)) : body.val[i.val]? = some stmt := by
  unfold check.observe.at at h
  dsimp only at h
  split at h
  · obtain ⟨value, read, h⟩ := bindOk h
    rw [someEq h] at read
    exact sliceIndex read
  · simp at h

private theorem indexInBounds {items : List α} {index : Nat} {item : α}
    (h : items[index]? = some item) : index < items.length :=
  (List.getElem?_eq_some_iff.mp h).choose

private theorem derefVal (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val :=
  Slice.from_val _ _

private theorem vecIndex {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok x) :
    v.val[i.val]? = some x := by
  change Slice.index_usize v.slice i = .ok x at h
  exact sliceIndex h

private theorem localRead (api : Syntax A S E) (a : A)
    {stmt : S} {ident ty : Slice U8} {value : E}
    (h : check.observe.let_value api a stmt ident ty = .ok (some value)) :
    Local api a stmt ident ty.val value := by
  unfold check.observe.let_value at h
  obtain ⟨node, stmtRead, h⟩ := bindOk h
  cases node <;> dsimp only at h <;> try (solve | simp at h)
  rename_i actual short init
  cases init with
  | none => simp at h
  | some rhs =>
    dsimp only at h
    read_some spelling, typeRead at h
    obtain ⟨full, modifiers⟩ := spelling
    read_true sameName at h
    read_true sameType at h
    split at h
    · rename_i zero
      obtain rfl := someEq h
      rw [byteEq _ _ sameName] at stmtRead
      exact ⟨short, full, stmtRead, by simpa only [zero] using typeRead,
        by
          have bytes := congrArg (fun (s : Slice U8) => s.val)
            (byteEq (alloc.vec.Vec.deref full) ty sameType)
          simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using bytes⟩
    · simp at h

private theorem identRead (sil : ast.Sil A S E) (a : A) {value : E} {ident : Slice U8}
    (h : ast.named sil a value ident = .ok true) : sil.expr a value = .ok (.Ident ident) := by
  unfold ast.named at h
  obtain ⟨node, read, h⟩ := bindOk h
  cases node <;> dsimp only at h <;> try (solve | simp at h)
  read_true equal at h
  simpa only [byteEq _ _ equal] using read

private theorem extendBytes {v out : alloc.vec.Vec U8} {s : Slice U8}
    (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = .ok out) :
    out.val = v.val ++ s.val := by
  unfold alloc.vec.Vec.extend_from_slice at h
  split at h
  · obtain ⟨copy, copied, h⟩ := bindOk h
    obtain ⟨_, read, same⟩ := specReturn (List.clone_spec
      (l := s.val) (clone := core.clone.CloneU8.clone) (by intros; rfl))
    obtain rfl := Result.ok_injective (copied.symm.trans read)
    obtain rfl := Result.ok_injective h
    rw [alloc.vec.Vec.from_val]
    rw [same.1]
  · simp at h

private theorem generatedBytes {stem suffix : Slice U8} {out : alloc.vec.Vec U8}
    (h : ast.generated stem suffix = .ok out) :
    out.val = bytes "gen__" ++ stem.val ++ suffix.val := by
  unfold ast.generated at h
  simp only [lift, bind_ok] at h
  obtain ⟨base, copied, h⟩ := bindOk h
  obtain ⟨middle, extended, last⟩ := bindOk h
  obtain ⟨_, read, same⟩ := specReturn
    (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 _ (by intros; rfl))
  obtain rfl := Result.ok_injective (copied.symm.trans read)
  rw [extendBytes last, extendBytes extended]
  exact congrArg (fun (s : Slice U8) => s.val ++ stem.val ++ suffix.val) same.symm

private theorem integerRead (sil : ast.Sil A S E) (a : A) {expr : E} {value : I64}
    (h : check.observe.integer sil a expr value = .ok true) :
    sil.expr a expr = .ok (.Int value) := by
  unfold check.observe.integer at h
  obtain ⟨node, read, h⟩ := bindOk h
  cases node <;> dsimp only at h <;> try (solve | simp at h)
  split at h
  · rename_i same
    simpa only [same] using read
  · simp at h

private theorem countSound (sil : ast.Sil A S E) (a : A) {expr : E} {side : Side}
    {covenant : Slice U8} (h : check.observe.count sil a expr side covenant = .ok true) :
    CountExpr sil a side covenant expr := by
  unfold check.observe.count at h
  obtain ⟨expected, opcode, h⟩ := bindOk h
  obtain ⟨node, read, h⟩ := bindOk h
  cases node <;> dsimp only at h <;> try (solve | simp at h)
  rename_i op args
  read_true same at h
  split at h
  · rename_i arity
    obtain ⟨arg, readArg, h⟩ := bindOk h
    have len : args.val.length = 1 := congrArg UScalar.val arity
    obtain ⟨onlyArg, singleton⟩ := List.length_eq_one_iff.mp len
    have readAt := sliceIndex readArg
    rw [singleton] at readAt
    have equal : onlyArg = arg := Option.some.inj readAt
    subst onlyArg
    refine ⟨op, args, arg, read, ?_, singleton, identRead sil a h⟩
    rw [byteEq _ _ same]
    cases side <;> exact congrArg (fun (s : Slice U8) => s.val) (Result.ok_injective opcode).symm
  · simp at h

private theorem countMinusSound (sil : ast.Sil A S E) (a : A) {expr : E}
    {side : Side} {covenant : Slice U8} {excluded : I64}
    (h : check.observe.count_minus sil a expr side covenant excluded = .ok true) :
    CountMinus sil a side covenant expr excluded := by
  unfold check.observe.count_minus at h
  unfold CountMinus
  split at h
  · rename_i zero
    rw [ite_eq_left zero]
    exact countSound sil a h
  · rename_i nonzero
    rw [ite_eq_right nonzero]
    obtain ⟨node, read, h⟩ := bindOk h
    cases node <;> dsimp only at h <;> try (solve | simp at h)
    rename_i op lhs rhs
    cases op <;> dsimp only at h <;> try (solve | simp at h)
    read_true count at h
    exact ⟨lhs, rhs, read, countSound sil a count, integerRead sil a h⟩

private theorem fixedCountSound (sil : ast.Sil A S E) (a : A) {body : Slice S}
    {side : Side} {covenant : Slice U8} {total start stop : Usize} {stmt : S}
    (readAt : check.observe.at body start = .ok (some stmt))
    (count : check.observe.fixed_count sil a stmt side covenant (UScalar.hcast .I64 total) = .ok true)
    (advanced : (start + 1#usize : Result Usize) = .ok stop) :
    FixedCountAt sil a body side covenant total start stop := by
  unfold check.observe.fixed_count at count
  obtain ⟨node, readStmt, count⟩ := bindOk count
  cases node <;> dsimp only at count <;> try (solve | simp at count)
  rename_i guard
  obtain ⟨expr, readExpr, count⟩ := bindOk count
  cases expr <;> dsimp only at count <;> try (solve | simp at count)
  rename_i op lhs rhs
  cases op <;> dsimp only at count <;> try (solve | simp at count)
  read_true amount at count
  exact ⟨addOne advanced, stmt, guard, lhs, rhs, atIndex readAt, readStmt, readExpr,
    countSound sil a amount, integerRead sil a count⟩

private theorem boundSound (sil : ast.Sil A S E) (a : A) {stmt : S} {ident : Slice U8}
    {limit : I64} {minimum : Bool}
    (h : check.observe.range_bound sil a stmt ident limit minimum = .ok true) :
    Bound sil a stmt ident minimum limit := by
  unfold check.observe.range_bound at h
  obtain ⟨node, readStmt, h⟩ := bindOk h
  cases node <;> dsimp only at h <;> try (solve | simp at h)
  rename_i guard
  obtain ⟨expr, readExpr, h⟩ := bindOk h
  cases expr <;> dsimp only at h <;> try (solve | simp at h)
  rename_i op lhs rhs
  cases op <;> dsimp only at h <;> try (solve | simp at h)
  all_goals
    cases minimum <;> try (solve | simp at h)
    read_true localName at h
    exact ⟨guard, lhs, rhs, readStmt, readExpr, identRead sil a localName, integerRead sil a h⟩

private theorem sliceFrom {body part : Slice S} {start : Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice S)
      body { start } = .ok part) :
    part.val = body.val.drop start.val := by
  change core.slice.index.SliceIndexRangeFromUsizeSlice.index { start } body = .ok part at h
  unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index at h
  dsimp only at h
  split at h
  · obtain rfl := Result.ok_injective h
    simp [Slice.drop]
  · simp at h

private theorem subVal {total n rest : Usize} (h : (total - n : Result Usize) = .ok rest) :
    rest.val = total.val - n.val := by
  have sub := UScalar.sub_equiv total n
  rw [h] at sub
  have equation := sub.2.1
  omega

private theorem rangeCountSound (api : Syntax A S E) (a : A) {body part : Slice S}
    {side : Side} {covenant : Slice U8} {range : Range} {total excluded start stop : Usize}
    (suffix : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice S)
      body { start } = .ok part)
    (fewer : (total - 1#usize : Result Usize) = .ok excluded)
    (h : check.observe.range_count api a part side covenant range (UScalar.hcast .I64 excluded) = .ok true)
    (advanced : (start + 3#usize : Result Usize) = .ok stop) :
    RangeCountAt api a body side covenant range total start stop := by
  unfold check.observe.range_count at h
  simp only [lift, bind_ok] at h
  split at h
  · simp at h
  obtain ⟨ending, suffixRead, h⟩ := bindOk h
  obtain ⟨ident, madeName, h⟩ := bindOk h
  obtain ⟨decl, atDecl, h⟩ := bindOk h
  read_some value, letRead at h
  read_true count at h
  obtain ⟨lower, atLower, h⟩ := bindOk h
  read_true checkedLower at h
  obtain ⟨upper, atUpper, checkedUpper⟩ := bindOk h
  have partVal := sliceFrom suffix
  have spelling : ending.val = bytes (countSuffix side) := by
    cases side <;> exact congrArg (fun (s : Slice U8) => s.val) (Result.ok_injective suffixRead).symm
  have intType : bytes "int" = [105#u8, 110#u8, 116#u8] := rfl
  refine ⟨addThree advanced, excluded, alloc.vec.Vec.deref ident, decl, lower, upper, value,
    (by simpa using subVal fewer), ?_, ?_, ?_, ?_, ?_, countMinusSound api.astSilInst a count,
    boundSound api.astSilInst a checkedLower, boundSound api.astSilInst a checkedUpper⟩
  · simpa [alloc.vec.Vec.deref, spelling] using generatedBytes madeName
  · simpa [partVal, List.getElem?_drop] using sliceIndex atDecl
  · simpa [partVal, List.getElem?_drop] using sliceIndex atLower
  · simpa [partVal, List.getElem?_drop] using sliceIndex atUpper
  · simpa [intType, Array.to_slice, Array.make] using localRead api a letRead

private theorem vecOfSliceBytes {s : Slice U8} {v : alloc.vec.Vec U8}
    (h : alloc.slice.Slice.to_vec core.clone.CloneU8 s = .ok v) : v.val = s.val := by
  obtain ⟨copy, read, same⟩ := specReturn
    (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s (fun _ _ => rfl))
  have equal := Result.ok_injective (h.symm.trans read)
  subst copy
  exact congrArg (fun (s : Slice U8) => s.val) same.symm

private theorem pushBytes {v out : alloc.vec.Vec U8} {x : U8}
    (h : v.push x = .ok out) : out.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · obtain rfl := Result.ok_injective h
    rw [alloc.vec.Vec.from_val, List.concat_eq_append]
  · simp at h

private theorem qualifiedBytes {group : Group} {handle : Slice U8} {out : alloc.vec.Vec U8}
    (h : check.observe.qualified group handle = .ok out) :
    out.val = group.name.val ++ bytes "_" ++ handle.val := by
  unfold check.observe.qualified at h
  obtain ⟨copy, copied, h⟩ := bindOk h
  obtain ⟨stem, pushed, extended⟩ := bindOk h
  change alloc.slice.Slice.to_vec core.clone.CloneU8 group.name.slice = .ok copy at copied
  rw [extendBytes extended, pushBytes pushed, vecOfSliceBytes copied]
  rfl

private theorem fieldCacheBytes {range : Range} {field : Slice U8} {out : alloc.vec.Vec U8}
    (h : check.observe.range.field_cache (alloc.vec.Vec.deref range.stem) field = .ok out) :
    (alloc.vec.Vec.deref out).val = fieldCacheName range field.val := by
  unfold check.observe.range.field_cache at h
  simp only [lift, bind_ok] at h
  obtain ⟨copy, copied, h⟩ := bindOk h
  obtain ⟨stem, pushed, h⟩ := bindOk h
  obtain ⟨key, extended, h⟩ := bindOk h
  have spelling := generatedBytes h
  have middle := extendBytes extended
  have fieldSuffix : bytes "_values" = [95#u8, 118#u8, 97#u8, 108#u8, 117#u8, 101#u8, 115#u8] := rfl
  have separator : bytes "_" = [95#u8] := rfl
  rw [pushBytes pushed, vecOfSliceBytes copied] at middle
  simpa [fieldCacheName, alloc.vec.Vec.deref, middle, fieldSuffix, separator, Array.to_slice, Array.make]
    using spelling

private theorem memberBytes {group : Group} {handle : Slice U8}
    {stem out : alloc.vec.Vec U8} {suffix : Slice U8} {spelling : String}
    (qualified : check.observe.qualified group handle = .ok stem)
    (generated : ast.generated (alloc.vec.Vec.deref stem) suffix = .ok out)
    (suffixBytes : suffix.val = bytes spelling) :
    (alloc.vec.Vec.deref out).val = memberName group handle.val spelling := by
  unfold memberName
  have stemBytes := qualifiedBytes qualified
  have nameBytes := generatedBytes generated
  simpa [alloc.vec.Vec.deref, stemBytes, suffixBytes] using nameBytes

private theorem lookupSound (api : Syntax A S E) (a : A) {stmt : S}
    {ident covenant : Slice U8} {side : Side} {position : E}
    (h : check.observe.lookup api a stmt ident side covenant = .ok (some position)) :
    Lookup api a stmt ident side covenant position := by
  unfold check.observe.lookup at h
  simp only [lift, bind_ok] at h
  read_some value, decl at h
  obtain ⟨node, expr, h⟩ := bindOk h
  cases node <;> dsimp only at h <;> try (solve | simp at h)
  rename_i op args
  obtain ⟨expected, opcode, h⟩ := bindOk h
  read_true sameOpcode at h
  split at h
  · rename_i arity
    obtain ⟨covArg, atCov, h⟩ := bindOk h
    read_true cov at h
    obtain ⟨slot, atSlot, h⟩ := bindOk h
    obtain rfl := someEq h
    have intType : bytes "int" = [105#u8, 110#u8, 116#u8] := rfl
    refine ⟨value, op, args, covArg, ?_, expr, ?_, congrArg UScalar.val arity,
      sliceIndex atCov, sliceIndex atSlot, identRead api.astSilInst a cov⟩
    · simpa [intType, Array.to_slice, Array.make] using localRead api a decl
    · rw [byteEq _ _ sameOpcode]
      cases side <;> exact congrArg (fun (s : Slice U8) => s.val) (Result.ok_injective opcode).symm
  · simp at h

private theorem singletonSound (api : Syntax A S E) (a : A) {stmt : S} {ident : Slice U8}
    {selection : Selection} {index : Usize}
    (h : check.observe.singleton_slot api a stmt ident selection index = .ok true) :
    SingletonLookup api a stmt ident selection index := by
  unfold check.observe.singleton_slot at h
  simp only [lift, bind_ok] at h
  read_some position, lookup at h
  refine ⟨position, lookupSound api a lookup, ?_⟩
  split at h
  · rename_i before
    rw [ite_eq_left before]
    exact integerRead api.astSilInst a h
  · rename_i after
    rw [ite_eq_right after]
    obtain ⟨excluded, sub, h⟩ := bindOk h
    exact ⟨excluded, subVal sub, countMinusSound api.astSilInst a h⟩

private theorem loopPositionSound (api : Syntax A S E) (a : A)
    {expr : E} {offset : I64} {counter : Slice U8}
    (h : check.observe.range.position api a expr offset counter = .ok true) :
    LoopPosition api.astSilInst a expr offset counter := by
  unfold check.observe.range.position at h
  unfold LoopPosition
  split at h
  · rename_i zero
    rw [ite_eq_left zero]
    exact identRead api.astSilInst a h
  · rename_i shifted
    rw [ite_eq_right shifted]
    obtain ⟨node, exprRead, h⟩ := bindOk h
    cases node <;> dsimp only at h <;> try (solve | simp at h)
    rename_i op lhs rhs
    cases op <;> dsimp only at h <;> try (solve | simp at h)
    read_true base at h
    read_true iter at h
    exact ⟨lhs, rhs, exprRead, integerRead api.astSilInst a base, identRead api.astSilInst a iter⟩

private theorem byteNeFalse (left right : Slice U8)
    (h : core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)
      left right = .ok false) : left = right := by
  obtain ⟨same, compared, meaning⟩ := specReturn
    (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 left right
      (fun _ _ => by simp [spec_ok]))
  change (do
    let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 left right
    ok (!b)) = .ok false at h
  rw [compared] at h
  cases same <;> simp_all

private theorem rangeNameSound {range : Range} {suffix : Slice U8} {out : alloc.vec.Vec U8}
    {spelling : String}
    (h : ast.generated (alloc.vec.Vec.deref range.stem) suffix = .ok out)
    (text : suffix.val = bytes spelling) :
    (alloc.vec.Vec.deref out).val = rangeName range spelling := by
  unfold rangeName
  simpa [alloc.vec.Vec.deref, text] using generatedBytes h

private theorem lengthArgSound (sil : ast.Sil A S E) (a : A) {expr : E}
    {ident : Slice U8} {isBytes : Bool}
    (h : check.observe.template_length sil a expr ident isBytes = .ok true) :
    LengthArg sil a expr ident isBytes := by
  cases isBytes
  · exact identRead sil a h
  · unfold check.observe.template_length at h
    obtain ⟨node, read, h⟩ := bindOk h
    cases node <;> dsimp only at h <;> try (solve | simp at h)
    rename_i value
    read_true nameRead at h
    exact ⟨value, read, identRead sil a nameRead⟩

private theorem directReadSound (sil : ast.Sil A S E) (a : A)
    {op expected index : Slice U8} {args : Slice E}
    (spelling : expected.val = bytes "readInputState")
    (h : ((do
      let same ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 op expected
      if same then
        if args.len = 1#usize then do
          let arg ← Slice.index_usize args 0#usize
          ast.named sil a arg index
        else ok false
      else ok false) : Result Bool) = .ok true) :
    DirectRead sil a op args index := by
  read_true same at h
  split at h
  · rename_i arity
    obtain ⟨idxArg, read, h⟩ := bindOk h
    have len : args.val.length = 1 := congrArg UScalar.val arity
    obtain ⟨arg, singleton⟩ := List.length_eq_one_iff.mp len
    have atZero := sliceIndex read
    rw [singleton] at atZero
    obtain rfl := Option.some.inj atZero
    exact ⟨by rwa [byteEq _ _ same], arg, singleton, identRead sil a h⟩
  · simp at h

private theorem templateReadSound (sil : ast.Sil A S E) (a : A)
    {op expected index : Slice U8} {args : Slice E} {template : Template}
    (spelling : expected.val = bytes "readInputStateWithTemplate")
    (h : ((do
      let same ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 op expected
      if same then
        if args.len = 4#usize then do
          let idxArg ← Slice.index_usize args 0#usize
          let indexOk ← ast.named sil a idxArg index
          if indexOk then
            let prefixArg ← Slice.index_usize args 1#usize
            let prefixOk ← check.observe.template_length sil a prefixArg
              (alloc.vec.Vec.deref template.prefix) template.lengths_are_bytes
            if prefixOk then
              let suffixArg ← Slice.index_usize args 2#usize
              let suffixOk ← check.observe.template_length sil a suffixArg
                (alloc.vec.Vec.deref template.suffix) template.lengths_are_bytes
              if suffixOk then
                let hashArg ← Slice.index_usize args 3#usize
                ast.named sil a hashArg (alloc.vec.Vec.deref template.hash)
              else ok false
            else ok false
          else ok false
        else ok false
      else ok false) : Result Bool) = .ok true) :
    TemplateRead sil a op args index template := by
  read_true same at h
  split at h
  · rename_i arity
    obtain ⟨idxArg, readIdx, h⟩ := bindOk h
    read_true readIndex at h
    obtain ⟨prefixArg, readPrefix, h⟩ := bindOk h
    read_true readPrefixLength at h
    obtain ⟨suffix, readSuffix, h⟩ := bindOk h
    read_true readSuffixLength at h
    obtain ⟨hash, readHash, h⟩ := bindOk h
    exact ⟨by rwa [byteEq _ _ same], congrArg UScalar.val arity,
      idxArg, prefixArg, suffix, hash, sliceIndex readIdx, sliceIndex readPrefix,
      sliceIndex readSuffix, sliceIndex readHash, identRead sil a readIndex,
      lengthArgSound sil a readPrefixLength, lengthArgSound sil a readSuffixLength,
      identRead sil a h⟩
  · simp at h

private theorem authenticatesSound (api : Syntax A S E) (a : A) {stmt : S}
    {input : Input} {index state : Slice U8} {singletonApp : Bool}
    (h : check.observe.authenticates api a stmt input index state singletonApp = .ok true) :
    Authenticates api a stmt input index state singletonApp := by
  unfold check.observe.authenticates at h
  simp only [lift, bind_ok] at h
  read_some value, declaration at h
  obtain ⟨node, exprRead, h⟩ := bindOk h
  cases node <;> dsimp only at h <;> try (solve | simp at h)
  rename_i op args
  refine ⟨value, op, args, ?_, exprRead, ?_⟩
  · simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using localRead api a declaration
  cases singletonApp <;> cases actor : input.actor
  all_goals simp only [actor, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
  all_goals try (solve | exact templateReadSound api.astSilInst a rfl h)
  · rename_i template
    cases template
    · simp at h
    · rename_i t
      exact ⟨t, rfl, templateReadSound api.astSilInst a rfl h⟩
  · exact directReadSound api.astSilInst a rfl h

private theorem appendedSound (api : Syntax A S E) (a : A)
    {stmt : S} {cache : Slice U8} {element : E}
    (h : check.observe.range.appended api a stmt cache = .ok (some element)) :
    Appends api a stmt cache element := by
  unfold check.observe.range.appended at h
  read_some assignment, readAssignment at h
  obtain ⟨actual, rhs⟩ := assignment
  read_some append, readAppend at h
  obtain ⟨array, items⟩ := append
  read_true sameCache at h
  read_true readsCache at h
  split at h
  · rename_i arity
    obtain ⟨value, read, h⟩ := bindOk h
    obtain rfl := someEq h
    have len : items.val.length = 1 := congrArg UScalar.val arity
    obtain ⟨item, singleton⟩ := List.length_eq_one_iff.mp len
    have atZero := sliceIndex read
    rw [singleton] at atZero
    have same := Option.some.inj atZero
    subst item
    rw [byteEq _ _ sameCache] at readAssignment
    exact ⟨rhs, array, items, readAssignment, readAppend, identRead api.astSilInst a readsCache, singleton⟩
  · simp at h

private theorem projectionSound (api : Syntax A S E) (a : A) {expr : E}
    {state physical : Slice U8}
    (h : check.observe.range.projection api a expr state physical = .ok true) :
    Projection api.astSilInst a expr state physical := by
  unfold check.observe.range.projection at h
  obtain ⟨node, read, h⟩ := bindOk h
  cases node <;> dsimp only at h <;> try (solve | simp at h)
  rename_i object field
  read_true fieldRead at h
  read_true stateRead at h
  rw [byteEq _ _ fieldRead] at read
  exact ⟨object, read, identRead api.astSilInst a stateRead⟩

private theorem recordFieldSound (api : Syntax A S E) (a : A) {expr : E}
    {state : Slice U8} {field : Field} {index : Usize}
    (h : check.observe.range.record_field api a expr state field index = .ok true) :
    RecordField api a expr state index field := by
  cases field with
  | Unavailable => simp [check.observe.range.record_field] at h
  | Direct source physical ty =>
    unfold check.observe.range.record_field at h
    read_some element, readField at h
    obtain ⟨actual, value⟩ := element
    read_true sameName at h
    rw [byteEq _ _ sameName] at readField
    exact ⟨value, readField, projectionSound api a h⟩


private theorem recordFieldsSound (api : Syntax A S E) (a : A)
    (expr : E) (state : Slice U8) (fields : alloc.vec.Vec Field) (count : Usize)
    (countMatches : count.val = fields.val.length) (loop : Usize → Result Usize)
    (equation : ∀ index, loop index = if index < count then (do
      let field ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Field) fields index
      let checked ← check.observe.range.record_field api a expr state field index
      if checked then
        let next ← index + 1#usize
        loop next
      else ok index) else ok index)
    (index : Usize) (h : loop index = .ok count) :
    ∀ i field, index.val ≤ i.val → fields.val[i.val]? = some field →
      RecordField api a expr state i field := by
  generalize fuel : count.val - index.val = n
  induction n generalizing index with
  | zero =>
    intro i field after itemAt
    have := indexInBounds itemAt
    omega
  | succ n ih =>
    intro i field after itemAt
    have inside : index < count := by change index.val < count.val; omega
    rw [equation, ite_eq_left inside] at h
    obtain ⟨item, itemRead, h⟩ := bindOk h
    obtain ⟨checked, checkedField, h⟩ := bindOk h
    cases checked
    case false =>
      have r := Result.ok_injective h
      subst index
      exact False.elim (Nat.lt_irrefl _ inside)
    case true =>
      obtain ⟨next, advanced, h⟩ := bindOk h
      have move := addOne advanced
      by_cases same : i = index
      · subst i
        have equal := Option.some.inj ((vecIndex itemRead).symm.trans itemAt)
        subst field
        exact recordFieldSound api a checkedField
      · have distinct : i.val ≠ index.val := fun eq => same (UScalar.eq_of_val_eq eq)
        exact ih next h (by omega) i field (by omega) itemAt

private theorem recordProjectionSound (api : Syntax A S E) (a : A) {expr : E}
    {state authored : Slice U8} {layout : Layout}
    (h : check.observe.range.record api a expr state layout authored = .ok true) :
    RecordProjection api a expr state layout authored := by
  unfold check.observe.range.record at h
  unfold RecordProjection
  dsimp only at h
  split at h
  case' isTrue identity =>
    obtain ⟨same, typeRead, h⟩ := bindOk h
    cases same
    case true =>
      rw [ite_eq_left ⟨identity, byteEq _ _ typeRead⟩]
      exact identRead api.astSilInst a h
    case' false =>
      have different (equal : alloc.vec.Vec.deref layout.physical_type = authored) : False := by
        subst authored
        have spec := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8
          (alloc.vec.Vec.deref layout.physical_type) (alloc.vec.Vec.deref layout.physical_type)
          (fun _ _ => by simp [spec_ok])
        rw [typeRead] at spec
        exact Bool.false_ne_true (((spec_ok _).mp spec).mpr rfl)
      rw [ite_eq_right (fun accepted => different accepted.2)]
  case' isFalse expanded =>
    rw [ite_eq_right (fun accepted => expanded accepted.1)]
  all_goals
    read_some recordShape, readRecord at h
    obtain ⟨recordType, count⟩ := recordShape
    obtain ⟨different, readType, h⟩ := bindOk h
    cases different
    case true => simp at h
    case' false =>
      have equal := byteNeFalse _ _ readType
      rw [equal] at readRecord
    by_cases wrong : (count != alloc.vec.Vec.len layout.fields) = true
    · rw [ite_eq_left wrong] at h
      simp at h
    rw [ite_eq_right wrong] at h
    have countMatches : count.val = layout.fields.val.length := by simpa using wrong
    obtain ⟨visited, ran, h⟩ := bindOk h
    have same : visited = count := by simpa using (Result.ok_injective h)
    rw [same] at ran
    refine ⟨count, readRecord, countMatches, ?_⟩
    intro i field itemAt
    exact recordFieldsSound api a expr state layout.fields count countMatches _
      (by
        intro index
        first | rw [check.observe.range.record_loop0.eq_1] | rw [check.observe.range.record_loop1.eq_1])
      0#usize ran i field (by simp) itemAt

private theorem cacheWritesLoopSound (api : Syntax A S E) (a : A) (body : Slice S)
    (layout : Layout) (range : Range) (state : Slice U8) (start index : Usize)
    (h : check.observe.range.writes_loop api a body layout range state start index = .ok true) :
    Walk (fun _ => FieldWrite api a body range state) (layout.fields.val.drop index.val)
      index.val start body.len := by
  generalize skipped : layout.fields.val.drop index.val = rest
  induction rest generalizing start index with
  | nil =>
    have past : ¬ index < alloc.vec.Vec.len layout.fields := by
      change ¬ index.val < layout.fields.val.length
      simpa only [List.drop_eq_nil_iff, not_lt] using skipped
    rw [check.observe.range.writes_loop.eq_1, ite_eq_right past] at h
    have same : start = body.len := by simpa using (Result.ok_injective h)
    subst start
    exact .nil
  | cons field rest ih =>
    have inside : index.val < layout.fields.val.length := by
      by_contra! past
      rw [List.drop_eq_nil_of_le past] at skipped
      contradiction
    rw [List.drop_eq_getElem_cons inside] at skipped
    obtain ⟨head, tail⟩ := List.cons.inj skipped
    have itemAt : layout.fields.val[index.val]? = some field := by
      rw [List.getElem?_eq_getElem inside, head]
    rw [check.observe.range.writes_loop.eq_1,
      ite_eq_left (show index < alloc.vec.Vec.len layout.fields from inside)] at h
    obtain ⟨item, itemRead, h⟩ := bindOk h
    have equal := Option.some.inj ((vecIndex itemRead).symm.trans itemAt)
    subst item
    have step {next : Usize} (fieldWritten : FieldWrite api a body range state field start next)
        (h : ((do
          let nextIndex ← index + 1#usize
          check.observe.range.writes_loop api a body layout range state next nextIndex) :
          Result Bool) = .ok true) :
        Walk (fun _ => FieldWrite api a body range state) (field :: rest) index.val start body.len := by
      obtain ⟨nextIndex, advanced, h⟩ := bindOk h
      have advance := addOne advanced
      exact .cons fieldWritten (by simpa only [advance] using ih next nextIndex h (by simpa only [advance] using tail))
    cases field with
    | Unavailable => exact step rfl h
    | Direct source physical ty =>
      dsimp only at h
      read_some stmt, atStmt at h
      obtain ⟨cache, madeCache, h⟩ := bindOk h
      read_some value, append at h
      read_true projects at h
      obtain ⟨next, advanced, h⟩ := bindOk h
      exact step ⟨stmt, alloc.vec.Vec.deref cache, value, atIndex atStmt,
        by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using fieldCacheBytes madeCache,
        appendedSound api a append, projectionSound api a projects, addOne advanced⟩ h

private theorem completeLoopSound (fields : alloc.vec.Vec Field) (index : Usize) (complete : Bool)
    (h : check.observe.range.complete_loop fields index = .ok complete) :
    complete = true ↔ Field.Unavailable ∉ fields.val.drop index.val := by
  generalize remaining : fields.val.drop index.val = rest
  induction rest generalizing index with
  | nil =>
    have past : ¬ index < alloc.vec.Vec.len fields := by
      change ¬ index.val < fields.val.length
      simpa only [List.drop_eq_nil_iff, not_lt] using remaining
    rw [check.observe.range.complete_loop.eq_1, ite_eq_right past] at h
    obtain rfl := Result.ok_injective h
    simp
  | cons field rest ih =>
    have inside : index.val < fields.val.length := by
      by_contra! past
      rw [List.drop_eq_nil_of_le past] at remaining
      contradiction
    rw [List.drop_eq_getElem_cons inside] at remaining
    obtain ⟨head, tail⟩ := List.cons.inj remaining
    have itemAt : fields.val[index.val]? = some field := by
      rw [List.getElem?_eq_getElem inside, head]
    rw [check.observe.range.complete_loop.eq_1,
      ite_eq_left (show index < alloc.vec.Vec.len fields from inside)] at h
    obtain ⟨item, itemRead, h⟩ := bindOk h
    have equal := Option.some.inj ((vecIndex itemRead).symm.trans itemAt)
    subst item
    cases field
    all_goals simp only [bind_ok] at h
    case Unavailable =>
      have failed : complete = false := (Result.ok_injective h).symm
      simp [failed]
    case Direct source physical ty =>
      obtain ⟨next, added, h⟩ := bindOk h
      have advance := addOne added
      simpa using ih next h (by simpa only [advance] using tail)

private theorem completeSound (layout : Layout) (complete : Bool)
    (h : check.observe.range.complete layout = .ok complete) :
    complete = true ↔ CompleteLayout layout := by
  unfold check.observe.range.complete at h
  unfold CompleteLayout
  cases authored : layout.authored_type
  · simp [authored, core.option.Option.is_none] at h
    simp [h]
  · simp only [authored, core.option.Option.is_none] at h
    simpa using completeLoopSound layout.fields 0#usize complete h

private theorem cacheWritesSound (api : Syntax A S E) (a : A) {body : Slice S}
    {layout : Layout} {range : Range} {state : Slice U8}
    (h : check.observe.range.writes api a body layout range state = .ok true) :
    CacheWrites api a body layout range state := by
  unfold check.observe.range.writes at h
  simp only [lift, bind_ok] at h
  obtain ⟨complete, layoutRead, h⟩ := bindOk h
  have meaning := completeSound layout complete layoutRead
  cases complete with
  | false =>
    exact Or.inr ⟨fun full => Bool.false_ne_true (meaning.mpr full), by
      simpa using cacheWritesLoopSound api a body layout range state 0#usize 0#usize h⟩
  | true =>
    refine Or.inl ⟨meaning.mp rfl, ?_⟩
    cases authored : layout.authored_type with
    | none => simp [authored] at h
    | some ty =>
      rw [ite_eq_left (show true = true from rfl), authored] at h
      dsimp only at h
      by_cases wrong : (body.len != 1#usize) = true
      · rw [ite_eq_left wrong] at h
        simp at h
      rw [ite_eq_right wrong] at h
      have len : body.val.length = 1 := by simpa using wrong
      obtain ⟨stmt, read, h⟩ := bindOk h
      obtain ⟨onlyStmt, singleton⟩ := List.length_eq_one_iff.mp len
      have atZero := sliceIndex read
      rw [singleton] at atZero
      have same := Option.some.inj atZero
      subst onlyStmt
      obtain ⟨cache, madeCache, h⟩ := bindOk h
      read_some value, append at h
      exact ⟨ty, stmt, alloc.vec.Vec.deref cache, value, rfl, singleton,
        rangeNameSound (spelling := "_authored_states") madeCache rfl,
        appendedSound api a append, recordProjectionSound api a h⟩

private theorem rangeReadSound (api : Syntax A S E) (a : A) {stmt : S} {input : Input}
    {range : Range} {covenant : Slice U8} {offset : I64} {singletonApp : Bool}
    (h : check.observe.range.read api a stmt input range covenant offset singletonApp = .ok true) :
    RangeRead api a stmt input range covenant offset singletonApp := by
  unfold check.observe.range.read at h
  simp only [lift, bind_ok] at h
  obtain ⟨node, stmtRead, h⟩ := bindOk h
  cases node <;> dsimp only at h <;> try (solve | simp at h)
  rename_i counter lower upper max loopBody
  obtain ⟨expected, madeCounter, h⟩ := bindOk h
  obtain ⟨different, sameCounter, h⟩ := bindOk h
  cases different
  case true => simp at h
  read_true startsAtZero at h
  obtain ⟨count, madeCount, h⟩ := bindOk h
  read_true endsAtCount at h
  read_true limit at h
  split at h
  · simp at h
  obtain ⟨index, madeIndex, h⟩ := bindOk h
  obtain ⟨state, madeState, h⟩ := bindOk h
  obtain ⟨lookup, atLookup, h⟩ := bindOk h
  read_some position, readPosition at h
  read_true positioned at h
  obtain ⟨auth, atAuth, h⟩ := bindOk h
  read_true authenticated at h
  obtain ⟨writes, suffix, h⟩ := bindOk h
  refine ⟨counter, alloc.vec.Vec.deref count, lower, upper, max, loopBody,
    alloc.vec.Vec.deref index, alloc.vec.Vec.deref state, lookup, auth, position, writes,
    stmtRead, ?_, rangeNameSound (spelling := "_count") madeCount rfl,
    rangeNameSound (spelling := "_input_idx") madeIndex rfl,
    rangeNameSound (spelling := "_state") madeState rfl,
    integerRead api.astSilInst a startsAtZero, identRead api.astSilInst a endsAtCount,
    integerRead api.astSilInst a limit, sliceIndex atLookup, sliceIndex atAuth,
    lookupSound api a readPosition, loopPositionSound api a positioned,
    authenticatesSound api a authenticated, sliceFrom suffix, cacheWritesSound api a h⟩
  rw [byteNeFalse _ _ sameCounter]
  exact rangeNameSound (spelling := "_position") madeCounter rfl

private theorem firstAt {items : List α} {qualifies : α → Prop} {index : Usize} {item : α}
    (read : items[index.val]? = some item) (matching : qualifies item) :
    FirstMatch items qualifies index.val (some index) := by
  exact ⟨Nat.le_refl _, ⟨item, read, matching⟩, fun _ _ after before _ =>
    False.elim (Nat.not_lt_of_ge after before)⟩

private theorem firstNext {items : List α} {qualifies : α → Prop} {index : Usize}
    {found : Option Usize} {item : α} (read : items[index.val]? = some item) (skipped : ¬ qualifies item)
    (rest : FirstMatch items qualifies (index.val + 1) found) :
    FirstMatch items qualifies index.val found := by
  have consider {j : Nat} {candidate : α} (after : index.val ≤ j)
      (atCandidate : items[j]? = some candidate)
      (later : index.val + 1 ≤ j → ¬ qualifies candidate) : ¬ qualifies candidate := by
    by_cases same : j = index.val
    · subst j
      have equal := Option.some.inj (atCandidate.symm.trans read)
      simpa only [equal] using skipped
    · exact later (by omega)
  cases found with
  | none =>
    exact fun j candidate after atCandidate =>
      consider after atCandidate (fun later => rest j candidate later atCandidate)
  | some position =>
    obtain ⟨afterIndex, matchesAt, first⟩ := rest
    exact ⟨by omega, matchesAt, fun j candidate after before atCandidate =>
      consider after atCandidate (fun later => first j candidate later before atCandidate)⟩

private theorem firstPast {items : List α} {qualifies : α → Prop} {index : Usize}
    (past : items.length ≤ index.val) : FirstMatch items qualifies index.val none := by
  intro j item after read
  have := indexInBounds read
  omega

private theorem bindingFlag (output : Output) (binding : Usize) (flag : Bool)
    (h : check.observe.same_binding output binding = .ok flag) :
    flag = true ↔ output.binding = some binding := by
  cases slot : output.binding with
  | none => simp [check.observe.same_binding, slot] at h; simp [h]
  | some id =>
    simp only [check.observe.same_binding, slot] at h
    split at h
    · rename_i same
      subst id
      simp [← Result.ok_injective h]
    · rename_i other
      simp [← Result.ok_injective h, other]

private theorem firstOutputLoopSound (outputs : Slice Output) (binding : Usize)
    (index found : Usize) (room : index.val ≤ outputs.val.length)
    (h : check.observe.first_output_loop outputs binding index = .ok found) :
    found.val ≤ outputs.val.length ∧
      FirstMatch outputs.val (fun output => output.binding = some binding) index.val
        (if found.val < outputs.val.length then some found else none) := by
  generalize fuel : outputs.val.length - index.val = n
  induction n generalizing index with
  | zero =>
    have past : ¬ index < outputs.len := by change ¬ index.val < outputs.val.length; omega
    rw [check.observe.first_output_loop.eq_1, ite_eq_right past] at h
    have equal := Result.ok_injective h
    subst found
    rw [ite_eq_right (show ¬ index.val < outputs.val.length from past)]
    exact ⟨room, firstPast (Nat.le_of_not_gt past)⟩
  | succ n ih =>
    have inside : index.val < outputs.val.length := by omega
    rw [check.observe.first_output_loop.eq_1, ite_eq_left (show index < outputs.len from inside)] at h
    obtain ⟨output, read, h⟩ := bindOk h
    obtain ⟨seen, matching, h⟩ := bindOk h
    have agreement := bindingFlag output binding seen matching
    cases seen
    case true =>
      have equal := Result.ok_injective h
      subst found
      rw [ite_eq_left inside]
      exact ⟨room, firstAt (sliceIndex read) (agreement.mp rfl)⟩
    case false =>
      obtain ⟨next, advanced, h⟩ := bindOk h
      have move := addOne advanced
      obtain ⟨bounded, rest⟩ := ih next (by omega) h (by omega)
      exact ⟨bounded, firstNext (sliceIndex read) (fun matched => Bool.false_ne_true (agreement.mpr matched))
        (by simpa only [move] using rest)⟩

private theorem inferredInputSound (inputs : Slice Input) (binding : Usize) {found : Option Usize}
    (read : check.observe.inferred_input inputs binding = .ok found) :
    FirstMatch inputs.val (Provides binding) 0 found := by
  have loop (index : Usize)
      (h : check.observe.inferred_input_loop inputs binding index = .ok found) :
      FirstMatch inputs.val (Provides binding) index.val found := by
    generalize fuel : inputs.val.length - index.val = n
    induction n generalizing index with
    | zero =>
      have past : ¬ index < inputs.len := by change ¬ index.val < inputs.val.length; omega
      rw [check.observe.inferred_input_loop.eq_1, ite_eq_right past] at h
      have equal := Result.ok_injective h
      subst found
      exact firstPast (Nat.le_of_not_gt past)
    | succ n ih =>
      have inside : index.val < inputs.val.length := by omega
      rw [check.observe.inferred_input_loop.eq_1, ite_eq_left (show index < inputs.len from inside)] at h
      obtain ⟨input, selection, h⟩ := bindOk h
      have readAt := sliceIndex selection
      have advance (skipped : ¬ Provides binding input)
          (h : ((do
            let next ← index + 1#usize
            check.observe.inferred_input_loop inputs binding next) :
            Result (Option Usize)) = .ok found) :
          FirstMatch inputs.val (Provides binding) index.val found := by
        obtain ⟨next, advanced, h⟩ := bindOk h
        have move := addOne advanced
        exact firstNext readAt skipped (by simpa only [move] using ih next h (by omega))
      have select (provides : Provides binding input) (h : Result.ok (some index) = .ok found) :
          FirstMatch inputs.val (Provides binding) index.val found := by
        obtain rfl := Result.ok_injective h
        exact firstAt readAt provides
      cases actor : input.actor
      all_goals (rw [actor] at h; dsimp only at h)
      all_goals try (solve | exact advance (by simp [Provides, actor]) h)
      rename_i id witness template
      by_cases same : id = binding
      · rw [ite_eq_left same] at h
        cases ranged : input.slot.range with
        | none =>
          rw [ranged] at h
          exact select (by simp [Provides, actor, same, ranged]) h
        | some range =>
          rw [ranged] at h
          dsimp only at h
          by_cases positive : 0#i64 < range.minimum
          · rw [ite_eq_left positive] at h
            exact select (by simpa [Provides, actor, same, ranged] using positive) h
          · rw [ite_eq_right positive] at h
            exact advance (by simpa [Provides, actor, same, ranged] using positive) h
      · rw [ite_eq_right same] at h
        exact advance (by simp [Provides, actor, same]) h
  exact loop 0#usize read

private theorem providerSound (group : Group) {index : Usize} {input : Input}
    (itemAt : group.inputs.val[index.val]? = some input)
    (h : check.observe.has_inferred_provider group index = .ok true) :
    HasProvider group input index := by
  unfold check.observe.has_inferred_provider at h
  obtain ⟨item, read, h⟩ := bindOk h
  have same := Option.some.inj ((vecIndex read).symm.trans itemAt)
  subst item
  unfold HasProvider
  cases actor : input.actor <;> try trivial
  rw [actor] at h
  rename_i binding witness template
  read_some provider, readProvider at h
  by_cases here : provider = index
  · rw [ite_eq_left here] at h
    obtain ⟨first, firstRead, h⟩ := bindOk h
    have found : first.val < group.outputs.val.length := by simpa using (Result.ok_injective h)
    have ⟨_, firstOutput⟩ := firstOutputLoopSound (alloc.vec.Vec.deref group.outputs)
      binding 0#usize first (by simp) firstRead
    have position : first.val < (alloc.vec.Vec.deref group.outputs).val.length := by
      simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using found
    rw [ite_eq_left position] at firstOutput
    have ⟨_, ⟨output, atOutput, matched⟩, _⟩ := firstOutput
    rw [here] at readProvider
    exact ⟨by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using
        inferredInputSound (alloc.vec.Vec.deref group.inputs) binding readProvider,
      first.val, output, by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using atOutput, matched⟩
  · rw [ite_eq_right here] at h
    simp at h

private theorem inputSound (api : Syntax A S E) (a : A) (group : Group) (body : Slice S)
    (selection : Selection) (singletonApp : Bool)
    {index start stop : Usize} {input : Input}
    (itemAt : group.inputs.val[index.val]? = some input)
    (h : check.observe.read_input api a group body start selection index singletonApp =
      .ok (some stop)) :
    InputRead api a group body selection singletonApp index.val input start stop := by
  unfold check.observe.read_input at h
  simp only [lift, bind_ok] at h
  read_true provider at h
  obtain ⟨readInput, fromInput, h⟩ := bindOk h
  have : readInput = input := Option.some.inj ((vecIndex fromInput).symm.trans itemAt)
  subst readInput
  read_some stmt, read at h
  refine ⟨index, stmt, rfl, atIndex read, providerSound group itemAt provider, ?_⟩
  cases isRange : input.slot.range with
  | none =>
    rw [isRange] at h
    obtain ⟨stem, qualified, h⟩ := bindOk h
    obtain ⟨idxName, madeIndex, h⟩ := bindOk h
    read_true slot at h
    obtain ⟨authAt, atNext, h⟩ := bindOk h
    read_some auth, authRead at h
    obtain ⟨stateName, madeState, h⟩ := bindOk h
    read_true authenticated at h
    obtain ⟨next, added, h⟩ := bindOk h
    obtain rfl := someEq h
    exact ⟨_, _, auth, (by
        have spelled := memberBytes (spelling := "_input_idx") qualified madeIndex rfl
        simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using spelled),
      (by
        have spelled := memberBytes (spelling := "_state") qualified madeState rfl
        simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using spelled), singletonSound api a slot, by simpa only [addOne atNext] using atIndex authRead,
      authenticatesSound api a authenticated, by simpa using addVal added⟩
  | some range =>
    rw [isRange] at h
    read_true rangeRead at h
    obtain ⟨next, added, h⟩ := bindOk h
    obtain rfl := someEq h
    exact ⟨rangeReadSound api a rangeRead, addOne added⟩

private theorem outputSound (api : Syntax A S E) (a : A) (group : Group) (body : Slice S)
    (selection : Selection) {index start stop : Usize} {output : Output}
    (itemAt : group.outputs.val[index.val]? = some output)
    (h : check.observe.read_output api a group body start selection index = .ok (some stop)) :
    OutputRead api a group body selection index.val output start stop := by
  unfold check.observe.read_output at h
  simp only [lift, bind_ok] at h
  unfold OutputRead
  split at h
  · rename_i isRange
    rw [isRange, ite_eq_left rfl]
    exact (someEq h).symm
  · rename_i isFixed
    have fixed : index.val ≠ selection.range.val := fun same => isFixed (UScalar.eq_of_val_eq same)
    rw [ite_eq_right fixed]
    read_some stmt, read at h
    obtain ⟨readOutput, fromOutput, h⟩ := bindOk h
    have : readOutput = output := Option.some.inj ((vecIndex fromOutput).symm.trans itemAt)
    subst readOutput
    obtain ⟨stem, qualified, h⟩ := bindOk h
    obtain ⟨idxName, madeIndex, h⟩ := bindOk h
    read_true slot at h
    obtain ⟨next, added, h⟩ := bindOk h
    obtain rfl := someEq h
    exact ⟨index, stmt, _, rfl, atIndex read, (by
      have spelled := memberBytes (spelling := "_output_idx") qualified madeIndex rfl
      simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using spelled),
      singletonSound api a slot, addOne added⟩

/-- Peel an extracted cursor loop using the unvisited source list as the
induction measure. The step theorem can expose whatever syntax that loop
checks at a single position. -/
private theorem walkSound {items : List α}
    {loop step : Usize → Usize → Result (Option Usize)}
    {examines : Nat → α → Usize → Usize → Prop}
    (unfoldLoop : ∀ cursor index, loop cursor index =
      if index.val < items.length then (do
        let result ← step cursor index
        match result with
        | none => ok none
        | some next => do
          let index1 ← index + 1#usize
          loop next index1)
      else ok (some cursor))
    (stepSound : ∀ {cursor index next item}, items[index.val]? = some item →
      step cursor index = .ok (some next) → examines index.val item cursor next)
    {cursor index stop : Usize}
    (accepted : loop cursor index = .ok (some stop)) :
    Walk examines (items.drop index.val) index.val cursor stop := by
  generalize remaining : items.drop index.val = rest
  induction rest generalizing cursor index with
  | nil =>
    have past : ¬ index.val < items.length := by
      simpa only [List.drop_eq_nil_iff, not_lt] using remaining
    rw [unfoldLoop, ite_eq_right past] at accepted
    obtain rfl := someEq accepted
    exact .nil
  | cons item rest ih =>
    have inside : index.val < items.length := by
      by_contra! past
      rw [List.drop_eq_nil_of_le past] at remaining
      contradiction
    rw [List.drop_eq_getElem_cons inside] at remaining
    obtain ⟨head, tail⟩ := List.cons.inj remaining
    have itemAt : items[index.val]? = some item := by
      rw [List.getElem?_eq_getElem inside, head]
    rw [unfoldLoop, ite_eq_left inside] at accepted
    read_some next, checked at accepted
    obtain ⟨newIndex, added, accepted⟩ := bindOk accepted
    have advances : newIndex.val = index.val + 1 := addVal added
    refine .cons (stepSound itemAt checked) ?_
    simpa only [advances] using ih accepted (by simpa only [advances] using tail)

/-- The transition for a particular list position uses that position's
source item, even when several source items have identical contents. -/
theorem Walk.readAt {step : Nat → α → Usize → Usize → Prop}
    {items : List α} {base : Nat} {start stop : Usize}
    (walk : Walk step items base start stop) {offset : Nat} {item : α}
    (requested : items[offset]? = some item) :
    ∃ before after, step (base + offset) item before after := by
  induction walk generalizing offset with
  | nil => simp at requested
  | @cons ordinal head before next rest finish checked _ ih =>
    cases offset with
    | zero =>
      have same : head = item := Option.some.inj requested
      exact ⟨before, next, by simpa [same] using checked⟩
    | succ offset =>
      obtain ⟨before, after, h⟩ := ih requested
      exact ⟨before, after, by simpa only [Nat.add_succ, Nat.succ_add] using h⟩

private theorem walkBounds {step : Nat → α → Usize → Usize → Prop}
    {items : List α} {ordinal : Nat} {start stop : Usize} {limit : Nat}
    (walk : Walk step items ordinal start stop) (within : start.val ≤ limit)
    (advance : ∀ {index item before after}, step index item before after →
      before.val ≤ limit → before.val ≤ after.val ∧ after.val ≤ limit) :
    start.val ≤ stop.val ∧ stop.val ≤ limit := by
  induction walk with
  | nil => exact ⟨Nat.le_refl _, within⟩
  | cons checked _ ih =>
    obtain ⟨moved, inside⟩ := advance checked within
    obtain ⟨done, bounded⟩ := ih inside
    exact ⟨Nat.le_trans moved done, bounded⟩


private theorem inputsSound (api : Syntax A S E) (a : A) (group : Group) (body : Slice S)
    (covenant : Slice U8) (range : Usize) (singletonApp : Bool) {start stop : Usize}
    (h : check.observe.read_inputs api a group body start covenant range singletonApp =
      .ok (some stop)) :
    Walk (InputRead api a group body ⟨covenant, .Input, range, alloc.vec.Vec.len group.inputs⟩
      singletonApp) group.inputs.val 0 start stop := by
  let selection : Selection := ⟨covenant, .Input, range, alloc.vec.Vec.len group.inputs⟩
  have walk := walkSound (items := group.inputs.val)
    (loop := fun cursor index => check.observe.read_inputs_loop api a group.name
      group.covenant_source group.inputs group.outputs body cursor singletonApp covenant range
      (alloc.vec.Vec.len group.inputs) index)
    (step := fun cursor index => check.observe.read_input api a group body cursor selection index singletonApp)
    (examines := InputRead api a group body selection singletonApp)
    (by intro cursor index; rw [check.observe.read_inputs_loop.eq_1]; rfl)
    (fun atInput step => inputSound api a group body selection singletonApp atInput step) h
  simpa using walk

private theorem outputsSound (api : Syntax A S E) (a : A) (group : Group) (body : Slice S)
    (covenant : Slice U8) (range : Usize) {start stop : Usize}
    (h : check.observe.read_outputs api a group body start covenant range = .ok (some stop)) :
    Walk (OutputRead api a group body ⟨covenant, .Output, range, alloc.vec.Vec.len group.outputs⟩)
      group.outputs.val 0 start stop := by
  let selection : Selection := ⟨covenant, .Output, range, alloc.vec.Vec.len group.outputs⟩
  have walk := walkSound (items := group.outputs.val)
    (loop := fun cursor index => check.observe.read_outputs_loop api a group.name
      group.covenant_source group.inputs group.outputs body cursor covenant range
      (alloc.vec.Vec.len group.outputs) index)
    (step := fun cursor index => check.observe.read_output api a group body cursor selection index)
    (examines := OutputRead api a group body selection)
    (by intro cursor index; rw [check.observe.read_outputs_loop.eq_1]; rfl)
    (fun atOutput step => outputSound api a group body selection atOutput step) h
  simpa using walk

private theorem zippedBytesEq (left right : List U8) (arity : left.length = right.length)
    (h : (left.zip right).allM (fun (x, y) => core.cmp.PartialEqU8.eq x y) = .ok true) :
    left = right := by
  induction left generalizing right with
  | nil => exact (List.length_eq_zero_iff.mp arity.symm).symm
  | cons x xs ih =>
    cases right with
    | nil => simp at arity
    | cons y ys =>
      simp only [List.zip_cons_cons, List.allM, pure_tc_eq] at h
      read_true head at h
      have same : x = y := by simpa [spec_ok] using head
      have tail := ih ys (by simpa using arity) h
      subst y
      exact congrArg (List.cons x) tail

private theorem arrayAtSound (api : Syntax A S E) (a : A) {body : Slice S}
    {expectedName : List U8} {ident elementType : Slice U8} {start stop : Usize} {stmt : S}
    (read : check.observe.at body start = .ok (some stmt)) (nameRead : ident.val = expectedName)
    (h : check.observe.range.array_declaration api a stmt ident elementType = .ok true)
    (advanced : (start + 1#usize : Result Usize) = .ok stop) :
    ArrayAt api a body expectedName elementType start stop := by
  unfold check.observe.range.array_declaration at h
  simp only [lift, bind_ok] at h
  obtain ⟨node, readStmt, h⟩ := bindOk h
  cases node <;> dsimp only at h <;> try (solve | simp at h)
  rename_i actual short init
  cases init with
  | some => simp at h
  | none =>
    dsimp only at h
    read_some declared, readType at h
    obtain ⟨full, modifiers⟩ := declared
    obtain ⟨base, converted, h⟩ := bindOk h
    obtain ⟨expected, extended, h⟩ := bindOk h
    read_true sameName at h
    read_true sameType at h
    rw [byteEq _ _ sameName] at readStmt
    have noModifiers : modifiers = 0#usize := of_decide_eq_true (Result.ok_injective h)
    rw [noModifiers] at readType
    unfold alloc.vec.partial_eq.PartialEqVec.eq at sameType
    split at sameType
    · rename_i lengths
      have equal := zippedBytesEq full.val expected.val lengths sameType
      have brackets : bytes "[]" = [91#u8, 93#u8] := rfl
      have fullType := equal.trans (extendBytes extended)
      rw [vecOfSliceBytes converted] at fullType
      exact ⟨addOne advanced, stmt, ident, short, full, atIndex read, nameRead, readStmt, readType,
        by simpa [brackets, Array.to_slice, Array.make] using fullType⟩
    · simp at sameType

private theorem fieldCacheSound (api : Syntax A S E) (a : A) (body : Slice S)
    (range : Range) (fields : alloc.vec.Vec Field) {index start stop : Usize} {field : Field}
    (atField : fields.val[index.val]? = some field)
    (h : ((do
      let item ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Field) fields index
      match item with
      | .Unavailable => ok (some start)
      | .Direct source _ ty =>
        let stmt ← check.observe.at body start
        match stmt with
        | none => ok none
        | some decl =>
          let ident ← check.observe.range.field_cache (alloc.vec.Vec.deref range.stem)
            (alloc.vec.Vec.deref source)
          let checked ← check.observe.range.array_declaration api a decl
            (alloc.vec.Vec.deref ident) (alloc.vec.Vec.deref ty)
          if checked then do
            let next ← start + 1#usize
            ok (some next)
          else ok none) : Result (Option Usize)) = .ok (some stop)) :
    FieldCache api a body range field start stop := by
  obtain ⟨item, fieldRead, h⟩ := bindOk h
  have same : item = field := Option.some.inj ((vecIndex fieldRead).symm.trans atField)
  subst item
  cases field with
  | Unavailable => exact (someEq h).symm
  | Direct source physical ty =>
    dsimp only at h
    read_some stmt, declRead at h
    obtain ⟨ident, madeName, h⟩ := bindOk h
    read_true checked at h
    obtain ⟨next, added, h⟩ := bindOk h
    obtain rfl := someEq h
    exact arrayAtSound api a declRead
      (by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using fieldCacheBytes madeName) checked added

private theorem cachesSound (api : Syntax A S E) (a : A) (body : Slice S)
    (layout : Layout) (range : Range) {start stop : Usize}
    (h : check.observe.range.declarations api a layout range body start = .ok (some stop)) :
    Caches api a body layout range start stop := by
  unfold check.observe.range.declarations at h
  simp only [lift, bind_ok] at h
  obtain ⟨full, fullLayout, h⟩ := bindOk h
  have meaning := completeSound layout full fullLayout
  cases full with
  | false =>
    refine Or.inr ⟨fun full => Bool.false_ne_true (meaning.mpr full), ?_⟩
    have walk := walkSound (items := layout.fields.val)
      (loop := check.observe.range.declarations_loop api a layout range body)
      (step := fun cursor index => do
        let item ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Field) layout.fields index
        match item with
        | .Unavailable => ok (some cursor)
        | .Direct source _ ty =>
          let stmt ← check.observe.at body cursor
          match stmt with
          | none => ok none
          | some decl =>
            let ident ← check.observe.range.field_cache (alloc.vec.Vec.deref range.stem)
              (alloc.vec.Vec.deref source)
            let checked ← check.observe.range.array_declaration api a decl
              (alloc.vec.Vec.deref ident) (alloc.vec.Vec.deref ty)
            if checked then do
              let next ← cursor + 1#usize
              ok (some next)
            else ok none)
      (examines := fun _ => FieldCache api a body range)
      (by
        intro cursor index
        rw [check.observe.range.declarations_loop.eq_1]
        by_cases inside : index.val < layout.fields.val.length
        · rw [ite_eq_left (show index < alloc.vec.Vec.len layout.fields from inside), ite_eq_left inside]
          simp only [Aeneas.Std.bind_assoc]
          congr 1
          funext item
          cases item <;> simp only [bind_ok, Aeneas.Std.bind_assoc]
          congr 1
          funext stmt
          cases stmt <;> simp only [bind_ok, Aeneas.Std.bind_assoc]
          congr 1
          funext ident
          congr 1
          funext checked
          cases checked <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_ok,
            Aeneas.Std.bind_assoc]
        · rw [ite_eq_right (show ¬ index < alloc.vec.Vec.len layout.fields from inside), ite_eq_right inside])
      (fun atField step => fieldCacheSound api a body range layout.fields atField step) h
    simpa using walk
  | true =>
    refine Or.inl ⟨meaning.mp rfl, ?_⟩
    cases authored : layout.authored_type with
    | none => simp [authored] at h
    | some ty =>
      rw [authored] at h
      read_some stmt, readDecl at h
      obtain ⟨ident, madeName, h⟩ := bindOk h
      read_true checked at h
      obtain ⟨next, advanced, h⟩ := bindOk h
      obtain rfl := someEq h
      exact ⟨ty, rfl, arrayAtSound api a readDecl
        (rangeNameSound (spelling := "_authored_states") madeName rfl) checked advanced⟩

private theorem bindingSound (api : Syntax A S E) (a : A) (group : Group) (body : Slice S)
    {index start stop : Usize} {output : Output}
    (itemAt : group.outputs.val[index.val]? = some output)
    (h : check.observe.inferred_binding api a group body start index = .ok (some stop)) :
    BindingRead api a group body index.val output start stop := by
  unfold check.observe.inferred_binding at h
  simp only [lift, bind_ok] at h
  obtain ⟨readOutput, fromOutput, h⟩ := bindOk h
  have : readOutput = output := Option.some.inj ((vecIndex fromOutput).symm.trans itemAt)
  subst readOutput
  unfold BindingRead
  cases bindingAt : output.binding with
  | none =>
    rw [bindingAt] at h
    exact (someEq h).symm
  | some binding =>
    rw [bindingAt] at h
    obtain ⟨first, firstRead, h⟩ := bindOk h
    have ⟨bounded, firstMatch⟩ := firstOutputLoopSound (alloc.vec.Vec.deref group.outputs)
      binding 0#usize first (by simp) firstRead
    rw [derefVal group.outputs] at bounded firstMatch
    refine ⟨first, bounded, firstMatch, ?_⟩
    by_cases firstHere : first.val = index.val
    · rw [ite_eq_left firstHere]
      have same : first = index := UScalar.eq_of_val_eq firstHere
      simp only [same, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨provider, fromInput, h⟩ := bindOk h
      refine ⟨provider, ?_, ?_⟩
      · simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using
          inferredInputSound (alloc.vec.Vec.deref group.inputs) binding fromInput
      cases provider with
      | none => exact (someEq h).symm
      | some sourceIndex =>
        obtain ⟨input, readInput, h⟩ := bindOk h
        cases actor : input.actor <;> simp only [actor] at h <;> try (solve | simp at h)
        rename_i id witness template
        read_some stmt, readStmt at h
        read_some value, readLocal at h
        read_true readName at h
        obtain ⟨next, added, h⟩ := bindOk h
        obtain rfl := someEq h
        have hashType : bytes "byte[32]" = [98#u8, 121#u8, 116#u8, 101#u8, 91#u8, 51#u8, 50#u8, 93#u8] := rfl
        exact ⟨input, id, witness, template, stmt, value, vecIndex readInput, actor, atIndex readStmt,
          by simpa [hashType, Array.to_slice, Array.make] using localRead api a readLocal,
          identRead api.astSilInst a readName, addOne added⟩
    · rw [ite_eq_right firstHere]
      have other : first ≠ index := fun eq => firstHere (congrArg UScalar.val eq)
      have different : (first != index) = true := by simpa
      rw [ite_eq_left different] at h
      exact (someEq h).symm

private theorem bindingsSound (api : Syntax A S E) (a : A) (group : Group) (body : Slice S)
    {start stop : Usize}
    (h : check.observe.inferred_bindings api a group body start = .ok (some stop)) :
    Walk (BindingRead api a group body) group.outputs.val 0 start stop := by
  have walk := walkSound (items := group.outputs.val)
    (loop := check.observe.inferred_bindings_loop api a group body)
    (step := check.observe.inferred_binding api a group body)
    (examines := BindingRead api a group body)
    (by intro cursor index; rw [check.observe.inferred_bindings_loop.eq_1]; rfl)
    (fun atOutput step => bindingSound api a group body atOutput step) h
  simpa using walk

private theorem rangeIndexSound (slotted : Slotted α) (slot : α → Slot)
    (readSlot : ∀ item, slotted.slot item = .ok (slot item)) (items : Slice α)
    {selected : Usize}
    (h : check.observe.range_index slotted items = .ok (some selected)) :
    RangeSelection slot items.val selected := by
  let prefixMatches (index found : Usize) : Prop :=
    ∀ j item, j < index.val → items.val[j]? = some item →
      match (slot item).range with
      | none => j ≠ found.val
      | some range => j = found.val ∧ 0 ≤ range.minimum.val ∧ range.minimum.val ≤ range.maximum.val
  have loop (found index : Usize) (room : index.val ≤ items.val.length)
      (foundEarlier : found.val = items.val.length ∨ found.val < index.val) (prefixOk : prefixMatches index found)
      (h : check.observe.range_index_loop slotted items found index = .ok (some selected)) :
      RangeSelection slot items.val selected := by
    generalize fuel : items.val.length - index.val = n
    induction n generalizing found index with
    | zero =>
      have past : ¬ index < items.len := by
        change ¬ index.val < items.val.length
        omega
      rw [check.observe.range_index_loop.eq_1, ite_eq_right past] at h
      obtain rfl := someEq h
      refine ⟨by omega, ?_⟩
      intro j item itemAt
      have inside := (List.getElem?_eq_some_iff.mp itemAt).choose
      exact prefixOk j item (by omega) itemAt
    | succ n ih =>
      have inside : index.val < items.val.length := by omega
      rw [check.observe.range_index_loop.eq_1, ite_eq_left (show index < items.len from inside)] at h
      obtain ⟨item, read, h⟩ := bindOk h
      have itemAt := sliceIndex read
      simp only [readSlot, bind_ok] at h
      cases isRange : (slot item).range with
      | none =>
        rw [isRange] at h
        obtain ⟨next, added, h⟩ := bindOk h
        have advances := addOne added
        apply ih found next (by omega) (by omega) _ h (by omega)
        intro j entry visited entryAt
        by_cases earlier : j < index.val
        · exact prefixOk j entry earlier entryAt
        · have : j = index.val := by omega
          subst j
          have same : entry = item := Option.some.inj (entryAt.symm.trans itemAt)
          subst entry
          rw [isRange]
          omega
      | some range =>
        rw [isRange] at h
        dsimp only at h
        by_cases already : (found != items.len) = true
        · rw [ite_eq_left already] at h
          simp at h
        rw [ite_eq_right already] at h
        by_cases negative : range.minimum < 0#i64
        · rw [ite_eq_left negative] at h
          simp at h
        rw [ite_eq_right negative] at h
        by_cases reversed : range.maximum < range.minimum
        · rw [ite_eq_left reversed] at h
          simp at h
        rw [ite_eq_right reversed] at h
        have absent : found.val = items.val.length := by simpa using already
        have lo : 0 ≤ range.minimum.val := by scalar_tac
        have ordered : range.minimum.val ≤ range.maximum.val := by scalar_tac
        obtain ⟨next, added, h⟩ := bindOk h
        have advances := addOne added
        apply ih index next (by omega) (by omega) _ h (by omega)
        intro j entry visited entryAt
        by_cases earlier : j < index.val
        · have checked := prefixOk j entry earlier entryAt
          cases entryRange : (slot entry).range with
          | none => omega
          | some oldRange =>
            rw [entryRange] at checked
            obtain ⟨oldIndex, _, _⟩ := checked
            omega
        · have : j = index.val := by omega
          subst j
          have same : entry = item := Option.some.inj (entryAt.symm.trans itemAt)
          subst entry
          rw [isRange]
          exact ⟨rfl, lo, ordered⟩
  exact loop items.len 0#usize (by simp) (Or.inl rfl) (by simp [prefixMatches]) h

private theorem countLimit : (IScalar.hcast .Usize core.num.I64.MAX).val ≤ I64.max.toNat := by
  rw [IScalar.hcast_val_eq]
  cases System.Platform.numBits_eq <;>
    simp [*, core.num.I64.MAX, I64.rMax, I64.max, I64.numBits]

private theorem groupSound (api : Syntax A S E) (a : A) (group : Group) (body : Slice S)
    (start stop : Usize) (singletonApp : Bool)
    (accepted : check.observe.check_group api a group body start singletonApp = .ok (some stop)) :
    GroupRead api a body singletonApp group start stop := by
  unfold check.observe.check_group at accepted
  simp only [lift, bind_ok] at accepted
  obtain ⟨covenant, generated, accepted⟩ := bindOk accepted
  read_some stmt, read at accepted
  read_some value, localAccepted at accepted
  read_true initializer at accepted
  have covSuffix : bytes "_cov_id" = [95#u8, 99#u8, 111#u8, 118#u8, 95#u8, 105#u8, 100#u8] := rfl
  have covType : bytes "byte[32]" = [98#u8, 121#u8, 116#u8, 101#u8, 91#u8, 51#u8, 50#u8, 93#u8] := rfl
  have declaration : CovenantRead api a group body start (alloc.vec.Vec.deref covenant) :=
    ⟨by simpa [covSuffix, Array.to_slice, Array.make, alloc.vec.Vec.deref] using generatedBytes generated,
      stmt, value, atIndex read,
      by simpa [covType, Array.to_slice, Array.make] using localRead api a localAccepted,
      identRead api.astSilInst a initializer⟩
  obtain ⟨afterCov, added, accepted⟩ := bindOk accepted
  by_cases tooManyInputs : alloc.vec.Vec.len group.inputs >
      IScalar.hcast .Usize core.num.I64.MAX
  · rw [ite_eq_left tooManyInputs] at accepted
    simp at accepted
  rw [ite_eq_right tooManyInputs] at accepted
  by_cases tooManyOutputs : alloc.vec.Vec.len group.outputs >
      IScalar.hcast .Usize core.num.I64.MAX
  · rw [ite_eq_left tooManyOutputs] at accepted
    simp at accepted
  rw [ite_eq_right tooManyOutputs] at accepted
  read_some inputRange, inputRangeRead at accepted
  read_some outputRange, outputRangeRead at accepted
  have finish {afterCounts : Usize}
      (cardinalities : Cardinalities api a group body
        (alloc.vec.Vec.deref covenant) inputRange outputRange afterCov afterCounts)
      (h : (do
        match ← check.observe.inferred_bindings api a group body afterCounts with
        | none => ok none
        | some afterHashes =>
          match ← check.observe.read_inputs api a group body afterHashes
            (alloc.vec.Vec.deref covenant) inputRange singletonApp with
          | none => ok none
          | some afterInputs =>
            check.observe.read_outputs api a group body afterInputs
              (alloc.vec.Vec.deref covenant) outputRange) = .ok (some stop)) :
      GroupRead api a body singletonApp group start stop := by
    read_some afterHashes, hashes at h
    read_some afterInputs, inputs at h
    exact ⟨_, _, _, afterCov, _, _, _, declaration, addOne added,
      Nat.le_trans (Nat.le_of_not_gt tooManyInputs) countLimit,
      Nat.le_trans (Nat.le_of_not_gt tooManyOutputs) countLimit,
      by
        have checked := rangeIndexSound Input.Insts.ValidatorCheckObserveSlotted Input.slot
          (by intro; rfl) (alloc.vec.Vec.deref group.inputs) inputRangeRead
        simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using checked,
      by
        have checked := rangeIndexSound Output.Insts.ValidatorCheckObserveSlotted Output.slot
          (by intro; rfl) (alloc.vec.Vec.deref group.outputs) outputRangeRead
        simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using checked,
      cardinalities, bindingsSound api a group body hashes,
      inputsSound api a group body _ _ singletonApp inputs, outputsSound api a group body _ _ h⟩
  -- The extraction duplicates the continuation across the fixed/ranged
  -- branches. Capture the cursor and its syntax evidence at each join.
  split at accepted
  case' isTrue =>
    rename_i fixedIn
    read_some inputGuard, inputGuardRead at accepted
    read_true countChecked at accepted
    obtain ⟨afterFixedIn, addedInput, accepted⟩ := bindOk accepted
    have inputCount : FixedInputCount api a group body (alloc.vec.Vec.deref covenant)
        inputRange afterCov afterFixedIn := by
      rw [FixedInputCount, ite_eq_left fixedIn]
      exact fixedCountSound api.astSilInst a inputGuardRead countChecked addedInput
  case' isFalse =>
    rename_i rangedIn
    let afterFixedIn := afterCov
    have inputCount : FixedInputCount api a group body (alloc.vec.Vec.deref covenant)
        inputRange afterCov afterFixedIn := by
      rw [FixedInputCount, ite_eq_right rangedIn]
  all_goals
    split at accepted
    case' isTrue =>
      rename_i fixedOut
      read_some outputGuard, outputGuardRead at accepted
      read_true countChecked at accepted
      obtain ⟨afterOut, addedOutput, accepted⟩ := bindOk accepted
      have outputCount : OutputCount api a group body (alloc.vec.Vec.deref covenant)
          outputRange afterFixedIn afterOut := by
        rw [OutputCount, ite_eq_left fixedOut]
        exact fixedCountSound api.astSilInst a outputGuardRead countChecked addedOutput
    case' isFalse =>
      rename_i rangedOut
      obtain ⟨output, outputAt, accepted⟩ := bindOk accepted
      cases hout : output.slot.range
      case none =>
        rw [hout] at accepted
        simp at accepted
      case' some range =>
        rw [hout] at accepted
        obtain ⟨part, suffix, accepted⟩ := bindOk accepted
        obtain ⟨excluded, fewer, accepted⟩ := bindOk accepted
        read_true countChecked at accepted
        obtain ⟨afterOut, addedOutput, accepted⟩ := bindOk accepted
        have outputCount : OutputCount api a group body (alloc.vec.Vec.deref covenant)
            outputRange afterFixedIn afterOut := by
          rw [OutputCount, ite_eq_right rangedOut]
          exact ⟨output, range, vecIndex outputAt, hout,
            rangeCountSound api a suffix fewer countChecked addedOutput⟩
  all_goals
    split at accepted
    · rename_i rangedIn
      obtain ⟨input, inputAt, accepted⟩ := bindOk accepted
      cases hin : input.slot.range with
      | none =>
        rw [hin] at accepted
        simp at accepted
      | some range =>
        rw [hin] at accepted
        obtain ⟨part, suffix, accepted⟩ := bindOk accepted
        obtain ⟨excluded, fewer, accepted⟩ := bindOk accepted
        read_true countChecked at accepted
        obtain ⟨afterBounds, addedBounds, accepted⟩ := bindOk accepted
        read_some afterCaches, caches at accepted
        apply finish (afterCounts := afterCaches) _ accepted
        refine ⟨afterFixedIn, afterOut, inputCount, outputCount, ?_⟩
        rw [RangedInputCount, ite_eq_left rangedIn]
        exact ⟨input, range, afterBounds, vecIndex inputAt, hin,
          rangeCountSound api a suffix fewer countChecked addedBounds, cachesSound api a body _ _ caches⟩
    · rename_i fixedIn
      apply finish (afterCounts := afterOut) _ accepted
      refine ⟨afterFixedIn, afterOut, inputCount, outputCount, ?_⟩
      rw [RangedInputCount, ite_eq_right fixedIn]

private theorem arrayBounds {api : Syntax A S E} {a : A} {body : Slice S}
    {ident : List U8} {ty : Slice U8} {start stop : Usize}
    (h : ArrayAt api a body ident ty start stop) :
    start.val ≤ stop.val ∧ stop.val ≤ body.val.length := by
  obtain ⟨advanced, _, _, _, _, atDecl, _, _, _, _⟩ := h
  have := indexInBounds atDecl
  omega

private theorem cachesBounds {api : Syntax A S E} {a : A} {body : Slice S}
    {layout : Layout} {range : Range} {start stop : Usize}
    (h : Caches api a body layout range start stop) (within : start.val ≤ body.val.length) :
    start.val ≤ stop.val ∧ stop.val ≤ body.val.length := by
  rcases h with ⟨_, _, _, array⟩ | ⟨_, walk⟩
  · exact arrayBounds array
  · apply walkBounds walk within
    intro _ field before after checked inside
    cases field with
    | Unavailable =>
      have same : after = before := checked
      subst after
      exact ⟨Nat.le_refl _, inside⟩
    | Direct => exact arrayBounds checked

private theorem fixedBounds {sil : ast.Sil A S E} {a : A} {body : Slice S}
    {covenant : Slice U8} {side : Side} {total start stop : Usize}
    (h : FixedCountAt sil a body side covenant total start stop) :
    start.val ≤ stop.val ∧ stop.val ≤ body.val.length := by
  obtain ⟨advanced, _, _, _, _, atGuard, _, _, _, _⟩ := h
  have := indexInBounds atGuard
  omega

private theorem rangeBounds {api : Syntax A S E} {a : A} {body : Slice S}
    {covenant : Slice U8} {side : Side} {range : Range} {total start stop : Usize}
    (h : RangeCountAt api a body side covenant range total start stop) :
    start.val ≤ stop.val ∧ stop.val ≤ body.val.length := by
  obtain ⟨advanced, _, _, _, _, _, _, _, _, _, _, atUpper, _, _, _, _⟩ := h
  have := indexInBounds atUpper
  omega

private theorem countsBounds {api : Syntax A S E} {a : A} {group : Group} {body : Slice S}
    {covenant : Slice U8} {inputRange outputRange start stop : Usize}
    (h : Cardinalities api a group body covenant inputRange outputRange start stop)
    (within : start.val ≤ body.val.length) : start.val ≤ stop.val ∧ stop.val ≤ body.val.length := by
  obtain ⟨afterFixedIn, afterOut, fixedIn, output, rangedIn⟩ := h
  unfold FixedInputCount at fixedIn
  unfold OutputCount at output
  unfold RangedInputCount at rangedIn
  dsimp only at fixedIn output rangedIn
  have first : start.val ≤ afterFixedIn.val ∧ afterFixedIn.val ≤ body.val.length := by
    split at fixedIn
    · exact fixedBounds fixedIn
    · obtain rfl := fixedIn
      exact ⟨Nat.le_refl _, within⟩
  have second : afterFixedIn.val ≤ afterOut.val ∧ afterOut.val ≤ body.val.length := by
    split at output
    · exact fixedBounds output
    · obtain ⟨_, _, _, _, range⟩ := output
      exact rangeBounds range
  have third : afterOut.val ≤ stop.val ∧ stop.val ≤ body.val.length := by
    split at rangedIn
    · obtain ⟨_, _, _, _, _, bounds, caches⟩ := rangedIn
      have room := rangeBounds bounds
      have cached := cachesBounds caches room.2
      exact ⟨Nat.le_trans room.1 cached.1, cached.2⟩
    · obtain rfl := rangedIn
      exact ⟨Nat.le_refl _, second.2⟩
  exact ⟨Nat.le_trans first.1 (Nat.le_trans second.1 third.1), third.2⟩

private theorem bindingBounds {api : Syntax A S E} {a : A} {group : Group} {body : Slice S}
    {ordinal : Nat} {output : Output} {start stop : Usize}
    (h : BindingRead api a group body ordinal output start stop)
    (within : start.val ≤ body.val.length) :
    start.val ≤ stop.val ∧ stop.val ≤ body.val.length := by
  unfold BindingRead at h
  split at h
  · obtain rfl := h
    exact ⟨Nat.le_refl _, within⟩
  · obtain ⟨_, _, _, h⟩ := h
    split at h
    · obtain ⟨provider, _, h⟩ := h
      cases provider with
      | none =>
        obtain rfl := (show stop = start from h)
        exact ⟨Nat.le_refl _, within⟩
      | some =>
        obtain ⟨_, _, _, _, _, _, _, _, atDecl, _, _, advanced⟩ := h
        have := indexInBounds atDecl
        omega
    · obtain rfl := h
      exact ⟨Nat.le_refl _, within⟩

private theorem inputBounds {api : Syntax A S E} {a : A} {group : Group} {body : Slice S}
    {selection : Selection} {singletonApp : Bool}
    {ordinal : Nat} {input : Input} {start stop : Usize}
    (h : InputRead api a group body selection singletonApp ordinal input start stop) :
    start.val ≤ stop.val ∧ stop.val ≤ body.val.length := by
  obtain ⟨_, _, _, atFirst, _, h⟩ := h
  split at h
  · obtain ⟨_, _, _, _, _, _, atSecond, _, advanced⟩ := h
    have := indexInBounds atSecond
    omega
  · obtain ⟨_, advanced⟩ := h
    have := indexInBounds atFirst
    omega

private theorem outputBounds {api : Syntax A S E} {a : A} {group : Group} {body : Slice S}
    {selection : Selection} {ordinal : Nat} {output : Output} {start stop : Usize}
    (h : OutputRead api a group body selection ordinal output start stop)
    (within : start.val ≤ body.val.length) : start.val ≤ stop.val ∧ stop.val ≤ body.val.length := by
  unfold OutputRead at h
  split at h
  · obtain rfl := h
    exact ⟨Nat.le_refl _, within⟩
  · obtain ⟨_, _, _, _, atIndex, _, _, advanced⟩ := h
    have := indexInBounds atIndex
    omega

/-- Each group consumes a nonempty span ending within the retained body. -/
theorem groupBounds {api : Syntax A S E} {a : A} {group : Group} {body : Slice S}
    {singletonApp : Bool} {start stop : Usize}
    (h : GroupRead api a body singletonApp group start stop) :
    start.val < stop.val ∧ stop.val ≤ body.val.length := by
  obtain ⟨_, _, _, afterCov, _, _, _, ⟨_, _, _, atCov, _, _⟩, advanced, _, _, _, _,
    counts, bindings, inputs, outputs⟩ := h
  have room : afterCov.val ≤ body.val.length := by have := indexInBounds atCov; omega
  have bounds := countsBounds counts room
  have hashes := walkBounds bindings bounds.2 bindingBounds
  have states := walkBounds inputs hashes.2 (fun checked _ => inputBounds checked)
  have slots := walkBounds outputs states.2 outputBounds
  omega

/-- A successful observation check consumes the requested groups in source
order, starting from the supplied Sil prefix boundary. -/
theorem sound (api : Syntax A S E) (a : A) (groups : Slice Group) (body : Slice S)
    (start stop : Usize) (singletonApp : Bool)
    (accepted : check.observe.check api a groups body start singletonApp = .ok (some stop)) :
    Reads api a groups body singletonApp start stop := by
  unfold check.observe.check at accepted
  dsimp only at accepted
  split at accepted
  · simp at accepted
  · rename_i inside
    have startInside : start.val ≤ body.val.length := Nat.le_of_not_gt inside
    have walk := walkSound (items := groups.val)
      (loop := fun cursor index => check.observe.check_loop api a groups body cursor singletonApp index)
      (step := fun cursor index => do
        let group ← Slice.index_usize groups index
        check.observe.check_group api a group body cursor singletonApp)
      (examines := fun _ => GroupRead api a body singletonApp)
      (by
        intro cursor index
        rw [check.observe.check_loop.eq_1]
        by_cases inside : index.val < groups.val.length
        · rw [ite_eq_left (show index < groups.len from inside), ite_eq_left inside]
          exact (Aeneas.Std.bind_assoc _ _ _).symm
        · rw [ite_eq_right (show ¬ index < groups.len from inside), ite_eq_right inside])
      (by
        intro cursor index next group itemAt read
        obtain ⟨item, atItem, checked⟩ := bindOk read
        have equal : item = group := Option.some.inj ((sliceIndex atItem).symm.trans itemAt)
        subst item
        exact groupSound api a group body cursor next singletonApp checked)
      accepted
    have ordered : Walk (fun _ => GroupRead api a body singletonApp) groups.val 0 start stop := by
      simpa using walk
    obtain ⟨moved, within⟩ := walkBounds ordered startInside (fun h _ =>
      let bounds := groupBounds h
      ⟨Nat.le_of_lt bounds.1, bounds.2⟩)
    exact ⟨moved, within, ordered⟩

end Observed
