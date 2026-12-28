import ConstantsSpec
import ReaderProof

open Aeneas Aeneas.Std Aeneas.Std.WP Validator ReaderProof ConstantsSpec
open Validator.check.constants

namespace Constants

variable {A C T S E R Id : Type*}

private theorem derefVal (v : alloc.vec.Vec α) : v.deref.val = v.val := by
  simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]

private theorem equalVal {l r : Slice U8} (h : equal l r = .ok true) : l.val = r.val :=
  congrArg Slice.val (byteEq l r h)

private theorem guard {p : Prop} [Decidable p] {m : Result α} {x : α} {err : α}
    (h : (if p then m else .ok err) = .ok x) (different : err ≠ x) : p ∧ m = .ok x := by
  by_cases hp : p <;> simp_all

private theorem passed {m : Result Bool} {k : Result α} {x err : α}
    (h : (do let b ← m; if b then k else .ok err) = .ok x) (different : err ≠ x) :
    m = .ok true ∧ k = .ok x := by
  obtain ⟨b, read, rest⟩ := bindOk h
  obtain ⟨rfl, rest⟩ := guard rest different
  exact ⟨read, rest⟩

private theorem equalIff {l r : Slice U8} {b : Bool} (h : equal l r = .ok b) :
    b = true ↔ l.val = r.val := by
  have spec := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 l r
    (fun _ _ => by simp [spec_ok])
  change core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 l r = .ok b at h
  rw [h] at spec
  exact ((spec_ok _).mp spec).trans ⟨congrArg Slice.val, Slice.ext _ _⟩

private theorem addVal {i n j : Usize} (h : (i + n : Result Usize) = .ok j) :
    j.val = i.val + n.val := by
  have spec := UScalar.add_equiv i n
  rw [h] at spec
  exact spec.2.1

private theorem advance {i j : Usize} (h : (i + 1#usize : Result Usize) = .ok j) :
    j.val = i.val + 1 := by simpa using addVal h

private theorem indexed {s : Slice α} {i : Usize} {x : α} (inside : i.val < s.val.length)
    (h : Slice.index_usize s i = .ok x) : s.val[i.val] = x := by
  exact Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans (sliceIndex h))

private theorem pushVal {v out : alloc.vec.Vec α} {x : α}
    (h : v.push x = .ok out) : out.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h <;> simp at h
  rw [← h]
  simp [alloc.vec.Vec.from, alloc.vec.Vec.val]

/-- Inverting the byte reader gives all literal elements, in their original
order. The accumulator is arbitrary so the lemma applies at each loop step. -/
private theorem bytesLoop (sil : ast.Sil A S E) (a : A) (values : Slice E)
    (acc out : alloc.vec.Vec U8) (i : Usize)
    (h : ast.bytes_loop sil a values acc i = .ok (some out)) :
    ∃ payload, List.Forall₂ (fun child byte => sil.expr a child = .ok (.Byte byte))
      (values.val.drop i.val) payload ∧ out.val = acc.val ++ payload := by
  generalize fuelEq : values.val.length - i.val = fuel
  induction fuel generalizing i acc with
  | zero =>
    have outside : ¬ i < values.len := by change ¬ i.val < values.val.length; omega
    rw [ast.bytes_loop.eq_def, ite_eq_right outside] at h
    have done : acc = out := by simpa using h
    have drop : values.val.drop i.val = [] := List.drop_eq_nil_iff.mpr (by omega)
    exact ⟨[], drop ▸ .nil, by simp [done]⟩
  | succ fuel ih =>
    have inside : i.val < values.val.length := by omega
    rw [ast.bytes_loop.eq_def, ite_eq_left (show i < values.len from inside)] at h
    obtain ⟨child, read, h⟩ := bindOk h
    obtain ⟨expr, view, h⟩ := bindOk h
    cases expr <;> try (simp at h; done)
    rename_i byte
    obtain ⟨acc', pushed, h⟩ := bindOk h
    obtain ⟨j, plus, h⟩ := bindOk h
    have jVal := advance plus
    obtain ⟨tail, linked, payload⟩ := ih acc' j h (by omega)
    rw [jVal] at linked
    rw [List.drop_eq_getElem_cons inside, indexed inside read]
    exact ⟨byte :: tail, .cons view linked, by rw [payload, pushVal pushed, List.append_assoc]; rfl⟩

private theorem bytesSound (sil : ast.Sil A S E) (a : A) (e : E)
    {out : alloc.vec.Vec U8} (h : ast.bytes sil a e = .ok (some out)) :
    ByteLiteral sil a e out.val := by
  unfold ast.bytes at h
  obtain ⟨expr, view, h⟩ := bindOk h
  cases expr <;> try (simp at h; done)
  rename_i ty values
  cases ty <;> try (simp at h; done)
  rename_i size
  have sizeEq : size = values.len := by
    by_contra different
    simp [different] at h
  simp [sizeEq] at h
  obtain ⟨payload, linked, eqPayload⟩ := bytesLoop sil a values _ out 0#usize h
  have empty : (alloc.vec.Vec.with_capacity U8 values.len).val = [] := rfl
  rw [empty, List.nil_append] at eqPayload
  rw [eqPayload]
  have rel : List.Forall₂ (fun child byte => sil.expr a child = .ok (.Byte byte))
      values.val payload := by simpa using linked
  exact ⟨size, values, view, by rw [sizeEq]; exact rel.length_eq, rel⟩

private theorem fixedDimSound {dim : Dim} {n : Usize}
    (h : fixed_dim dim n = .ok true) : dim = .Fixed n := by
  cases dim <;> simp_all [fixed_dim]

private theorem sameDimSound {l r : Dim} (h : same_dim l r = .ok true) : l = r := by
  cases l <;> cases r <;> simp_all [same_dim, lift]
  rename_i left right
  apply alloc.vec.Vec.ext
  simpa only [derefVal] using equalVal h

private theorem vecIndex {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok x) :
    v.val[i.val]? = some x := by
  exact sliceIndex (s := v.slice) h

private theorem byteConstantSound (api : Syntax A C T S E) (a : A) (contract : C)
    (i : Usize) (label payload : Slice U8)
    (h : byte_constant api a contract i label payload = .ok true) :
    ∃ actual, api.constant a contract i = .ok (some actual) ∧
      ByteConstant api.termsTreeInst.astSilInst a actual label.val payload.val := by
  unfold byte_constant at h
  obtain ⟨o, read, h⟩ := bindOk h
  cases o with
  | none => simp at h
  | some actual =>
    dsimp only at h
    obtain ⟨labelEq, h⟩ := passed h (show false ≠ true by decide)
    obtain ⟨o, byteExpr, h⟩ := bindOk h
    cases o with
    | none => simp at h
    | some bytes =>
      dsimp only at h
      obtain ⟨isBuiltin, h⟩ := guard h (show false ≠ true by decide)
      simp only [lift, bind_ok] at h
      obtain ⟨base, h⟩ := passed h (show false ≠ true by decide)
      obtain ⟨oneDim, h⟩ := guard h (show false ≠ true by decide)
      obtain ⟨dim, readDim, h⟩ := bindOk h
      obtain ⟨dimEq, payloadEq⟩ := passed h (show false ≠ true by decide)
      have typeBase : actual.ty.base.val = byteName := by
        have b := equalVal base
        simpa [derefVal, byteName, Array.val_to_slice, Array.make] using b
      have typeDims : actual.ty.dims.val = [.Fixed bytes.len] := by
        have head := vecIndex readDim
        rw [fixedDimSound dimEq] at head
        have len : actual.ty.dims.val.length = 1 := by
          exact congrArg UScalar.val oneDim
        cases dimsEq : actual.ty.dims.val with
        | nil => simp [dimsEq] at len
        | cons hd tl =>
          simp [dimsEq] at head len
          simp [head, len]
      have samePayload : bytes.val = payload.val := by
        simpa only [derefVal] using equalVal payloadEq
      refine ⟨actual, read, equalVal labelEq,
        ⟨bytes.len, ?_, by simp [typeView, typeBase, isBuiltin, typeDims]⟩, ?_⟩
      · rw [← samePayload]; rfl
      · rw [← samePayload]; exact bytesSound _ _ _ byteExpr

private theorem subVal {i n j : Usize} (h : (i - n : Result Usize) = .ok j) :
    n.val ≤ i.val ∧ j.val = i.val - n.val := by
  have spec := UScalar.sub_equiv i n
  rw [h] at spec
  exact ⟨spec.1, by have := spec.2.1; omega⟩

private theorem sameDimsLoop (source target : Slice Dim) (offset i : Usize)
    (len : target.val.length = offset.val + source.val.length)
    (h : same_dims_loop source target offset i = .ok true) :
    target.val.drop (offset.val + i.val) = source.val.drop i.val := by
  generalize fuelEq : source.val.length - i.val = fuel
  induction fuel generalizing i with
  | zero =>
    rw [List.drop_eq_nil_iff.mpr (by omega : source.val.length ≤ i.val)]
    exact List.drop_eq_nil_iff.mpr (by omega)
  | succ fuel ih =>
    have hi : i.val < source.val.length := by omega
    rw [same_dims_loop.eq_def, ite_eq_left (show i < source.len from hi)] at h
    obtain ⟨src, readSrc, h⟩ := bindOk h
    obtain ⟨atTarget, added, h⟩ := bindOk h
    obtain ⟨dst, readDst, h⟩ := bindOk h
    obtain ⟨equalDim, h⟩ := passed h (show false ≠ true by decide)
    obtain ⟨j, next, h⟩ := bindOk h
    have jVal := advance next
    have pos := addVal added
    have ht : atTarget.val < target.val.length := by omega
    have after := ih j h (by omega)
    rw [jVal, ← Nat.add_assoc, ← pos] at after
    rw [← pos, List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons ht,
      indexed hi readSrc, indexed ht readDst, sameDimSound equalDim, after]

private theorem sameDimsSound {source target : Slice Dim} {offset : Usize}
    (h : same_dims source target offset = .ok true) :
    target.val.drop offset.val = source.val := by
  unfold same_dims at h
  dsimp only at h
  split at h
  · simp at h
  · obtain ⟨len, sub, h⟩ := bindOk h
    split at h
    · simp at h
    · rename_i eqLen
      have same : source.val.length = len.val := by
        simpa using eqLen
      obtain ⟨fit, lenVal⟩ := subVal sub
      change offset.val ≤ target.val.length at fit
      change len.val = target.val.length - offset.val at lenVal
      have length : target.val.length = offset.val + source.val.length := by omega
      simpa using sameDimsLoop source target offset 0#usize length h

private theorem oneDim {v : alloc.vec.Vec Dim} {dim : Dim}
    (len : v.len = 1#usize) (head : v.val[0]? = some dim) : v.val = [dim] := by
  have length : v.val.length = 1 := congrArg UScalar.val len
  cases hv : v.val with
  | nil => simp [hv] at length
  | cons first rest =>
    simp [hv] at length head
    simp [head, length]

private theorem byteTypeBase {base : alloc.vec.Vec U8} {fits}
    (h : equal base.deref
      (Array.make 4#usize [98#u8, 121#u8, 116#u8, 101#u8] fits).to_slice = .ok true) :
    base.val = byteName := by
  simpa [derefVal, byteName, Array.val_to_slice, Array.make] using equalVal h

/-- Resolving an authored type preserves its array dimensions, except for
the inner width introduced by handle lowering or the explicit state shape. -/
private theorem sharedTypeSound {source : Shared Id E} {target : Validator.check.constants.Type}
    (h : shared_type source target = .ok true) : typeView target = sharedType source := by
  unfold sharedType
  cases stateView : source.state with
  | some state =>
    simp only [shared_type, stateView] at h
    split at h
    · simp at h
    · rename_i isCustom
      obtain ⟨base, h⟩ := passed h (show false ≠ true by decide)
      have baseEq : target.base.val = state.name.val := by
        simpa only [derefVal] using (equalVal base).symm
      have builtin : target.builtin = false := by simpa using isCustom
      have dimensions : target.dims.val = state.dim.toList := by
        cases dimView : state.dim with
        | none =>
          rw [dimView] at h
          simpa [alloc.vec.Vec.is_empty] using h
        | some dim =>
          rw [dimView] at h
          obtain ⟨length, h⟩ := guard h (show false ≠ true by decide)
          obtain ⟨actual, read, same⟩ := bindOk h
          have head := vecIndex read
          rw [← sameDimSound same] at head
          exact oneDim length head
      simp [typeView, baseEq, builtin, dimensions]
  | none =>
    simp only [shared_type, stateView] at h
    obtain ⟨nominal, checkNominal, h⟩ := bindOk h
    have classification : nominal = true ↔ source.actor_handle = true ∨
        (source.authored_type.builtin = false ∧
          (source.authored_type.base.val = covIdName ∨ source.authored_type.base.val = p2shName)) := by
      simp only [lift, bind_ok] at checkNominal
      split at checkNominal
      · simp_all
      · rename_i noHandle
        split at checkNominal
        · simp_all
        · rename_i custom
          obtain ⟨isCovId, cov, checkNominal⟩ := bindOk checkNominal
          have covEq : isCovId = true ↔ source.authored_type.base.val = covIdName := by
            simpa [derefVal, covIdName, Array.val_to_slice, Array.make] using equalIff cov
          cases isCovId
          · simp only [Bool.false_eq_true, ite_false] at checkNominal covEq
            have spkEq : nominal = true ↔ source.authored_type.base.val = p2shName := by
              simpa [derefVal, p2shName, Array.val_to_slice, Array.make] using equalIff checkNominal
            simpa [noHandle, (show source.authored_type.builtin = false by simpa using custom),
              (show source.authored_type.base.val ≠ covIdName by simpa using covEq)] using spkEq
          · simp_all
    dsimp only [typeView]
    simp only [← classification]
    cases nominal with
    | true =>
      simp only [ite_true] at h ⊢
      obtain ⟨builtin, h⟩ := guard h (show false ≠ true by decide)
      simp only [lift, bind_ok] at h
      obtain ⟨base, h⟩ := passed h (show false ≠ true by decide)
      obtain ⟨empty, _, h⟩ := bindOk h
      cases empty <;> simp at h
      obtain ⟨dim, read, h⟩ := bindOk h
      obtain ⟨dimEq, dimsEq⟩ := passed h (show false ≠ true by decide)
      have head := vecIndex read
      rw [fixedDimSound dimEq] at head
      have tail := sameDimsSound dimsEq
      simp only [derefVal] at tail
      have dims : target.dims.val = .Fixed 32#usize :: source.authored_type.dims.val := by
        cases view : target.dims.val with
        | nil => simp [view] at head
        | cons first rest => simp_all
      simp [byteTypeBase base, builtin, dims]
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h ⊢
      cases actorEnum : source.actor_enum <;>
        cases sourceBuiltin : source.authored_type.builtin <;>
        simp only [actorEnum, sourceBuiltin, ite_true, Bool.false_eq_true, ite_false, bind_ok] at h ⊢ <;>
        obtain ⟨builtin, h⟩ := guard h (show false ≠ true by decide) <;>
        obtain ⟨base, dims⟩ := passed h (show false ≠ true by decide) <;>
        have arrayShape := sameDimsSound dims <;>
        have baseEq := equalVal base <;>
        simp [derefVal, Array.val_to_slice, Array.make] at baseEq arrayShape <;>
        simp only [baseEq, arrayShape, builtin, intName]


variable (api : Syntax A C T S E) (copy : core.marker.Copy Id)
  (resolve : expression.Resolution R E Id) (a : A) (r : R) (contract : C)

private theorem namedDimensionSound {dim : Dim} {label : alloc.vec.Vec U8}
    (h : expression.named_dimension dim label.deref = .ok true) : dim = .Constant label := by
  cases dim <;> simp_all only [expression.named_dimension, Result.ok.injEq, Bool.false_eq_true]
  rename_i actual
  apply congrArg Dim.Constant
  apply alloc.vec.Vec.ext
  simpa only [derefVal] using equalVal h

private theorem dimensionSound (source : E) (id : Id) (i : Usize) (expected actual : Dim)
    (named : Bool)
    (tested : (match expected with
      | .Dynamic => Result.ok false
      | .Inferred => Result.ok false
      | .Fixed _ => Result.ok false
      | .Constant _ => Result.ok true) = .ok named)
    (h : (if named then do
      let bound ← resolve.dimension r id source i
      match bound with
      | none => same_dim expected actual
      | some label => expression.named_dimension actual label.deref
    else same_dim expected actual) = .ok true) :
    DimensionMatches resolve r id source i expected actual := by
  cases expected <;> cases (Result.ok_injective tested)
  case Constant expected =>
    obtain ⟨bound, read, h⟩ := bindOk (m := resolve.dimension r id source i) h
    refine ⟨bound, read, ?_⟩
    cases bound with
    | none => exact (sameDimSound h).symm
    | some label => exact namedDimensionSound h
  all_goals simp only [Bool.false_eq_true, ite_false] at h; exact (sameDimSound h).symm

private def arrayCompare (offset : Bool) (resolve : expression.Resolution R E Id) (r : R)
    (id : Id) (source : E) (authored retained : alloc.vec.Vec Dim) (i : Usize) : Result Bool :=
  if offset then expression.same_array_loop0 resolve r id source authored retained i
  else expression.same_array_loop1 resolve r id source authored retained i

private theorem arrayDimStep (offset : Bool) (source : E) (id : Id)
    (authored retained : alloc.vec.Vec Dim) (i : Usize) (hi : i.val < authored.val.length)
    (h : arrayCompare offset resolve r id source authored retained i = .ok true) :
    ∃ expected actual j, authored.val[i.val]? = some expected ∧
      retained.val[(if offset then 1 else 0) + i.val]? = some actual ∧
      DimensionMatches resolve r id source i expected actual ∧ j.val = i.val + 1 ∧
      arrayCompare offset resolve r id source authored retained j = .ok true := by
  cases offset <;>
    simp only [arrayCompare, Bool.false_eq_true, ite_false, ite_true] at h ⊢ <;>
    first
    | rw [expression.same_array_loop1.eq_def, ite_eq_left (show i < authored.len from hi)] at h
    | rw [expression.same_array_loop0.eq_def, ite_eq_left (show i < authored.len from hi)] at h
  all_goals
    obtain ⟨expected, readExpected, h⟩ := bindOk h
    obtain ⟨pos, addPos, h⟩ := bindOk h
    obtain ⟨actual, readActual, h⟩ := bindOk h
    obtain ⟨named, isNamed, h⟩ := bindOk h
    obtain ⟨matched, rest⟩ := passed h (show false ≠ true by decide)
    obtain ⟨j, next, rest⟩ := bindOk rest
    have dim := dimensionSound resolve r source id i expected actual named isNamed matched
    have posVal := addVal addPos
    have read := vecIndex readActual
    rw [posVal] at read
    exact ⟨expected, actual, j, vecIndex readExpected, read, dim, advance next, rest⟩

private theorem arrayDimsSound (offset : Bool) (source : E) (id : Id)
    (authored retained : alloc.vec.Vec Dim) (i k : Usize) (before : i.val ≤ k.val)
    (h : arrayCompare offset resolve r id source authored retained i = .ok true)
    (expected : Dim) (read : authored.val[k.val]? = some expected) :
    ∃ actual, retained.val[(if offset then 1 else 0) + k.val]? = some actual ∧
      DimensionMatches resolve r id source k expected actual := by
  have inside := (List.getElem?_eq_some_iff.mp read).1
  generalize distance : k.val - i.val = fuel
  induction fuel generalizing i with
  | zero =>
    have same : i = k := UScalar.eq_of_val_eq (by omega)
    subst i
    obtain ⟨expected', actual, _, read', matched, resolved, _, _⟩ :=
      arrayDimStep resolve r offset source id authored retained k inside h
    cases Option.some.inj (read'.symm.trans read)
    exact ⟨actual, matched, resolved⟩
  | succ fuel ih =>
    obtain ⟨_, _, j, _, _, _, jVal, rest⟩ :=
      arrayDimStep resolve r offset source id authored retained i (by omega) h
    exact ih j (by omega) rest (by omega)

private theorem arrayStateSound (id : Id) (source : E)
    (authored retained : Validator.check.constants.Type)
    (state : Option (alloc.vec.Vec U8)) (read : resolve.state_type r id source = .ok state)
    (h : (match state with
      | none =>
        if authored.builtin = retained.builtin then equal authored.base.deref retained.base.deref
        else .ok false
      | some label =>
        if retained.builtin then .ok false else equal label.deref retained.base.deref) = .ok true) :
    ArrayStateBase resolve r id source authored retained [] := by
  refine ⟨state, read, rfl, ?_⟩
  cases state with
  | none =>
    obtain ⟨builtin, nameEq⟩ := guard h (show false ≠ true by decide)
    exact ⟨builtin.symm, by simpa [derefVal] using (equalVal nameEq).symm⟩
  | some label =>
    dsimp only at h
    split at h
    · simp at h
    · rename_i custom
      exact ⟨Bool.eq_false_of_not_eq_true custom,
        by simpa [derefVal] using (equalVal h).symm⟩

private theorem arraySound (source target : E) (id : Id)
    (h : expression.same_array api copy resolve a r id source target = .ok true) :
    ArrayMatches api resolve a r id source target := by
  unfold expression.same_array at h
  obtain ⟨o, readSource, h⟩ := bindOk h
  cases o with
  | none => simp at h
  | some sourceType =>
  obtain ⟨o, readTarget, h⟩ := bindOk h
  cases o with
  | none => simp at h
  | some targetType =>
  obtain ⟨o, viewSource, h⟩ := bindOk h
  cases o with
  | none => simp at h
  | some authored =>
  obtain ⟨o, viewTarget, h⟩ := bindOk h
  cases o with
  | none => simp at h
  | some retained =>
  obtain ⟨builtin, classified, h⟩ := bindOk h
  let nominal := authored.builtin = false ∧ authored.base.val = p2shName
  have classification : (nominal → resolve.array_builtin r id source = .ok builtin) ∧
      (¬ nominal → builtin = false) := by
    simp [lift] at classified
    by_cases builtIn : authored.builtin = true
    · simp [builtIn, nominal] at classified ⊢
      exact classified
    · have custom := Bool.eq_false_of_not_eq_true builtIn
      simp only [custom, Bool.false_eq_true, ite_false] at classified
      obtain ⟨spk, compared, classified⟩ := bindOk classified
      have spkIff : spk = true ↔ authored.base.val = p2shName := by
        simpa [p2shName, derefVal, Array.val_to_slice, Array.make] using equalIff compared
      cases spk with
      | false =>
        have other : ¬ authored.base.val = p2shName := by simpa using spkIff
        simp [nominal, other] at classified ⊢
        exact classified
      | true =>
        have same := spkIff.mp rfl
        simp [nominal, custom, same]
        exact classified
  refine ⟨sourceType, targetType, authored, retained, ?_⟩
  cases builtin with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨stateName, stateRead, h⟩ := bindOk h
    obtain ⟨base, h⟩ := passed h (show false ≠ true by decide)
    have state := arrayStateSound resolve r id source authored retained stateName stateRead base
    obtain ⟨len, subtracted, h⟩ := bindOk h
    split at h
    · simp at h
    · rename_i sameLen
      have length : retained.dims.val.length = authored.dims.val.length := by
        have eq : len.val = authored.dims.val.length := by simpa using sameLen
        have valEq := (subVal subtracted).2
        change len.val = retained.dims.val.length - (0 : Nat) at valEq
        omega
      refine ⟨[], readSource, readTarget, viewSource, viewTarget, ?_, rfl, by simpa using length, ?_⟩
      · unfold ArrayBase
        by_cases isNominal : nominal
        · rw [ite_eq_left isNominal]
          exact ⟨false, classification.1 isNominal, state⟩
        · rwa [ite_eq_right isNominal]
      · intro i expected read
        simpa using arrayDimsSound resolve r false source id authored.dims retained.dims 0#usize
          i (by simp) h expected read
  | true =>
    have isNominal : nominal := by
      by_contra other
      have impossible := classification.2 other
      contradiction
    simp only [ite_true, lift, bind_ok] at h
    obtain ⟨builtIn, h⟩ := guard h (show false ≠ true by decide)
    obtain ⟨base, h⟩ := passed h (show false ≠ true by decide)
    obtain ⟨empty, _, h⟩ := bindOk h
    cases empty <;> simp at h
    obtain ⟨dim, readHead, h⟩ := bindOk h
    obtain ⟨width, h⟩ := passed h (show false ≠ true by decide)
    obtain ⟨len, subtracted, h⟩ := bindOk h
    split at h
    · rename_i equalLen
      have eq : len.val = authored.dims.val.length := equalLen
      obtain ⟨fit, valEq⟩ := subVal subtracted
      change 1 ≤ retained.dims.val.length at fit
      change len.val = retained.dims.val.length - 1 at valEq
      have head := vecIndex readHead
      rw [fixedDimSound width] at head
      have first : retained.dims.val.take 1 = [.Fixed 32#usize] := by
        cases hd : retained.dims.val with
        | nil => simp [hd] at head
        | cons first rest => simpa [hd] using head
      refine ⟨[.Fixed 32#usize], readSource, readTarget, viewSource, viewTarget, ?_, first, by simp; omega, ?_⟩
      · unfold ArrayBase
        rw [ite_eq_left isNominal]
        exact ⟨true, classification.1 isNominal, builtIn, byteTypeBase base, rfl⟩
      · intro i expected read
        exact arrayDimsSound resolve r true source id authored.dims retained.dims 0#usize
          i (by simp) h expected read
    · simp at h


private theorem startsLoopSound (text pre : Slice U8) (room : pre.val.length ≤ text.val.length)
    (i : Usize) (b : Bool) (h : expression.starts_with_loop text pre i = .ok b) :
    b = true ↔ (text.val.drop i.val).take (pre.val.length - i.val) = pre.val.drop i.val := by
  generalize remaining : pre.val.length - i.val = fuel
  induction fuel generalizing i with
  | zero =>
    have outside : ¬ i < pre.len := by change ¬ i.val < pre.val.length; omega
    rw [expression.starts_with_loop.eq_def, ite_eq_right outside] at h
    have bit : b = true := (Result.ok_injective h).symm
    have drop := List.drop_eq_nil_iff.mpr (by omega : pre.val.length ≤ i.val)
    simp [bit, drop]
  | succ fuel ih =>
    have inside : i.val < pre.val.length := by omega
    have textInside : i.val < text.val.length := by omega
    rw [expression.starts_with_loop.eq_def, ite_eq_left (show i < pre.len from inside)] at h
    obtain ⟨actual, readActual, h⟩ := bindOk h
    obtain ⟨expected, readExpected, h⟩ := bindOk h
    rw [List.drop_eq_getElem_cons (l := text.val) textInside,
      List.drop_eq_getElem_cons (l := pre.val) inside,
      indexed textInside readActual, indexed inside readExpected, List.take_succ_cons, List.cons.injEq]
    by_cases same : actual = expected
    · simp [same] at h
      obtain ⟨j, plus, rest⟩ := bindOk h
      have jVal := advance plus
      have tail := ih j rest (by omega)
      rw [jVal] at tail
      simpa [same] using tail
    · have cannot : (actual != expected) = true := by simpa using same
      rw [ite_eq_left cannot] at h
      have bit : b = false := (Result.ok_injective h).symm
      simp [same, bit]

private theorem startsSound {text pre : Slice U8} {b : Bool}
    (h : expression.starts_with text pre = .ok b) :
    b = true ↔ text.val.take pre.val.length = pre.val := by
  unfold expression.starts_with at h
  dsimp only at h
  split at h
  · rename_i tooLong
    have bit : b = false := (Result.ok_injective h).symm
    have different : text.val.take pre.val.length ≠ pre.val := by
      intro same
      have length := congrArg List.length same
      rw [List.length_take] at length
      change text.val.length < pre.val.length at tooLong
      omega
    simp [bit, different]
  · rename_i enough
    have room : pre.val.length ≤ text.val.length := Nat.le_of_not_gt enough
    simpa using startsLoopSound text pre room 0#usize b h

private theorem suffixLoopSound (text pre post : Slice U8)
    (length : text.val.length = pre.val.length + post.val.length)
    (i : Usize) (h : expression.suffixed_loop text pre post i = .ok true) :
    text.val.drop (pre.val.length + i.val) = post.val.drop i.val := by
  generalize remaining : post.val.length - i.val = fuel
  induction fuel generalizing i with
  | zero =>
    rw [List.drop_eq_nil_iff.mpr (by omega : post.val.length ≤ i.val)]
    exact List.drop_eq_nil_iff.mpr (by omega)
  | succ fuel ih =>
    have inside : i.val < post.val.length := by omega
    rw [expression.suffixed_loop.eq_def, ite_eq_left (show i < post.len from inside)] at h
    obtain ⟨pos, added, h⟩ := bindOk h
    obtain ⟨actual, readActual, h⟩ := bindOk h
    obtain ⟨expected, readExpected, h⟩ := bindOk h
    have posVal : pos.val = pre.val.length + i.val := addVal added
    have textInside : pos.val < text.val.length := by omega
    split at h
    · simp at h
    · rename_i eqBytes
      have same : actual = expected := by
        exact UScalar.eq_of_val_eq (by simpa using eqBytes)
      obtain ⟨j, plus, rest⟩ := bindOk h
      have jVal := advance plus
      have tail := ih j rest (by omega)
      rw [jVal, ← Nat.add_assoc, ← posVal] at tail
      rw [← posVal, List.drop_eq_getElem_cons textInside, List.drop_eq_getElem_cons inside,
        indexed textInside readActual, indexed inside readExpected, same, tail]

private theorem suffixSound {text pre post : Slice U8}
    (h : expression.suffixed text pre post = .ok true) :
    text.val = pre.val ++ post.val := by
  unfold expression.suffixed at h
  obtain ⟨starts, h⟩ := passed h (show false ≠ true by decide)
  obtain ⟨len, subtracted, h⟩ := bindOk h
  dsimp only at h
  split at h
  · simp at h
  · rename_i measured
    obtain ⟨fits, lenVal⟩ := subVal subtracted
    have eq : len.val = post.val.length := by simpa using measured
    change pre.val.length ≤ text.val.length at fits
    change len.val = text.val.length - pre.val.length at lenVal
    have tail : text.val.drop pre.val.length = post.val := by
      simpa using suffixLoopSound text pre post (by omega) 0#usize h
    have front := (startsSound starts).mp rfl
    rw [← front, ← tail, List.take_append_drop]

private theorem referenceNameSound {ref : expression.Reference} {raw target : Slice U8}
    (h : expression.reference_name ref raw target = .ok true) :
    target.val = referenceName ref raw.val := by
  cases ref <;> simpa [referenceName, derefVal] using (equalVal h).symm

private theorem widthBytes {target : Slice U8} {fits}
    (h : equal target
      (Array.make 8#usize [98#u8, 121#u8, 116#u8, 101#u8, 91#u8, 51#u8, 50#u8, 93#u8] fits).to_slice =
        .ok true) : target.val = widthName := by
  simpa [widthName, byteName, Array.val_to_slice, Array.make] using equalVal h

private theorem nominalCastSound {raw : Slice U8} {b : Bool}
    (h : expression.nominal_cast raw = .ok b) :
    b = true ↔ raw.val = covIdName ∨ raw.val = p2shName := by
  unfold expression.nominal_cast at h
  simp [lift] at h
  obtain ⟨spk, compared, h⟩ := bindOk h
  have spkIff : spk = true ↔ raw.val = p2shName := by
    simpa [p2shName, Array.val_to_slice, Array.make] using equalIff compared
  cases spk with
  | true =>
    have bit : b = true := (Result.ok_injective h).symm
    simp [bit, spkIff.mp rfl]
  | false =>
    have notSpk : raw.val ≠ p2shName := by simpa using spkIff
    have cov : b = true ↔ raw.val = covIdName := by
      simpa [covIdName, Array.val_to_slice, Array.make] using equalIff h
    simpa [notSpk] using cov

private theorem callsSound (source : E) (id : Id) (head : check.terms.Head) (target : Slice U8)
    (h : expression.call_name copy resolve r id source head target = .ok true) :
    CallName resolve r id source head target.val := by
  unfold expression.call_name at h
  obtain ⟨ref, read, h⟩ := bindOk h
  refine ⟨ref, read, ?_⟩
  cases ref
  case' Builtin =>
    dsimp only at h
    by_cases arity : head.arity = 1#usize
    case' pos =>
      rw [ite_eq_left arity] at h
      obtain ⟨isNominal, compared, h⟩ := bindOk h
      have nominal := nominalCastSound compared
      cases isNominal
      case' false =>
        have ordinary : ¬ (head.name.val = covIdName ∨ head.name.val = p2shName) := by simpa using nominal
        simp only [isBuiltinReference, arity, true_and, ordinary, ite_false]
      case true =>
        simp only [isBuiltinReference, arity, true_and, nominal.mp rfl, ite_true]
        exact widthBytes (by simpa [lift] using h)
    case' neg =>
      rw [ite_eq_right arity] at h
      simp only [isBuiltinReference, true_and, arity, false_and, ite_false]
  all_goals try simp only [isBuiltinReference, Bool.false_eq_true, false_and, ite_false]
  all_goals
    simp [lift] at h
    obtain ⟨b, compared, h⟩ := bindOk h
    have starts : b = true ↔ head.name.val.take castPrefix.length = castPrefix := by
      simpa [castPrefix, Array.val_to_slice, Array.make] using startsSound compared
    cases b with
    | false =>
      have absent : head.name.val.take castPrefix.length ≠ castPrefix := by simpa using starts
      rw [ite_eq_right absent]
      exact referenceNameSound h
    | true =>
      rw [ite_eq_left (starts.mp rfl)]
      obtain ⟨cast, readCast, h⟩ := bindOk h
      refine ⟨cast, readCast, ?_⟩
      cases cast with
      | Unchanged => exact (equalVal h).symm
      | P2sh => exact widthBytes h
      | BoundType spelling =>
        simpa [castName, castPrefix, Array.val_to_slice, Array.make, derefVal] using suffixSound h

private theorem nameSound (source : E) (id : Id) (head : check.terms.Head) (target : Slice U8)
    (h : expression.same_name copy resolve r id source head target = .ok true) :
    ExpressionName resolve r id source head target.val := by
  unfold expression.same_name ExpressionName at *
  cases kind : head.kind <;> rw [kind] at h <;>
    first
    | exact (equalVal h).symm
    | exact callsSound copy resolve r source id head target h
    | try done
  case Ident =>
    obtain ⟨ref, read, checked⟩ := bindOk (m := resolve.reference r id source) h
    exact ⟨ref, read, referenceNameSound checked⟩
  case Field =>
    obtain ⟨ref, read, checked⟩ := bindOk (m := resolve.reference r id source) h
    exact ⟨ref, read, referenceNameSound checked⟩
  case Struct =>
    obtain ⟨state, read, checked⟩ := bindOk h
    refine ⟨state, read, ?_⟩
    cases state <;> simpa [derefVal] using (equalVal checked).symm
  case New =>
    obtain ⟨state, read, checked⟩ := bindOk h
    refine ⟨state, read, ?_⟩
    cases state with
    | some label => simpa [derefVal] using (equalVal checked).symm
    | none =>
      obtain ⟨ref, readRef, checked⟩ := bindOk checked
      exact ⟨ref, readRef, referenceNameSound checked⟩


open Validator.check.terms

private def kindCode (kind : Kind) : U8 :=
  IScalar.hcast .U8 (read_discriminant kind)

-- The Rust discriminant conversion to u8 is injective over the extracted
-- constructors. The table gives an inverse on exactly that image.
private def kindTable : List Kind :=
  [.Int, .Temporal, .Bool, .Byte, .String, .Date, .Ident, .Array, .Call, .New,
   .SplitLeft, .SplitRight, .Slice, .Append, .Index, .Not, .Neg, .Or, .And,
   .BitOr, .BitXor, .BitAnd, .Eq, .Ne, .Lt, .Le, .Gt, .Ge, .Add, .Sub, .Mul,
   .Div, .Mod, .Ternary, .ActiveInputIndex, .ActiveScriptPubKey, .ThisBytecodeSize,
   .ThisBytecodeSizeDataPrefix, .TxInputsLength, .TxOutputsLength, .TxVersion,
   .InputValue, .InputScriptPubKey, .InputSigScript, .InputOutpointTxId, .InputOutpointIndex,
   .OutputValue, .OutputScriptPubKey, .Struct, .Field, .NumberWithUnit, .Length]

private theorem kindFromCode (kind : Kind) : kindTable[(kindCode kind).val]? = some kind := by
  cases kind <;> simp [kindTable, kindCode, read_discriminant, Kind.read_discriminant, IScalar.hcast_val_eq]

private theorem kindCodeInj {left right : Kind} (h : kindCode left = kindCode right) :
    left = right := by
  have code := kindFromCode left
  rw [h, kindFromCode right] at code
  exact (Option.some.inj code).symm

private theorem enumTypeSound (source : E) (id : Id) (b : Bool)
    (h : expression.enum_type api copy resolve a r id source = .ok b) :
    b = true ↔ IsEnumType api.termsTreeInst resolve a r id source := by
  unfold expression.enum_type at h
  obtain ⟨head, readHead, h⟩ := bindOk h
  unfold IsEnumType
  simp only [readHead, Result.ok.injEq]
  cases kind : head.kind
  case' Ident =>
    rw [kind] at h
    simp at h
    obtain ⟨reference, read, h⟩ := bindOk h
    rw [read]
    cases reference <;> simp_all
  all_goals simp [kind] at h ⊢; exact h

open Lean.Order in
unseal Result in
private theorem successfulAdmissible (p : Prop) :
    admissible (fun result : Result Bool => result = .ok true → p) := by
  intro c chain facts successful
  have mem := Data.Coinductive.ITree.csup_ret_mem chain successful
  exact facts _ mem rfl

/-- Inverting the successful comparison exposes a reader-level derivation
for every initializer node and every ordered edge. Fixpoint induction is
needed because child handles supplied by the reader are abstract. -/
theorem expressionSound (id : Id) (source target : E)
    (h : expression.same api copy resolve a r id source target = .ok true) :
    ExpressionMatches api resolve a r id source target := by
  let tree := api.termsTreeInst
  have soundAll := expression.same.fixpoint_induct api copy resolve a r id
    (fun same => ∀ source target, same source target = .ok true →
      ExpressionMatches api resolve a r id source target)
    (fun children => ∀ source target arity, children source target arity = .ok true →
      ChildrenMatch api resolve a r id source target arity.val 0)
    (fun loop => ∀ source target arity i, loop source target arity i = .ok true →
      ChildrenMatch api resolve a r id source target arity.val i.val)
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact soundAll source target h
  · refine Lean.Order.admissible_pi_apply (fun source (f : E → Result Bool) =>
      ∀ target, f target = .ok true → ExpressionMatches api resolve a r id source target) ?_
    intro source
    exact Lean.Order.admissible_pi_apply _ (fun _ => successfulAdmissible _)
  · refine Lean.Order.admissible_pi_apply (fun source (f : E → Usize → Result Bool) =>
      ∀ target arity, f target arity = .ok true →
        ChildrenMatch api resolve a r id source target arity.val 0) ?_
    intro source
    refine Lean.Order.admissible_pi_apply (fun target (f : Usize → Result Bool) =>
      ∀ arity, f arity = .ok true → ChildrenMatch api resolve a r id source target arity.val 0) ?_
    intro target
    exact Lean.Order.admissible_pi_apply _ (fun _ => successfulAdmissible _)
  · refine Lean.Order.admissible_pi_apply (fun source (f : E → Usize → Usize → Result Bool) =>
      ∀ target arity i, f target arity i = .ok true →
        ChildrenMatch api resolve a r id source target arity.val i.val) ?_
    intro source
    refine Lean.Order.admissible_pi_apply (fun target (f : Usize → Usize → Result Bool) =>
      ∀ (arity : Usize) i, f arity i = .ok true →
        ChildrenMatch api resolve a r id source target arity.val i.val) ?_
    intro target
    refine Lean.Order.admissible_pi_apply (fun (arity : Usize) (f : Usize → Result Bool) =>
      ∀ i, f i = .ok true → ChildrenMatch api resolve a r id source target arity.val i.val) ?_
    intro arity
    exact Lean.Order.admissible_pi_apply _ (fun _ => successfulAdmissible _)
  · intro same sameChildren ih ihChildren source target accepted
    obtain ⟨sh, sourceRead, accepted⟩ := bindOk accepted
    obtain ⟨th, targetRead, accepted⟩ := bindOk accepted
    cases kind : sh.kind
    case' Ident =>
      rw [kind] at accepted
      obtain ⟨ref, readRef, accepted⟩ := bindOk accepted
      cases ref
      case EnumVariant ordinal =>
        cases kindTarget : th.kind <;> try (simp [kindTarget] at accepted; done)
        case Int =>
          simp only [kindTarget, bind_ok, ite_true] at accepted
          obtain ⟨arity, value⟩ := guard accepted (show false ≠ true by decide)
          exact .enumOrdinal sourceRead kind readRef targetRead kindTarget
            arity (of_decide_eq_true (Result.ok_injective value))
      all_goals
        have preserved : PreservedHead tree resolve a r id source sh := by
          rw [PreservedHead, kind]
          exact ⟨_, readRef, by intro n contrary; cases contrary⟩
    case' Index =>
      rw [kind] at accepted
      obtain ⟨o, indexedRead, accepted⟩ := bindOk accepted
      cases o
      case none => simp at accepted
      case' some indexed =>
        obtain ⟨enum, tested, accepted⟩ := bindOk accepted
        have enumIff := enumTypeSound api copy resolve a r indexed.2 id enum tested
        cases enum
        case true =>
          simp only [ite_true] at accepted
          obtain ⟨o, indexRead, accepted⟩ := bindOk accepted
          cases o with
          | none => simp at accepted
          | some index =>
            exact .enumIndex sourceRead kind indexedRead (enumIff.mp rfl) indexRead
              (ih index.2 target accepted)
        case' false =>
          simp only [Bool.false_eq_true, ite_false] at accepted
          have preserved : PreservedHead tree resolve a r id source sh := by
            rw [PreservedHead, kind]
            exact ⟨indexed, indexedRead, by simpa using enumIff⟩
    all_goals
      have preservedHead : PreservedHead tree resolve a r id source sh := by
        first | assumption | simp [PreservedHead, kind]
      simp [kind, lift] at accepted
      obtain ⟨kindEq, accepted⟩ := guard accepted (show false ≠ true by decide)
      obtain ⟨numberEq, accepted⟩ := guard accepted (show false ≠ true by decide)
      obtain ⟨arityEq, accepted⟩ := guard accepted (show false ≠ true by decide)
      obtain ⟨checkedName, accepted⟩ := passed accepted (show false ≠ true by decide)
      have matchingKind : sh.kind = th.kind := by
        apply kindCodeInj
        apply UScalar.eq_of_val_eq
        simpa [kind, kindCode, read_discriminant, Kind.read_discriminant, IScalar.hcast_val_eq] using kindEq
      refine .node sourceRead targetRead preservedHead matchingKind (IScalar.eq_of_val_eq numberEq)
        (UScalar.eq_of_val_eq arityEq) (nameSound copy resolve r source id sh th.name checkedName) ?_ ?_
    all_goals first
      | exact ihChildren source target sh.arity accepted
      | (intro _; exact arraySound api copy resolve a r source target id
          (passed accepted (show false ≠ true by decide)).1)
      | exact ihChildren source target sh.arity (passed accepted (show false ≠ true by decide)).2
      | (intro impossible; rw [kind] at impossible; cases impossible)
  · intro loop ih source target arity accepted
    exact ih source target arity 0#usize accepted
  · intro same loop ih ihLoop source target arity i accepted
    dsimp only at accepted
    by_cases inside : i < arity
    · rw [ite_eq_left inside] at accepted
      obtain ⟨left, readLeft, accepted⟩ := bindOk accepted
      cases left with
      | none => simp at accepted
      | some left =>
        obtain ⟨sl, sc⟩ := left
        obtain ⟨right, readRight, accepted⟩ := bindOk accepted
        cases right with
        | none => simp at accepted
        | some right =>
          obtain ⟨tl, tc⟩ := right
          obtain ⟨label, readLabel, accepted⟩ := bindOk accepted
          obtain ⟨sameLabel, accepted⟩ := passed accepted (show false ≠ true by decide)
          obtain ⟨sameChild, accepted⟩ := passed accepted (show false ≠ true by decide)
          obtain ⟨j, plus, accepted⟩ := bindOk accepted
          have labelEq : tl.val = (label.map alloc.vec.Vec.val).getD sl.val := by
            cases label <;> simpa [derefVal] using (equalVal sameLabel).symm
          have rest := ihLoop source target arity j accepted
          rw [advance plus] at rest
          exact .child inside readLeft readRight readLabel labelEq (ih sc tc sameChild) rest
    · exact .done (Nat.le_of_not_gt inside)

private theorem passedOk {m : Result Bool} {k : Result (core.result.Result α check.constants.Error)}
    {x : α} {err : check.constants.Error}
    (h : (do let b ← m; if b then k else .ok (.Err err)) = .ok (.Ok x)) :
    m = .ok true ∧ k = .ok (.Ok x) := passed h (by intro impossible; cases impossible)

private theorem coversAppend {rel : Nat → Slot Id E → Prop} {i : Nat}
    {first rest : List (Slot Id E)} (h : Covers rel i first)
    (after : Covers rel (i + first.length) rest) : Covers rel i (first ++ rest) := by
  induction h with
  | nil => simpa using after
  | @cons atIndex slot slots read covered ih =>
    apply Covers.cons read
    apply ih
    simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 slots.length] using after

/-- Recover the reader observation for any slot in the ordered list. -/
theorem readSlot {rel : Nat → Slot Id E → Prop} {i j : Nat} {expected : List (Slot Id E)}
    {slot : Slot Id E} (h : Covers rel i expected) (index : expected[j]? = some slot) :
    rel (i + j) slot := by
  induction h generalizing j with
  | nil => simp at index
  | @cons atIndex head tail read covered ih =>
    cases j with
    | zero =>
      simp at index
      simpa [index] using read
    | succ j =>
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using ih (j := j) index

local notation "Fits" => SlotMatches api resolve a r
local notation "Read" => At api a contract Fits

private theorem sharedConstantSound (source : Shared Id E) (i : Usize)
    (h : shared_constant api copy resolve a r source contract i = .ok true) :
    Read i.val (.shared source) := by
  unfold shared_constant at h
  obtain ⟨o, read, h⟩ := bindOk h
  cases o with
  | none => simp at h
  | some actual =>
    obtain ⟨identity, h⟩ := passed h (show false ≠ true by decide)
    obtain ⟨checkedType, checkedExpr⟩ := passed h (show false ≠ true by decide)
    refine ⟨i, rfl, actual, read, ?_, sharedTypeSound checkedType,
      expressionSound api copy resolve a r source.id source.expr actual.expr checkedExpr⟩
    simpa only [derefVal] using (equalVal identity).symm

private theorem sharedLoop (shared : Slice (Shared Id E)) (i stop : Usize)
    (h : check_shared_loop api copy resolve a r shared contract i = .ok (.Ok stop)) :
    let slots := (shared.val.drop i.val).map Slot.shared
    stop.val = i.val + slots.length ∧ Covers Read i.val slots := by
  generalize remaining : shared.val.length - i.val = fuel
  induction fuel generalizing i with
  | zero =>
    have outside : ¬ i < shared.len := by change ¬ i.val < shared.val.length; omega
    rw [check_shared_loop.eq_def, ite_eq_right outside] at h
    have same : i = stop := by simpa using h
    have drop := List.drop_eq_nil_iff.mpr (by omega : shared.val.length ≤ i.val)
    dsimp only
    rw [drop]
    exact ⟨by simp [same], .nil _⟩
  | succ fuel ih =>
    have inside : i.val < shared.val.length := by omega
    rw [check_shared_loop.eq_def, ite_eq_left (show i < shared.len from inside)] at h
    obtain ⟨src, read, h⟩ := bindOk h
    obtain ⟨valid, h⟩ := passedOk h
    obtain ⟨j, add, h⟩ := bindOk h
    have pos := advance add
    obtain ⟨finish, cover⟩ := ih j h (by omega)
    rw [List.drop_eq_getElem_cons inside, indexed inside read, List.map_cons]
    rw [pos] at finish cover
    exact ⟨by simp only [List.length_cons]; omega,
      .cons (sharedConstantSound api copy resolve a r contract src i valid) cover⟩

/-- Both generated-target passes walk the same ordered table. A set bit
consumes one slot and a clear bit leaves the declaration cursor in place. -/
private theorem selectedLoop (slot : Target → Slot Id E) (targets : Slice Target)
    (needed : Slice Bool) (sameLength : targets.val.length = needed.val.length)
    (run : Usize → Usize → Result (core.result.Result Usize check.constants.Error))
    (done : ∀ pos i, ¬ i < needed.len → run pos i = .ok (.Ok pos))
    (step : ∀ pos i stop (hi : i.val < needed.val.length), run pos i = .ok (.Ok stop) →
      ∃ j : Usize, j.val = i.val + 1 ∧
        if needed.val[i.val] then
          ∃ next : Usize, next.val = pos.val + 1 ∧
            Read pos.val (slot (targets.val[i.val]'(by omega))) ∧ run next j = .ok (.Ok stop)
        else run pos j = .ok (.Ok stop))
    (pos i stop : Usize) (h : run pos i = .ok (.Ok stop)) :
    let slots := selected slot (targets.val.drop i.val) (needed.val.drop i.val)
    stop.val = pos.val + slots.length ∧ Covers Read pos.val slots := by
  generalize remaining : needed.val.length - i.val = fuel
  induction fuel generalizing pos i with
  | zero =>
    have outside : ¬ i < needed.len := by change ¬ i.val < needed.val.length; omega
    rw [done pos i outside] at h
    have same : pos = stop := by simpa using h
    have drop := List.drop_eq_nil_iff.mpr (by omega : needed.val.length ≤ i.val)
    dsimp only
    simp only [selected, drop, List.zip_nil_right, List.filterMap_nil]
    exact ⟨by simp [same], .nil _⟩
  | succ fuel ih =>
    have inside : i.val < needed.val.length := by omega
    obtain ⟨j, jVal, next⟩ := step pos i stop inside h
    have ht : i.val < targets.val.length := by omega
    dsimp only
    have dropTarget := List.drop_eq_getElem_cons (l := targets.val) ht
    rw [List.drop_eq_getElem_cons (l := needed.val) inside]
    cases bit : needed.val[i.val] with
    | false =>
      rw [bit] at next
      obtain ⟨finish, cover⟩ := ih pos j next (by omega)
      rw [dropTarget]
      rw [jVal] at finish cover
      exact ⟨finish, cover⟩
    | true =>
      rw [bit] at next
      obtain ⟨k, kVal, read, next⟩ := next
      obtain ⟨finish, cover⟩ := ih k j next (by omega)
      rw [kVal, jVal] at finish cover
      suffices
          stop.val = pos.val + (slot targets.val[i.val] ::
            selected slot (targets.val.drop (i.val + 1)) (needed.val.drop (i.val + 1))).length ∧
          Covers Read pos.val (slot targets.val[i.val] ::
            selected slot (targets.val.drop (i.val + 1)) (needed.val.drop (i.val + 1))) by
        rw [dropTarget]
        exact this
      exact ⟨by simp only [List.length_cons]; omega, .cons read cover⟩

private theorem importsSound (targets : Slice Target) (needed : Slice Bool)
    (sameLength : targets.val.length = needed.val.length)
    (pos stop : Usize)
    (h : check_imports api a targets contract needed pos = .ok (.Ok stop)) :
    let slots := selected Slot.imported targets.val needed.val
    stop.val = pos.val + slots.length ∧ Covers Read pos.val slots := by
  let run := check_imports_loop api a targets contract needed
  suffices step :
      ∀ pos i stop (hi : i.val < needed.val.length), run pos i = .ok (.Ok stop) →
        ∃ j : Usize, j.val = i.val + 1 ∧
          if needed.val[i.val] then
            ∃ next : Usize, next.val = pos.val + 1 ∧
              Read pos.val (.imported (targets.val[i.val]'(by omega))) ∧ run next j = .ok (.Ok stop)
          else run pos j = .ok (.Ok stop) by
    simpa using selectedLoop api resolve a r contract Slot.imported targets needed sameLength run
      (by intro p i outside; dsimp only [run]; rw [check_imports_loop.eq_def, ite_eq_right outside]) step pos 0#usize stop h
  intro p i stop hi accepted
  dsimp only [run] at accepted
  rw [check_imports_loop.eq_def, ite_eq_left (show i < needed.len from hi)] at accepted
  obtain ⟨bit, readBit, accepted⟩ := bindOk accepted
  rw [indexed hi readBit]
  cases bit with
  | false =>
    obtain ⟨j, plus, rest⟩ := bindOk accepted
    exact ⟨j, advance plus, rest⟩
  | true =>
    obtain ⟨target, readTarget, accepted⟩ := bindOk accepted
    have ht : i.val < targets.val.length := by omega
    rw [indexed ht readTarget]
    cases kind : target.kind with
    | Local flag => simp [kind] at accepted
    | Linked label hash spk =>
      rw [kind] at accepted
      dsimp only at accepted
      split at accepted
      · simp at accepted
      · rename_i hashWidth
        have length : hash.val.length = 32 := by simpa using hashWidth
        obtain ⟨valid, accepted⟩ := passedOk accepted
        obtain ⟨p', addPos, accepted⟩ := bindOk accepted
        obtain ⟨i', addIndex, accepted⟩ := bindOk accepted
        obtain ⟨actual, read, byteValue⟩ := byteConstantSound api a contract p label.deref hash.deref valid
        refine ⟨i', advance addIndex, p', advance addPos, ⟨p, rfl, actual, read, ?_⟩, accepted⟩
        exact ⟨label, hash, spk, kind, length, by simpa only [derefVal] using byteValue⟩

private theorem constantNameSound (i : Usize) (label : Slice U8)
    (h : constant_name api a contract i label = .ok true) :
    ∃ actual, api.constant a contract i = .ok (some actual) ∧ actual.name.val = label.val := by
  unfold constant_name at h
  obtain ⟨o, read, h⟩ := bindOk h
  cases o with
  | none => simp at h
  | some actual => exact ⟨actual, read, equalVal h⟩

private theorem fixedSound (targets : Slice Target) (needed : Slice Bool)
    (sameLength : targets.val.length = needed.val.length)
    (pos stop : Usize)
    (h : check_fixed api a targets contract needed pos = .ok (.Ok stop)) :
    let slots := selected Slot.fixed targets.val needed.val
    stop.val = pos.val + slots.length ∧ Covers Read pos.val slots := by
  let run := check_fixed_loop api a targets contract needed
  suffices step :
      ∀ pos i stop (hi : i.val < needed.val.length), run pos i = .ok (.Ok stop) →
        ∃ j : Usize, j.val = i.val + 1 ∧
          if needed.val[i.val] then
            ∃ next : Usize, next.val = pos.val + 1 ∧
              Read pos.val (.fixed (targets.val[i.val]'(by omega))) ∧ run next j = .ok (.Ok stop)
          else run pos j = .ok (.Ok stop) by
    simpa using selectedLoop api resolve a r contract Slot.fixed targets needed sameLength run
      (by intro p i outside; dsimp only [run]; rw [check_fixed_loop.eq_def, ite_eq_right outside]) step pos 0#usize stop h
  intro pos i stop hi accepted
  dsimp only [run] at accepted
  rw [check_fixed_loop.eq_def, ite_eq_left (show i < needed.len from hi)] at accepted
  obtain ⟨bit, readBit, accepted⟩ := bindOk accepted
  rw [indexed hi readBit]
  cases bit with
  | false =>
    obtain ⟨j, plus, rest⟩ := bindOk accepted
    exact ⟨j, advance plus, rest⟩
  | true =>
    obtain ⟨target, readTarget, accepted⟩ := bindOk accepted
    have ht : i.val < targets.val.length := by omega
    rw [indexed ht readTarget]
    cases kind : target.kind with
    | Local flag =>
      rw [kind] at accepted
      dsimp only at accepted
      obtain ⟨valid, accepted⟩ := passedOk accepted
      obtain ⟨next, addPos, accepted⟩ := bindOk accepted
      obtain ⟨j, addIndex, accepted⟩ := bindOk accepted
      obtain ⟨actual, read, same⟩ := constantNameSound api a contract pos target.fixed_name.deref valid
      refine ⟨j, advance addIndex, next, advance addPos, ⟨pos, rfl, actual, read, ?_⟩, accepted⟩
      simpa [SlotMatches, kind, derefVal] using same
    | Linked label hash spk =>
      rw [kind] at accepted
      dsimp only at accepted
      cases spk with
      | none => simp at accepted
      | some key =>
        obtain ⟨valid, accepted⟩ := passedOk accepted
        obtain ⟨next, addPos, accepted⟩ := bindOk accepted
        obtain ⟨j, addIndex, accepted⟩ := bindOk accepted
        obtain ⟨actual, read, same⟩ := byteConstantSound api a contract pos target.fixed_name.deref key.deref valid
        refine ⟨j, advance addIndex, next, advance addPos, ⟨pos, rfl, actual, read, ?_⟩, accepted⟩
        simp only [SlotMatches, kind]
        exact ⟨key, rfl, by simpa only [derefVal] using same⟩


private theorem shiftValue {x y : Usize} {n : I32}
    (nonneg : 0 ≤ n.val) (small : n.val < System.Platform.numBits)
    (h : (x >>> n : Result Usize) = .ok y) : y.val = x.val >>> n.toNat := by
  have spec := Usize.ShiftRight_IScalar_spec x n nonneg small
  rw [h] at spec
  exact ((spec_ok _).mp spec).1

private theorem sizeBytesSound {n : Usize} {bytes : Array U8 4#usize}
    (h : length_bytes n = .ok bytes) : bytes.to_slice.val = littleEndianSize n.val := by
  unfold length_bytes at h
  simp only [lift, bind_ok] at h
  obtain ⟨n8, shifted8, h⟩ := bindOk h
  obtain ⟨n16, shifted16, h⟩ := bindOk h
  obtain ⟨n24, shifted24, h⟩ := bindOk h
  have eq := Result.ok_injective h
  rw [← eq, Array.val_to_slice]
  change [UScalar.cast .U8 n, UScalar.cast .U8 n8, UScalar.cast .U8 n16, UScalar.cast .U8 n24] = _
  simp only [littleEndianSize, List.map_cons, List.map_nil]
  have s8 : n8.val = n.val >>> 8 := shiftValue (by decide) (by cases System.Platform.numBits_eq <;> simp [*]) shifted8
  have s16 : n16.val = n.val >>> 16 := shiftValue (by decide) (by cases System.Platform.numBits_eq <;> simp [*]) shifted16
  have s24 : n24.val = n.val >>> 24 := shiftValue (by decide) (by cases System.Platform.numBits_eq <;> simp [*]) shifted24
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UScalar.eq_of_val_eq
  · simp [UScalar.cast_val_eq]
  · simp [UScalar.cast_val_eq, s8]
  · simp [UScalar.cast_val_eq, s16]
  · simp [UScalar.cast_val_eq, s24]

private theorem layoutSound {layout : Layout} {preArray suffix : Array U8 4#usize}
    (h : layout_lengths layout = .ok (some (preArray, suffix))) :
    LayoutFits layout ∧ preArray.to_slice.val = littleEndianSize layout.state_offset.val ∧
      suffix.to_slice.val = littleEndianSize
        (layout.bytecode_len.val - (layout.state_offset.val + layout.state_len.val)) := by
  unfold layout_lengths at h
  simp only [lift, bind_ok] at h
  have checked := Usize.checked_add_bv_spec layout.state_offset layout.state_len
  cases addition : layout.state_offset.checked_add layout.state_len with
  | none => simp [addition] at h
  | some stateEnd =>
    rw [addition] at h checked
    dsimp only at h
    split at h
    · simp at h
    · obtain ⟨remaining, subtracted, h⟩ := bindOk h
      split at h
      · simp at h
      · rename_i prefixFits
        split at h
        · simp at h
        · rename_i suffixFits
          obtain ⟨left, leftBytes, h⟩ := bindOk h
          obtain ⟨right, rightBytes, h⟩ := bindOk h
          have pair := Option.some.inj (Result.ok_injective h)
          cases pair
          obtain ⟨stateFits, remainder⟩ := subVal subtracted
          have limit : (IScalar.hcast .Usize core.num.I32.MAX).val = 2147483647 := by
            rw [IScalar.hcast_val_eq]
            cases System.Platform.numBits_eq <;> rename_i width <;>
              simp only [UScalarTy.Usize_numBits_eq, width] <;> decide
          change ¬ (IScalar.hcast .Usize core.num.I32.MAX).val < layout.state_offset.val at prefixFits
          change ¬ (IScalar.hcast .Usize core.num.I32.MAX).val < remaining.val at suffixFits
          rw [limit] at prefixFits suffixFits
          rw [checked.2.1] at stateFits remainder
          refine ⟨⟨stateFits, by omega, by omega⟩, sizeBytesSound leftBytes, ?_⟩
          exact (sizeBytesSound rightBytes).trans (congrArg littleEndianSize remainder)

private theorem exactEnd {m : Result Usize} {stop : Usize}
    (h : (do let count ← m
             if count.val = stop.val then .ok (core.result.Result.Ok ())
             else .ok (core.result.Result.Err (check.constants.Error.ExtraConstant stop))) =
               .ok (core.result.Result.Ok ())) : m = .ok stop := by
  obtain ⟨count, read, h⟩ := bindOk h
  split at h
  · rename_i same
    rwa [UScalar.eq_of_val_eq same] at read
  · simp at h

private theorem sizeSlotsSound (source : Source Id E) (layout : Layout) (pos : Usize)
    (h : (do
      let found ← layout_lengths layout
      match found with
      | none => .ok (core.result.Result.Err check.constants.Error.Layout)
      | some pair =>
        let (preArray, suffix) := pair
        do
        let pre ← lift preArray.to_slice
        let first ← byte_constant api a contract pos source.prefix_name pre
        if first then do
          let pos' ← pos + 1#usize
          let suf ← lift suffix.to_slice
          let second ← byte_constant api a contract pos' source.suffix_name suf
          if second then do
            let stop ← pos' + 1#usize
            let count ← api.constants_len a contract
            if count.val = stop.val then .ok (core.result.Result.Ok ())
            else .ok (core.result.Result.Err (check.constants.Error.ExtraConstant stop))
          else .ok (core.result.Result.Err (check.constants.Error.Constant pos'))
        else .ok (core.result.Result.Err (check.constants.Error.Constant pos))) = .ok (core.result.Result.Ok ())) :
    LayoutFits layout ∧ Covers Read pos.val (sizeSlots source layout) ∧
      ∃ count : Usize, api.constants_len a contract = .ok count ∧ count.val = pos.val + 2 := by
  obtain ⟨found, readLayout, h⟩ := bindOk h
  cases found with
  | none => simp at h
  | some pair =>
    obtain ⟨preArray, suffix⟩ := pair
    obtain ⟨fit, preBytes, sufBytes⟩ := layoutSound readLayout
    simp [lift] at h
    obtain ⟨validPrefix, h⟩ := passedOk h
    obtain ⟨pos', plus, h⟩ := bindOk h
    obtain ⟨validSuffix, h⟩ := passedOk h
    obtain ⟨stop, lastPlus, h⟩ := bindOk h
    obtain ⟨first, readFirst, matchesFirst⟩ :=
      byteConstantSound api a contract pos source.prefix_name preArray.to_slice validPrefix
    obtain ⟨second, readSecond, matchesSecond⟩ :=
      byteConstantSound api a contract pos' source.suffix_name suffix.to_slice validSuffix
    rw [preBytes] at matchesFirst
    rw [sufBytes] at matchesSecond
    have next := advance plus
    have finish := advance lastPlus
    refine ⟨fit, .cons ⟨pos, rfl, first, readFirst, matchesFirst⟩
      (.cons ⟨pos', next, second, readSecond, matchesSecond⟩ (.nil _)),
      stop, exactEnd h, by omega⟩

/- Each flag pass accumulates a set of identities by union. Tracking the
length separately ensures the vectors still address the original table. -/
private structure Adds (before after : List Bool) (new : Usize → Prop) : Prop where
  length : after.length = before.length
  atIndex : ∀ i : Usize, after[i.val]? = some true ↔ before[i.val]? = some true ∨ new i

private theorem addsEmpty (flags : List Bool) : Adds flags flags (fun _ => False) :=
  ⟨rfl, by simp⟩

private theorem addsReplace {before after : List Bool} {p q : Usize → Prop}
    (h : Adds before after p) (eq : ∀ i, p i ↔ q i) : Adds before after q :=
  ⟨h.length, fun i => (h.atIndex i).trans (or_congr_right (eq i))⟩

private theorem addsUnion {a b c : List Bool} {p q : Usize → Prop} (first : Adds a b p)
    (rest : Adds b c q) : Adds a c (fun i => p i ∨ q i) := by
  refine ⟨rest.length.trans first.length, ?_⟩
  intro i
  rw [rest.atIndex i, first.atIndex i, or_assoc]

private theorem addsSet (flags : List Bool) (key : Usize) (bound : key.val < flags.length) :
    Adds flags (flags.set key.val true) (fun i => i = key) := by
  refine ⟨List.length_set, ?_⟩
  intro i
  by_cases same : i = key
  · subst i
    simp [bound]
  · have different : key.val ≠ i.val := fun eq => same (UScalar.eq_of_val_eq eq.symm)
    simp [different, same]

private theorem sliceMark {flags after : Slice Bool} {key : Usize}
    (h : Slice.update flags key true = .ok after) :
    Adds flags.val after.val (fun i => i = key) := by
  unfold Slice.update at h
  split at h
  · simp at h
  · rename_i found read
    have bound := (List.getElem?_eq_some_iff.mp read).1
    cases Result.ok_injective h
    simpa only [Slice.from_val] using addsSet flags.val key bound

private theorem flagsLoop (len : Usize) (acc out : alloc.vec.Vec Bool) (i : Usize)
    (h : flags_loop len acc i = .ok out) :
    out.val = acc.val ++ List.replicate (len.val - i.val) false := by
  generalize remaining : len.val - i.val = fuel
  induction fuel generalizing acc i with
  | zero =>
    have done : ¬ i < len := by change ¬ i.val < len.val; omega
    rw [flags_loop.eq_def, ite_eq_right done] at h
    simp [← Result.ok_injective h]
  | succ fuel ih =>
    have hi : i < len := show i.val < len.val by omega
    rw [flags_loop.eq_def, ite_eq_left hi] at h
    obtain ⟨acc', push, h⟩ := bindOk h
    obtain ⟨j, plus, rest⟩ := bindOk h
    have jVal := advance plus
    have eq := ih acc' j rest (by omega)
    rw [eq, pushVal push, List.append_assoc]
    rfl

private theorem flagsSound {len : Usize} {out : alloc.vec.Vec Bool}
    (h : flags len = .ok out) : out.val = List.replicate len.val false := by
  have eq := flagsLoop len (alloc.vec.Vec.with_capacity Bool len) out 0#usize h
  have empty : (alloc.vec.Vec.with_capacity Bool len).val = [] := rfl
  simpa [empty] using eq

private theorem markingLoop (targets : Slice Usize) (eligible : Usize → Prop)
    (run : Slice Bool → Usize → Result (Bool × Slice Bool))
    (done : ∀ flags i, ¬ i < targets.len → run flags i = .ok (true, flags))
    (step : ∀ flags i out (hi : i.val < targets.val.length), run flags i = .ok (true, out) →
      ∃ next : Slice Bool, ∃ j : Usize, j.val = i.val + 1 ∧
        Adds flags.val next.val (fun k => k = targets.val[i.val] ∧ eligible k) ∧
        run next j = .ok (true, out))
    (flags out : Slice Bool) (i : Usize) (h : run flags i = .ok (true, out)) :
    Adds flags.val out.val (fun k => k ∈ targets.val.drop i.val ∧ eligible k) := by
  generalize remaining : targets.val.length - i.val = fuel
  induction fuel generalizing flags i with
  | zero =>
    have outside : ¬ i < targets.len := by change ¬ i.val < targets.val.length; omega
    rw [done flags i outside] at h
    have same : flags = out := by simpa using h
    rw [same, List.drop_eq_nil_iff.mpr (by omega : targets.val.length ≤ i.val)]
    exact addsReplace (addsEmpty out.val) (by simp)
  | succ fuel ih =>
    have hi : i.val < targets.val.length := by omega
    obtain ⟨next, j, jVal, added, rest⟩ := step flags i out hi h
    have tail := ih next j rest (by omega)
    rw [jVal] at tail
    apply addsReplace (addsUnion added tail)
    intro k
    rw [List.drop_eq_getElem_cons hi, List.mem_cons]
    tauto

private theorem markSound {flags out : Slice Bool} (targets : Slice Usize)
    (h : mark flags targets = .ok (true, out)) :
    Adds flags.val out.val (fun i => i ∈ targets.val) := by
  suffices step :
      ∀ before i after (hi : i.val < targets.val.length),
        mark_loop before targets i = .ok (true, after) →
        ∃ next : Slice Bool, ∃ j : Usize, j.val = i.val + 1 ∧
          Adds before.val next.val (fun k => k = targets.val[i.val] ∧ True) ∧
          mark_loop next targets j = .ok (true, after) by
    have covered := markingLoop targets (fun _ => True) (fun v i => mark_loop v targets i)
      (by intro v i outside; rw [mark_loop.eq_def, ite_eq_right outside])
      step flags out 0#usize h
    simpa using covered
  intro before i after hi accepted
  rw [mark_loop.eq_def, ite_eq_left (show i < targets.len from hi)] at accepted
  obtain ⟨key, read, accepted⟩ := bindOk accepted
  dsimp only at accepted
  split at accepted
  · simp at accepted
  · obtain ⟨next, updated, accepted⟩ := bindOk accepted
    obtain ⟨j, plus, accepted⟩ := bindOk accepted
    refine ⟨next, j, advance plus, ?_, accepted⟩
    simpa [indexed hi read] using sliceMark updated

private theorem linkedRead {table : Slice Target} {key : Usize} {target : Target}
    (h : Slice.index_usize table key = .ok target) :
    linked target = .ok (linkedAt table.val key) := by
  unfold linkedAt
  rw [sliceIndex h]
  cases kind : target.kind <;> simp [linked, isLinked, kind]

private theorem fixedRead {table : Slice Target} {key : Usize} {target : Target}
    (h : Slice.index_usize table key = .ok target) :
    local_fixed target = .ok (fixedAt table.val key) := by
  unfold fixedAt
  rw [sliceIndex h]
  cases kind : target.kind <;> simp [local_fixed, isFixed, kind]

private def eligible (table : Slice Target) (actor : Usize) (successor : Bool) (i : Usize) : Prop :=
  if successor then i ≠ actor ∧ fixedAt table.val i = true else linkedAt table.val i = true

private theorem targetsSound (table : Slice Target) (actor : Usize) (targets : Slice Usize)
    (successor : Bool) {flags out : Slice Bool}
    (h : read_targets table actor targets flags successor = .ok (true, out)) :
    Adds flags.val out.val (fun i => i ∈ targets.val ∧ eligible table actor successor i) := by
  let run := fun v i => read_targets_loop table actor targets v successor i
  suffices step :
      ∀ before i after (hi : i.val < targets.val.length), run before i = .ok (true, after) →
        ∃ next : Slice Bool, ∃ j : Usize, j.val = i.val + 1 ∧
          Adds before.val next.val (fun k => k = targets.val[i.val] ∧ eligible table actor successor k) ∧
          run next j = .ok (true, after) by
    simpa using markingLoop targets (eligible table actor successor) run
      (by intro v i outside; dsimp only [run]; rw [read_targets_loop.eq_def, ite_eq_right outside])
      step flags out 0#usize h
  intro before i after hi accepted
  dsimp only [run] at accepted
  rw [read_targets_loop.eq_def, ite_eq_left (show i < targets.len from hi)] at accepted
  obtain ⟨key, read, accepted⟩ := bindOk accepted
  dsimp only at accepted
  split at accepted
  · simp at accepted
  · obtain ⟨required, tested, accepted⟩ := bindOk accepted
    have requiredIff : required = true ↔ eligible table actor successor key := by
      cases successor
      · simp only [Bool.false_eq_true, ite_false] at tested
        obtain ⟨target, readTarget, tested⟩ := bindOk tested
        have bitEq := Result.ok_injective ((linkedRead readTarget).symm.trans tested)
        simp [eligible, ← bitEq]
      · simp only [ite_true] at tested
        by_cases same : key = actor
        · simp [same] at tested
          simp [eligible, same, ← tested]
        · have neq : (key != actor) = true := by simpa using same
          rw [ite_eq_left neq] at tested
          obtain ⟨target, readTarget, tested⟩ := bindOk tested
          have bitEq := Result.ok_injective ((fixedRead readTarget).symm.trans tested)
          simp [eligible, same, ← bitEq]
    cases required with
    | false =>
      obtain ⟨next, unchanged, accepted⟩ := bindOk accepted
      obtain ⟨j, plus, accepted⟩ := bindOk accepted
      have same : before = next := Result.ok_injective unchanged
      have absent : ¬ eligible table actor successor key := by simpa using requiredIff
      have noop : Adds before.val next.val (fun _ => False) := by rw [← same]; exact addsEmpty _
      refine ⟨next, j, advance plus, addsReplace noop ?_, accepted⟩
      rw [indexed hi read]
      intro k
      constructor
      · exact False.elim
      · rintro ⟨rfl, demanded⟩
        exact absent demanded
    | true =>
      obtain ⟨next, updated, accepted⟩ := bindOk accepted
      obtain ⟨j, plus, accepted⟩ := bindOk accepted
      have present : eligible table actor successor key := requiredIff.mp rfl
      refine ⟨next, j, advance plus, addsReplace (sliceMark updated) ?_, accepted⟩
      rw [indexed hi read]
      intro k
      exact ⟨fun same => ⟨same, same.symm ▸ present⟩, And.left⟩


private theorem vecMark {flags : alloc.vec.Vec Bool} {key : Usize}
    {old : Bool} {back : Bool → alloc.vec.Vec Bool}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) flags key =
      .ok (old, back)) : Adds flags.val (back true).val (fun i => i = key) := by
  unfold alloc.vec.Vec.index_mut at h
  obtain ⟨pair, read, h⟩ := bindOk h
  obtain ⟨value, set⟩ := pair
  change Slice.index_mut_usize flags.slice key = .ok (value, set) at read
  unfold Slice.index_mut_usize at read
  obtain ⟨previous, atIndex, rest⟩ := bindOk read
  have bound := (List.getElem?_eq_some_iff.mp (sliceIndex atIndex)).1
  have setter : flags.slice.set key = set := congrArg Prod.snd (Result.ok_injective rest)
  have writer : back = fun b => ⟨set b⟩ := by
    exact (congrArg Prod.snd (Result.ok_injective h)).symm
  rw [writer, ← setter]
  simpa only [alloc.vec.Vec.val, Slice.set, Slice.setAtNat, Slice.from_val] using
    addsSet flags.val key bound

private structure NeedsAdds (before after : Needs) (imports fixed : Usize → Prop) (current : Prop) : Prop where
  importsAdded : Adds before.imports.val after.imports.val imports
  fixedAdded : Adds before.fixed.val after.fixed.val fixed
  currentAdded : after.current = true ↔ before.current = true ∨ current

private theorem needsAddsEmpty (n : Needs) : NeedsAdds n n (fun _ => False) (fun _ => False) False :=
  ⟨addsEmpty _, addsEmpty _, by simp⟩

private theorem needsAddsReplace {before after : Needs} {p q p' q' : Usize → Prop} {r r' : Prop}
    (h : NeedsAdds before after p q r) (imports : ∀ i, p i ↔ p' i)
    (fixed : ∀ i, q i ↔ q' i) (current : r ↔ r') : NeedsAdds before after p' q' r' :=
  ⟨addsReplace h.importsAdded imports, addsReplace h.fixedAdded fixed,
    h.currentAdded.trans (or_congr_right current)⟩

private theorem needsAddsUnion {a b c : Needs} {p q p' q' : Usize → Prop} {r r' : Prop}
    (first : NeedsAdds a b p q r) (rest : NeedsAdds b c p' q' r') :
    NeedsAdds a c (fun i => p i ∨ p' i) (fun i => q i ∨ q' i) (r ∨ r') := by
  refine ⟨addsUnion first.importsAdded rest.importsAdded, addsUnion first.fixedAdded rest.fixedAdded, ?_⟩
  rw [rest.currentAdded, first.currentAdded, or_assoc]

private theorem linkedNotFixed {table : Slice Target} {key : Usize} {target : Target}
    (read : Slice.index_usize table key = .ok target)
    (foreign : linkedAt table.val key = true) : fixedAt table.val key = false := by
  unfold linkedAt at foreign
  unfold fixedAt
  rw [sliceIndex read] at foreign ⊢
  cases kind : target.kind <;> simp_all [isLinked, isFixed]

/-- The input classifier either marks one identity, records a self input,
or leaves all requirements as they were. -/
private theorem inputDemandStep (table : Slice Target) (actor count : Usize)
    (inputs : Slice InputUse) (before after : Needs) (i : Usize)
    (hi : i.val < inputs.val.length)
    (currentFits : before.current = true → 1 < count.val)
    (h : read_inputs_loop table actor count inputs before i = .ok (true, after)) :
    ∃ next : Needs, ∃ j : Usize, j.val = i.val + 1 ∧
      NeedsAdds before next
        (inputImport table.val inputs.val[i.val])
        (inputFixed table.val actor inputs.val[i.val])
        (inputCurrent table.val actor count inputs.val[i.val]) ∧
      read_inputs_loop table actor count inputs next j = .ok (true, after) := by
  rw [read_inputs_loop.eq_def, ite_eq_left (show i < inputs.len from hi)] at h
  obtain ⟨input, readInput, h⟩ := bindOk h
  rw [indexed hi readInput]
  dsimp only at h
  split at h
  · simp at h
  · obtain ⟨target, readTarget, h⟩ := bindOk h
    rw [linkedRead readTarget, bind_ok] at h
    obtain ⟨next, update, h⟩ := bindOk h
    obtain ⟨j, plus, h⟩ := bindOk h
    refine ⟨next, j, advance plus, ?_, h⟩
    cases isForeign : linkedAt table.val input.target with
    | true =>
      simp only [isForeign, ite_true] at update
      obtain ⟨result, indexedMut, update⟩ := bindOk update
      obtain ⟨previous, back⟩ := result
      cases Result.ok_injective update
      have noFixed := linkedNotFixed readTarget isForeign
      refine ⟨addsReplace (vecMark indexedMut) ?_, addsReplace (addsEmpty _) ?_, ?_⟩
      · intro key
        constructor
        · rintro rfl
          exact ⟨rfl, isForeign⟩
        · exact fun used => used.1.symm
      · intro key
        simp only [inputFixed]
        constructor
        · exact False.elim
        · rintro ⟨rfl, _, _, fixed⟩
          simp [noFixed] at fixed
      · have absent : ¬ inputCurrent table.val actor count input := by
          rintro ⟨same, notLinked, _⟩
          rw [← same, isForeign] at notLinked
          contradiction
        simp [absent]
    | false =>
      simp only [isForeign, Bool.false_eq_true, ite_false] at update
      have noImport : ∀ key, False ↔ inputImport table.val input key := by
        intro key
        constructor
        · exact False.elim
        · rintro ⟨rfl, yes⟩
          simp [isForeign] at yes
      by_cases self : input.target = actor
      · rw [ite_eq_left self] at update
        cases Result.ok_injective update
        refine ⟨addsReplace (addsEmpty _) noImport, addsReplace (addsEmpty _) ?_, ?_⟩
        · intro key
          constructor
          · exact False.elim
          · rintro ⟨rfl, different, _, _⟩
            exact different self
        · have ownLocal : linkedAt table.val actor = false := self ▸ isForeign
          simp only [inputCurrent, self, ownLocal, true_and, decide_eq_true_eq]
          exact ⟨Or.inr, fun e => e.elim currentFits id⟩
      · rw [ite_eq_right self] at update
        have noCurrent : False ↔ inputCurrent table.val actor count input := by
          simp [inputCurrent, self]
        by_cases covenant : input.same_covenant = true
        · rw [ite_eq_left covenant, fixedRead readTarget, bind_ok] at update
          cases isFixed : fixedAt table.val input.target with
          | false =>
            simp only [isFixed, Bool.false_eq_true, ite_false] at update
            cases Result.ok_injective update
            apply needsAddsReplace (needsAddsEmpty before) noImport ?_ noCurrent
            intro key
            constructor
            · exact False.elim
            · rintro ⟨rfl, _, _, yes⟩
              simp [isFixed] at yes
          | true =>
            simp only [isFixed, ite_true] at update
            obtain ⟨result, indexedMut, update⟩ := bindOk update
            obtain ⟨previous, back⟩ := result
            cases Result.ok_injective update
            refine ⟨addsReplace (addsEmpty _) noImport, addsReplace (vecMark indexedMut) ?_, ?_⟩
            · intro key
              constructor
              · rintro rfl
                exact ⟨rfl, self, covenant, isFixed⟩
              · exact fun used => used.1.symm
            · simp [← noCurrent]
        · rw [ite_eq_right covenant] at update
          cases Result.ok_injective update
          apply needsAddsReplace (needsAddsEmpty before) noImport ?_ noCurrent
          intro key
          simp [inputFixed, covenant]

private theorem anyCons {a : α} {tail : List α} {p : α → Prop} :
    (p a ∨ ∃ x ∈ tail, p x) ↔ ∃ x ∈ a :: tail, p x := by
  simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]

private theorem inputsLoopSound (table : Slice Target) (actor count : Usize)
    (inputs : Slice InputUse) (before after : Needs) (i : Usize)
    (currentFits : before.current = true → 1 < count.val)
    (h : read_inputs_loop table actor count inputs before i = .ok (true, after)) :
    NeedsAdds before after
      (fun key => ∃ input ∈ inputs.val.drop i.val, inputImport table.val input key)
      (fun key => ∃ input ∈ inputs.val.drop i.val, inputFixed table.val actor input key)
      (∃ input ∈ inputs.val.drop i.val, inputCurrent table.val actor count input) := by
  generalize remaining : inputs.val.length - i.val = fuel
  induction fuel generalizing i before with
  | zero =>
    have outside : ¬ i < inputs.len := by change ¬ i.val < inputs.val.length; omega
    rw [read_inputs_loop.eq_def, ite_eq_right outside] at h
    have same : before = after := by simpa using h
    rw [same, List.drop_eq_nil_iff.mpr (by omega : inputs.val.length ≤ i.val)]
    exact needsAddsReplace (needsAddsEmpty _) (by simp) (by simp) (by simp)
  | succ fuel ih =>
    have hi : i.val < inputs.val.length := by omega
    obtain ⟨next, j, jVal, added, rest⟩ := inputDemandStep table actor count inputs before after i hi currentFits h
    have fits : next.current = true → 1 < count.val := by
      intro current
      rcases added.currentAdded.mp current with prior | ⟨_, _, later⟩
      · exact currentFits prior
      · exact later
    have tail := ih next j fits rest (by omega)
    rw [jVal] at tail
    apply needsAddsReplace (needsAddsUnion added tail)
    · intro key
      rw [List.drop_eq_getElem_cons hi]
      exact anyCons (p := fun x => inputImport table.val x key)
    · intro key
      rw [List.drop_eq_getElem_cons hi]
      exact anyCons (p := fun x => inputFixed table.val actor x key)
    · rw [List.drop_eq_getElem_cons hi]
      exact anyCons (p := inputCurrent table.val actor count)


private theorem entrySound (table : Slice Target) (actor count : Usize) (entry : EntryUses)
    (before after : Needs) (currentFits : before.current = true → 1 < count.val)
    (h : read_entry table actor count entry before = .ok (true, after)) :
    NeedsAdds before after (entryImport table.val entry) (entryFixed table.val actor entry)
      (entryCurrent table.val actor count entry) := by
  unfold read_entry at h
  obtain ⟨first, readInputs, h⟩ := bindOk h
  obtain ⟨inputOk, inputNeeds⟩ := first
  cases inputOk
  · simp at h
  · simp [lift, alloc.vec.Vec.deref_mut] at h
    obtain ⟨second, readForeign, h⟩ := bindOk h
    obtain ⟨foreignOk, foreignFlags⟩ := second
    cases foreignOk
    · simp at h
    · simp at h
      obtain ⟨third, readSuccessors, h⟩ := bindOk h
      obtain ⟨successorsOk, successorFlags⟩ := third
      cases successorsOk
      · simp at h
      · simp at h
        obtain ⟨fourth, readExplicit, h⟩ := bindOk h
        obtain ⟨explicitOk, explicitFlags⟩ := fourth
        cases Result.ok_injective h
        have inputs := inputsLoopSound table actor count entry.inputs.deref before inputNeeds
          0#usize currentFits readInputs
        have foreign := targetsSound table actor entry.foreign_outputs.deref false readForeign
        have successors := targetsSound table actor entry.successors.deref true readSuccessors
        have explicit := markSound entry.fixed_inputs.deref readExplicit
        refine ⟨?_, ?_, ?_⟩
        · apply addsReplace (addsUnion inputs.importsAdded foreign)
          intro key
          simp [entryImport, derefVal, eligible]
        · apply addsReplace (addsUnion (addsUnion inputs.fixedAdded successors) explicit)
          intro key
          simp [entryFixed, derefVal, eligible, or_assoc]
        · simpa [entryCurrent, derefVal] using inputs.currentAdded

private theorem entriesLoopSound (table : Slice Target) (actor count : Usize)
    (entries : Slice EntryUses) (before after : Needs) (i : Usize)
    (currentFits : before.current = true → 1 < count.val)
    (h : read_entries_loop table actor count entries before i = .ok (true, after)) :
    NeedsAdds before after
      (fun key => ∃ entry ∈ entries.val.drop i.val, entryImport table.val entry key)
      (fun key => ∃ entry ∈ entries.val.drop i.val, entryFixed table.val actor entry key)
      (∃ entry ∈ entries.val.drop i.val, entryCurrent table.val actor count entry) := by
  generalize remaining : entries.val.length - i.val = fuel
  induction fuel generalizing i before with
  | zero =>
    have outside : ¬ i < entries.len := by change ¬ i.val < entries.val.length; omega
    rw [read_entries_loop.eq_def, ite_eq_right outside] at h
    have same : before = after := by simpa using h
    rw [same, List.drop_eq_nil_iff.mpr (by omega : entries.val.length ≤ i.val)]
    exact needsAddsReplace (needsAddsEmpty _) (by simp) (by simp) (by simp)
  | succ fuel ih =>
    have hi : i.val < entries.val.length := by omega
    rw [read_entries_loop.eq_def, ite_eq_left (show i < entries.len from hi)] at h
    obtain ⟨entry, readEntry, h⟩ := bindOk h
    obtain ⟨entryResult, readNeeds, h⟩ := bindOk h
    obtain ⟨entryOk, next⟩ := entryResult
    cases entryOk
    · simp at h
    · obtain ⟨j, plus, h⟩ := bindOk h
      have jVal := advance plus
      have added := entrySound table actor count entry before next currentFits readNeeds
      have fits : next.current = true → 1 < count.val := by
        intro current
        rcases added.currentAdded.mp current with prior | ⟨_, _, _, _, later⟩
        · exact currentFits prior
        · exact later
      have rest := ih next j fits h (by omega)
      rw [jVal] at rest
      apply needsAddsReplace (needsAddsUnion added rest)
      · intro key
        rw [List.drop_eq_getElem_cons hi, indexed hi readEntry]
        exact anyCons (p := fun e => entryImport table.val e key)
      · intro key
        rw [List.drop_eq_getElem_cons hi, indexed hi readEntry]
        exact anyCons (p := fun e => entryFixed table.val actor e key)
      · rw [List.drop_eq_getElem_cons hi, indexed hi readEntry]
        exact anyCons (p := entryCurrent table.val actor count)

private theorem replicateClear (len i : Nat) :
    (List.replicate len false)[i]? ≠ some true := by
  rw [List.getElem?_replicate]
  split <;> decide

/-- The required identities are exactly those selected by the resolved source
uses. The initial linked actor values are included before reading entries. -/
theorem requirementsSound (source : Source Id E) (out : Needs)
    (h : needs source = .ok (.Ok out)) : Requirements source out := by
  unfold needs at h
  obtain ⟨importsInit, makeImports, h⟩ := bindOk h
  obtain ⟨fixedInit, makeFixed, h⟩ := bindOk h
  simp [lift, alloc.vec.Vec.deref_mut] at h
  obtain ⟨initial, markValues, h⟩ := bindOk h
  obtain ⟨valuesOk, importValues⟩ := initial
  cases valuesOk
  · simp at h
  · obtain ⟨result, readEntries, h⟩ := bindOk h
    obtain ⟨entriesOk, finalNeeds⟩ := result
    cases entriesOk
    · simp at h
    · have same : finalNeeds = out := by simpa using h
      subst finalNeeds
      have imported := flagsSound makeImports
      have fixed := flagsSound makeFixed
      have values := markSound source.actor_values markValues
      have entries := entriesLoopSound source.targets source.current_actor source.local_count
        source.entries _ out 0#usize (by simp) readEntries
      have baseImportLength : importValues.val.length = source.targets.val.length := by
        rw [values.length]
        change importsInit.val.length = source.targets.val.length
        rw [imported, List.length_replicate]
        rfl
      have baseFixedLength : fixedInit.val.length = source.targets.val.length := by
        rw [fixed, List.length_replicate]
        rfl
      refine ⟨baseImportLength.symm.trans entries.importsAdded.length.symm,
        baseFixedLength.symm.trans entries.fixedAdded.length.symm, ?_, ?_, ?_⟩
      · intro key
        rw [entries.importsAdded.atIndex]
        have marked := values.atIndex key
        change importValues.val[key.val]? = some true ↔
          importsInit.val[key.val]? = some true ∨ key ∈ source.actor_values.val at marked
        simp only [imported, replicateClear, false_or] at marked
        simp [marked, alloc.vec.Vec.val]
      · intro key
        rw [entries.fixedAdded.atIndex]
        have clear : fixedInit.val[key.val]? ≠ some true := by rw [fixed]; apply replicateClear
        simp [clear]
      · simpa using entries.currentAdded

/-- Success of the extracted constants gate fixes the complete declaration
list from the resolved source uses and the artifact's template layout. -/
theorem sound (source : Source Id E) (layout : Layout)
    (accepted : check api copy resolve a r source contract layout = .ok (.Ok ())) :
    ∃ selectedNeeds, Requirements source selectedNeeds ∧
      Verified api resolve a r source contract layout selectedNeeds := by
  unfold check at accepted
  obtain ⟨sharedResult, checkedShared, accepted⟩ := bindOk accepted
  cases sharedResult with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
  | Ok sharedEnd =>
  simp [core.result.Result.Insts.CoreOpsTry.branch] at accepted
  obtain ⟨needsResult, decoded, accepted⟩ := bindOk accepted
  cases needsResult with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
  | Ok requirements =>
  simp at accepted
  have selection := requirementsSound source requirements decoded
  obtain ⟨importResult, checkedImports, accepted⟩ := bindOk accepted
  cases importResult with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
  | Ok importEnd =>
  simp at accepted
  obtain ⟨fixedResult, checkedFixed, accepted⟩ := bindOk accepted
  cases fixedResult with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
  | Ok fixedEnd =>
  simp at accepted
  obtain ⟨sharedCount, sharedCover⟩ :=
    sharedLoop api copy resolve a r contract source.shared 0#usize sharedEnd checkedShared
  have sharedCount : sharedEnd.val = (source.shared.val.map Slot.shared).length := by
    simpa using sharedCount
  have sharedCover : Covers Read 0 (source.shared.val.map Slot.shared) := by
    simpa using sharedCover
  obtain ⟨importCount, importCover⟩ := importsSound api resolve a r contract source.targets
    requirements.imports.deref (by simpa only [derefVal] using selection.importLength) sharedEnd importEnd checkedImports
  obtain ⟨fixedCount, fixedCover⟩ := fixedSound api resolve a r contract source.targets
    requirements.fixed.deref (by simpa only [derefVal] using selection.fixedLength) importEnd fixedEnd checkedFixed
  simp only [derefVal] at importCount importCover fixedCount fixedCover
  have tail : (requirements.current = true → LayoutFits layout) ∧
      Covers Read fixedEnd.val (if requirements.current then sizeSlots source layout else []) ∧
      ∃ len : Usize, api.constants_len a contract = .ok len ∧
        len.val = fixedEnd.val + (if requirements.current then sizeSlots source layout else []).length := by
    cases current : requirements.current with
    | false =>
      simp only [current, Bool.false_eq_true, ite_false, List.length_nil, Nat.add_zero] at accepted ⊢
      exact ⟨False.elim, .nil _, fixedEnd, exactEnd accepted, rfl⟩
    | true =>
      simp only [current, ite_true] at accepted ⊢
      obtain ⟨fit, covered, len, read, lenEq⟩ :=
        sizeSlotsSound api resolve a r contract source layout fixedEnd accepted
      exact ⟨fun _ => fit, covered, len, read, lenEq⟩
  obtain ⟨fit, tailCover, len, read, lenEq⟩ := tail
  refine ⟨requirements, selection, ⟨len, read, ?_⟩, ?_, fit⟩
  · simp only [slots, List.length_append]
    omega
  · simp only [slots, List.append_assoc]
    apply coversAppend sharedCover
    rw [Nat.zero_add, ← sharedCount]
    apply coversAppend importCover
    rw [← importCount]
    apply coversAppend fixedCover
    rwa [← fixedCount]

end Constants
