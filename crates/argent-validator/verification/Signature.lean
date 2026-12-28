import SignatureSpec
import ReaderProof

open Aeneas Aeneas.Std Aeneas.Std.WP ReaderProof SignatureSpec

namespace Signature

open Validator.check.signature

private theorem passGuard {p : Prop} [Decidable p] {next : Result Bool}
    (accepted : (if p then next else .ok false) = .ok true) : p ∧ next = .ok true := by
  by_cases h : p <;> simp_all

private theorem passUnless {p : Prop} [Decidable p] {next : Result Bool}
    (accepted : (if p then .ok false else next) = .ok true) : ¬ p ∧ next = .ok true := by
  by_cases h : p <;> simp_all

private theorem passThen {first next : Result Bool}
    (accepted : (do
      let passed ← first
      if passed then next else .ok false) = .ok true) :
    first = .ok true ∧ next = .ok true := by
  obtain ⟨passed, checked, rest⟩ := bindOk accepted
  obtain ⟨rfl, success⟩ := passGuard rest
  exact ⟨checked, success⟩

private theorem nameSound {lhs rhs : Slice U8} (accepted : same_name lhs rhs = .ok true) :
    lhs = rhs := byteEq lhs rhs accepted

private theorem derefEq (v : alloc.vec.Vec α) : v.deref = v.slice :=
  Slice.ext _ _ (by simp [alloc.vec.Vec.deref, alloc.vec.Vec.val])

private theorem vecNameSound (lhs rhs : alloc.vec.Vec U8)
    (accepted : same_name lhs.deref rhs.deref = .ok true) : lhs = rhs := by
  rw [derefEq, derefEq] at accepted
  exact alloc.vec.Vec.ext _ _ (congrArg Slice.val (nameSound accepted))

private theorem shapeSound {lhs rhs : Shape} (accepted : same_shape lhs rhs = .ok true) :
    lhs = rhs := by
  cases lhs <;> cases rhs <;> simp_all [same_shape]

private theorem baseSound {lhs rhs : Base} (accepted : same_base lhs rhs = .ok true) :
    lhs = rhs := by
  cases lhs <;> cases rhs <;> simp_all only [same_base, Result.ok.injEq, Bool.false_eq_true]
  exact congrArg Base.Named (vecNameSound _ _ accepted)

private theorem typeEq {lhs rhs : Validator.check.signature.Type} (base : lhs.base = rhs.base)
    (inner : lhs.inner = rhs.inner) (outer : lhs.outer = rhs.outer) : lhs = rhs := by
  cases lhs
  cases rhs
  simp only [Validator.check.signature.Type.mk.injEq]
  exact ⟨base, inner, outer⟩

private theorem typeSound {lhs rhs : Validator.check.signature.Type}
    (accepted : same_type lhs rhs = .ok true) : lhs = rhs := by
  unfold same_type at accepted
  obtain ⟨base, rest⟩ := passThen accepted
  obtain ⟨inner, outer⟩ := passThen rest
  exact typeEq (baseSound base) (shapeSound inner) (shapeSound outer)

private theorem namedSound {base : Base} (expected : alloc.vec.Vec U8)
    (accepted : named base expected.deref = .ok true) : base = .Named expected := by
  cases base <;> simp_all only [named, Result.ok.injEq, Bool.false_eq_true]
  exact congrArg Base.Named (vecNameSound _ _ accepted)

private theorem paramEq {lhs rhs : Param} (sameName : lhs.name = rhs.name)
    (sameType : lhs.ty = rhs.ty) : lhs = rhs := by
  cases lhs
  cases rhs
  simp_all

private theorem scalarOuter {shape : Shape}
    (accepted : (match shape with
      | .Scalar => .ok true
      | .Dynamic => .ok false
      | .Fixed _ => .ok false : Result Bool) = .ok true) : shape = .Scalar := by
  cases shape <;> simp_all

private theorem stateBytes {fits} :
    (Array.make 5#usize [83#u8, 116#u8, 97#u8, 116#u8, 101#u8] fits).to_slice = stateName.deref := by
  apply Slice.ext
  simp [Array.val_to_slice, alloc.vec.Vec.deref, stateName]

private theorem authoredSound {source : AuthoredParam} {target : Param}
    (accepted : check_authored source target = .ok true) : target = authoredSlot source := by
  unfold check_authored at accepted
  obtain ⟨compareName, typed⟩ := passThen accepted
  apply paramEq (vecNameSound source.name target.name compareName).symm
  cases source with
  | mk label base shape =>
    cases base <;> simp only [authoredSlot, authoredType, oneDimension] at ⊢
    case Scalar base =>
      obtain ⟨sameBase, rest⟩ := passThen typed
      obtain ⟨sameInner, scalar⟩ := passThen rest
      exact typeEq (baseSound sameBase) (shapeSound sameInner) (scalarOuter scalar)
    case ActorEnum => exact typeSound (by simpa only [ty, bind_ok] using typed)
    case ActorHandle => exact typeSound typed
    case CovenantId => exact typeSound typed
    case P2sh => exact typeSound typed
    case State state owned storage physical =>
      obtain ⟨sameInner, rest⟩ := passThen typed
      obtain ⟨scalar, matched⟩ := passThen rest
      have baseEq : target.ty.base = .Named (if owned && storage && physical then stateName else state) := by
        cases owned <;> cases storage <;> cases physical <;> simp at matched ⊢
        all_goals first
          | exact namedSound _ matched
          | exact namedSound _ (by simpa only [lift, bind_ok, stateBytes] using matched)
      exact typeEq baseEq (shapeSound sameInner) (scalarOuter scalar)

private theorem witnessTypeExact (kind : WitnessKind) : witness_type kind = .ok (witnessType kind) := by
  cases kind <;> try rfl
  all_goals rename_i flag; cases flag <;> rfl

private theorem witnessSound {source : Witness} {target : Param}
    (accepted : check_witness source target = .ok true) : target = witnessSlot source := by
  unfold check_witness at accepted
  obtain ⟨compareName, typed⟩ := passThen accepted
  rw [witnessTypeExact, bind_ok] at typed
  exact paramEq (vecNameSound source.name target.name compareName).symm (typeSound typed)

private theorem addValue {lhs rhs sum : Usize}
    (added : (lhs + rhs : Result Usize) = .ok sum) : sum.val = lhs.val + rhs.val := by
  have arithmetic := UScalar.add_equiv lhs rhs
  rw [added] at arithmetic
  exact arithmetic.2.1

private theorem usizeIndex (s : Slice α) (i : Nat) (inside : i < s.val.length) :
    ∃ k : Usize, k.val = i := by
  have fits : i < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
  exact ⟨Usize.ofNatCore i fits, Usize.ofNatCore_val_eq fits⟩

/-- Every successful loop step checks one position and supplies a successful
continuation. Induct on the distance from the current position to the requested one. -/
private theorem rangeCoverage (stop : Nat) (accepted covered : Usize → Prop)
    (step : ∀ i : Usize, i.val < stop → accepted i →
      covered i ∧ ∃ next : Usize, next.val = i.val + 1 ∧ accepted next)
    (i k : Usize) (start : i.val ≤ k.val) (inside : k.val < stop)
    (success : accepted i) : covered k := by
  generalize distance : k.val - i.val = n
  induction n generalizing i with
  | zero =>
    have same : i = k := UScalar.eq_of_val_eq (by omega)
    exact same ▸ (step i (by omega) success).1
  | succ n ih =>
    obtain ⟨_, next, advance, rest⟩ := step i (by omega) success
    exact ih next (by omega) rest (by omega)

private theorem eqMap {source : List α} {target : List β} {f : α → β}
    (length : target.length = source.length)
    (atIndex : ∀ i, i < source.length → target[i]? = source[i]?.map f) :
    target = source.map f := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map]
  by_cases inside : i < source.length
  · exact atIndex i inside
  · rw [List.getElem?_eq_none (by omega : target.length ≤ i),
      List.getElem?_eq_none (by omega : source.length ≤ i), Option.map_none]

/-- The witness slice is the entire list of resolved witness roles in order,
with the required name and type at each position. -/
theorem witnessesSound {source : Slice Witness} {params : Slice Param}
    (accepted : check_witnesses source params = .ok true) :
    params.val = source.val.map witnessSlot := by
  unfold check_witnesses at accepted
  obtain ⟨sameLength, loop⟩ := passUnless accepted
  have length : source.val.length = params.val.length := by simpa using sameLength
  apply eqMap length.symm
  intro i inside
  obtain ⟨k, rfl⟩ := usizeIndex source i inside
  apply rangeCoverage source.val.length
    (fun j => check_witnesses_loop source params j = .ok true)
    (fun j => params.val[j.val]? = source.val[j.val]?.map witnessSlot) ?_ 0#usize k (by simp) inside loop
  intro j hj success
  rw [check_witnesses_loop.eq_def, ite_eq_left (show j < source.len from hj)] at success
  obtain ⟨witness, readWitness, rest⟩ := bindOk success
  obtain ⟨param, readParam, rest⟩ := bindOk rest
  obtain ⟨matched, rest⟩ := passThen rest
  obtain ⟨next, increment, rest⟩ := bindOk rest
  refine ⟨?_, next, by simpa using addValue increment, rest⟩
  rw [sliceIndex readWitness, sliceIndex readParam, witnessSound matched, Option.map_some]

private theorem authoredRange {source : Slice AuthoredParam} {params : Slice Param} {offset : Usize}
    (enough : offset.val + source.val.length ≤ params.val.length)
    (accepted : check_authored_params source params offset = .ok true) :
    ((params.val.drop offset.val).take source.val.length) = source.val.map authoredSlot := by
  apply eqMap (by simp only [List.length_take, List.length_drop]; omega)
  intro i inside
  rw [List.getElem?_take, ite_eq_left inside, List.getElem?_drop]
  obtain ⟨k, rfl⟩ := usizeIndex source i inside
  apply rangeCoverage source.val.length
    (fun j => check_authored_params_loop source params offset j = .ok true)
    (fun j => params.val[offset.val + j.val]? = source.val[j.val]?.map authoredSlot)
    ?_ 0#usize k (by simp) inside accepted
  intro j hj success
  rw [check_authored_params_loop.eq_def, ite_eq_left (show j < source.len from hj)] at success
  obtain ⟨authored, readAuthored, rest⟩ := bindOk success
  obtain ⟨position, added, rest⟩ := bindOk rest
  obtain ⟨param, readParam, rest⟩ := bindOk rest
  obtain ⟨matched, rest⟩ := passThen rest
  obtain ⟨next, increment, rest⟩ := bindOk rest
  refine ⟨?_, next, by simpa using addValue increment, rest⟩
  rw [← addValue added, sliceIndex readAuthored, sliceIndex readParam,
    authoredSound matched, Option.map_some]

private theorem nameRefl (bytes : Slice U8) : same_name bytes bytes = .ok true := by
  obtain ⟨same, compared, exactMatch⟩ := specReturn
    (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 bytes bytes
      (fun _ _ => by simp [spec_ok]))
  exact compared.trans (congrArg Result.ok (exactMatch.mpr rfl))

/-- The inner loop compares a parameter with each preceding position. Once
its Boolean accumulator becomes false, the loop returns false immediately. -/
private theorem namesBefore {params : Slice Param} {i j : Usize} (earlier : j.val < i.val)
    (accepted : unique_names_loop0_loop0 params i true 0#usize = .ok true) :
    ∃ before after, params.val[j.val]? = some before ∧ params.val[i.val]? = some after ∧
      before.name ≠ after.name := by
  apply rangeCoverage i.val
    (fun k => unique_names_loop0_loop0 params i true k = .ok true)
    (fun k => ∃ before after, params.val[k.val]? = some before ∧ params.val[i.val]? = some after ∧
      before.name ≠ after.name) ?_ 0#usize j (by simp) earlier accepted
  intro k hk success
  rw [unique_names_loop0_loop0.eq_def, ite_eq_left (show true = true from rfl),
    ite_eq_left (show k < i from hk)] at success
  obtain ⟨after, readAfter, rest⟩ := bindOk success
  obtain ⟨before, readBefore, rest⟩ := bindOk rest
  obtain ⟨same, compared, rest⟩ := bindOk rest
  obtain ⟨next, increment, rest⟩ := bindOk rest
  have different : same = false := by
    cases same with
    | false => rfl
    | true =>
      rw [unique_names_loop0_loop0.eq_def] at rest
      simp at rest
  subst same
  refine ⟨⟨before, after, sliceIndex readBefore, sliceIndex readAfter, ?_⟩,
    next, by simpa using addValue increment, rest⟩
  intro equal
  rw [equal, nameRefl] at compared
  simp at compared

private theorem uniqueNamesSound {params : Slice Param} (accepted : unique_names params = .ok true) :
    (params.val.map Param.name).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map, List.pairwise_iff_getElem]
  intro lo hi hlo hhi earlier
  obtain ⟨j, jVal⟩ := usizeIndex params lo hlo
  obtain ⟨i, iVal⟩ := usizeIndex params hi hhi
  have compared : unique_names_loop0_loop0 params i true 0#usize = .ok true := by
    apply rangeCoverage params.val.length
      (fun k => unique_names_loop0 params k true = .ok true)
      (fun k => unique_names_loop0_loop0 params k true 0#usize = .ok true)
      ?_ 1#usize i (by simp; omega) (by simpa only [iVal]) accepted
    intro k hk success
    rw [unique_names_loop0.eq_def, ite_eq_left (show true = true from rfl),
      ite_eq_left (show k < params.len from hk)] at success
    obtain ⟨unique, scanned, rest⟩ := bindOk success
    obtain ⟨next, increment, rest⟩ := bindOk rest
    have allDistinct : unique = true := by
      cases unique with
      | true => rfl
      | false =>
        rw [unique_names_loop0.eq_def] at rest
        simp at rest
    subst unique
    exact ⟨scanned, next, by simpa using addValue increment, rest⟩
  obtain ⟨before, after, atBefore, atAfter, distinct⟩ :=
    namesBefore (j := j) (by simpa only [iVal, jVal]) compared
  rw [jVal, List.getElem?_eq_getElem hlo, Option.some.injEq] at atBefore
  rw [iVal, List.getElem?_eq_getElem hhi, Option.some.injEq] at atAfter
  simpa only [atBefore, atAfter] using distinct

/-- Both bus cases check the same authored range and witness suffix. The
initial offset fixes the split and the preceding prefix accounts for the bus. -/
private theorem paramsAfterBus (source : Signature) (params : Slice Param) (offset : Usize)
    (busPrefix : params.val.take offset.val = source.bus.toList.map busSlot)
    (accepted : (do
      let remaining ← params.len - offset
      if remaining < source.authored.len then .ok false
      else
        let authored ← check_authored_params source.authored.deref params offset
        if authored then
          let start ← offset + source.authored.len
          let suffix ← core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Param) params ⟨start⟩
          let witnesses ← check_witnesses source.witnesses.deref suffix
          if witnesses then unique_names params else .ok false
        else .ok false) = .ok true) : ParametersVerified source params := by
  obtain ⟨remaining, subtracted, rest⟩ := bindOk accepted
  obtain ⟨notShort, rest⟩ := passUnless rest
  obtain ⟨checkedAuthored, rest⟩ := passThen rest
  obtain ⟨start, added, rest⟩ := bindOk rest
  obtain ⟨suffix, readSuffix, rest⟩ := bindOk rest
  obtain ⟨checkedWitnesses, checkedNames⟩ := passThen rest
  have sub := UScalar.sub_equiv params.len offset
  rw [subtracted] at sub
  have remainingVal : params.val.length = remaining.val + offset.val := sub.2.1
  have enough : offset.val + source.authored.val.length ≤ params.val.length := by
    change ¬ remaining.val < source.authored.val.length at notShort
    omega
  have startVal : start.val = offset.val + source.authored.val.length := addValue added
  have valid : start ≤ params.len := by
    change start.val ≤ params.val.length
    omega
  have sliceSpec := core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨start⟩ params valid
  rw [Slice.index_SliceIndexRangeFromUsizeSliceInst] at readSuffix
  rw [readSuffix, spec_ok] at sliceSpec
  have authoredExact : ((params.val.drop offset.val).take source.authored.val.length) =
      source.authored.val.map authoredSlot := by
    have rangeBound : offset.val + source.authored.deref.val.length ≤ params.val.length := by
      simpa only [alloc.vec.Vec.deref, Slice.from_val] using enough
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using authoredRange rangeBound checkedAuthored
  have witnessesExact : (params.val.drop offset.val).drop source.authored.val.length = witnessSlots source := by
    rw [List.drop_drop, ← startVal, ← sliceSpec.1]
    simpa only [witnessSlots, alloc.vec.Vec.deref, Slice.from_val] using witnessesSound checkedWitnesses
  refine ⟨?_, uniqueNamesSound checkedNames⟩
  calc
    params.val = params.val.take offset.val ++ params.val.drop offset.val :=
      (List.take_append_drop _ _).symm
    _ = source.bus.toList.map busSlot ++
        ((params.val.drop offset.val).take source.authored.val.length ++
         (params.val.drop offset.val).drop source.authored.val.length) := by
      rw [busPrefix, List.take_append_drop]
    _ = slots source := by rw [authoredExact, witnessesExact, slots, List.append_assoc]

private theorem parametersSound (source : Signature) (params : Slice Param)
    (accepted : check_params source params = .ok true) : ParametersVerified source params := by
  unfold check_params at accepted
  cases busRead : source.bus with
  | none =>
    rw [busRead] at accepted
    exact paramsAfterBus source params 0#usize (by simp [busRead]) accepted
  | some bus =>
    rw [busRead] at accepted
    obtain ⟨_, _, rest⟩ := bindOk accepted
    obtain ⟨_, rest⟩ := passUnless rest
    obtain ⟨param, atBus, rest⟩ := bindOk rest
    obtain ⟨compared, rest⟩ := passThen rest
    simp only [ty, bind_ok] at rest
    obtain ⟨typed, rest⟩ := passThen rest
    have busExact : param = busSlot bus :=
      paramEq (vecNameSound param.name bus compared) (typeSound typed)
    have firstSlot : params.val[0]? = some (busSlot bus) := by
      simpa only [busExact, UScalar.ofNatCore_val_eq] using sliceIndex atBus
    apply paramsAfterBus source params 1#usize _ rest
    rw [busRead]
    change params.val.take 1 = [busSlot bus]
    cases list : params.val <;> simp [list] at firstSlot ⊢
    exact firstSlot

/-- Success verifies the complete retained Sil entry signature. -/
theorem retainedSound (source : Signature) (header : Header) (params : Slice Param)
    (accepted : check source header params = .ok true) : RetainedVerified source header params := by
  unfold check at accepted
  obtain ⟨entry, rest⟩ := passGuard accepted
  obtain ⟨compared, rest⟩ := passThen rest
  obtain ⟨attrs, rest⟩ := passGuard rest
  obtain ⟨returns, rest⟩ := passGuard rest
  obtain ⟨noTuple, checkedParams⟩ := passUnless rest
  exact ⟨(nameSound compared).trans (derefEq _), entry, attrs, returns,
    by simpa using noTuple, parametersSound source params checkedParams⟩

/-- Success verifies the portable ABI, its copied witness list, and the
artifact entry metadata supplied by the artifact reader. -/
theorem artifactSound (source : Signature) (contract : Slice U8) (header : ArtifactHeader)
    (params witnesses : Slice Param)
    (accepted : check_artifact source contract header params witnesses = .ok true) :
    ArtifactVerified source contract header params witnesses := by
  unfold check_artifact at accepted
  obtain ⟨contractMatch, rest⟩ := passThen accepted
  obtain ⟨entryMatch, rest⟩ := passThen rest
  obtain ⟨dispatch, rest⟩ := passGuard rest
  obtain ⟨checkedParams, checkedWitnesses⟩ := passThen rest
  exact ⟨nameSound contractMatch, (nameSound entryMatch).trans (derefEq _), dispatch,
    parametersSound source params checkedParams,
    by simpa only [witnessSlots, alloc.vec.Vec.deref, Slice.from_val] using witnessesSound checkedWitnesses⟩

/-- A consumer can use the separately stored artifact witnesses as the
argument suffix starting immediately after the bus and authored parameters. -/
theorem artifactWitnessSuffix {source : Signature} {contract : Slice U8} {header : ArtifactHeader}
    {params witnesses : Slice Param} (verified : ArtifactVerified source contract header params witnesses) :
    params.val.drop (source.bus.toList.length + source.authored.val.length) = witnesses.val := by
  rw [verified.parameters.exactSlots, verified.exactWitnesses, slots]
  exact List.drop_left' (by simp)

/-- Both extracted entry points enforce their corresponding ABI specification. -/
theorem sound :
    (∀ source header params, check source header params = .ok true → RetainedVerified source header params) ∧
    (∀ source contract header params witnesses,
      check_artifact source contract header params witnesses = .ok true →
        ArtifactVerified source contract header params witnesses) :=
  ⟨retainedSound, artifactSound⟩

end Signature
