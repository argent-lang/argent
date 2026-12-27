import ValueGateSpec
import Preservation
import ReaderProof

open Aeneas Aeneas.Std Validator ReaderProof

namespace ValueGate

private theorem incrementValue {i next : Usize}
    (increment : (i + 1#usize : Result Usize) = .ok next) :
    next.val = i.val + 1 := by
  have arithmetic := UScalar.add_equiv i (1#usize)
  rw [increment] at arithmetic
  exact arithmetic.2.1

private theorem checked {b : Bool} {pass fail : Result α} {x : α}
    (rejected : fail ≠ .ok x) (h : (if b then pass else fail) = .ok x) :
    b = true ∧ pass = .ok x := by
  cases b <;> simp_all

private theorem comparedBytes {left right : Slice U8} {same : Bool}
    (h : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 left right = .ok same) :
    same = true ↔ left = right := by
  have spec := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 left right
    (fun _ _ => by simp [WP.spec_ok])
  rw [h, WP.spec_ok] at spec
  exact spec

private theorem nameMatched {left right : Slice U8}
    (h : core.cmp.impls.PartialEqShared.ne
      (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) left right = .ok false) :
    left = right := by
  change (do
    let same ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 left right
    Result.ok (!same)) = .ok false at h
  obtain ⟨same, compare, negated⟩ := bindOk h
  exact (comparedBytes compare).mp (by simpa using negated)

private theorem dimensionMatched {source target : Option check.values.types.Dimension}
    (h : check.values.types.dimension_matches source target = .ok true) : target = source := by
  cases source with
  | none => cases target <;> simp_all [check.values.types.dimension_matches]
  | some source =>
    cases target with
    | none => simp [check.values.types.dimension_matches] at h
    | some target =>
      cases source <;> cases target <;>
        simp_all [check.values.types.dimension_matches]
      exact (byteEq _ _ h).symm

private theorem baseMatched {source target : check.values.types.TypeBase}
    (h : check.values.types.base_matches source target = .ok true) :
    target = retainedBase source := by
  cases source <;> cases target <;>
    simp_all [check.values.types.base_matches, retainedBase,
      check.values.types.INT, check.values.types.BYTE]
  all_goals first | exact (byteEq _ _ h).symm | exact byteEq _ _ h

section Types

variable {V Ty S E : Type}
variable (terms : check.values.Terms V Ty S E) (v : V)

private theorem readType {sourceBase : check.values.types.TypeBase}
    {sourceDim : Option check.values.types.Dimension} {target : Ty}
    {offset finish : Usize}
    (h : (do
      let base ← terms.type_base v target
      let sameBase ← check.values.types.base_matches sourceBase base
      if sameBase then
        let dim ← terms.type_dimension v target offset
        let sameDim ← check.values.types.dimension_matches sourceDim dim
        if sameDim then
          let extra ← terms.type_dimension v target finish
          Result.ok (core.option.Option.is_none extra)
        else Result.ok false
      else Result.ok false) = .ok true) :
    terms.type_base v target = .ok (retainedBase sourceBase) ∧
    terms.type_dimension v target offset = .ok sourceDim ∧
    terms.type_dimension v target finish = .ok none := by
  obtain ⟨base, baseRead, h⟩ := bindOk h
  obtain ⟨same, baseCompare, h⟩ := bindOk h
  obtain ⟨rfl, h⟩ := checked (by simp) h
  obtain ⟨dim, dimRead, h⟩ := bindOk h
  obtain ⟨same, dimCompare, h⟩ := bindOk h
  obtain ⟨rfl, h⟩ := checked (by simp) h
  obtain ⟨extra, extraRead, h⟩ := bindOk h
  refine ⟨baseMatched baseCompare ▸ baseRead, dimensionMatched dimCompare ▸ dimRead, ?_⟩
  cases extra <;> simp_all [core.option.Option.is_none]

/-- The signature's declared-type check verifies the actual base and
dimensions exposed by the retained type reader. -/
theorem declared_type_sound (source : check.values.types.DeclaredType) (target : Ty)
    (h : check.values.types.declared terms v source target = .ok true) :
    TypeMatches terms v source target := by
  obtain ⟨base, dim⟩ := source
  rw [check.values.types.declared] at h
  cases base <;> simp only at h
  case NominalBytes =>
    obtain ⟨width, readWidth, h⟩ := bindOk h
    obtain ⟨same, compareWidth, h⟩ := bindOk h
    obtain ⟨rfl, h⟩ := checked (by simp) h
    obtain ⟨finish, finishRead, h⟩ := bindOk h
    obtain ⟨baseRead, dimRead, noExtra⟩ :=
      readType terms v h
    refine ⟨baseRead, fun _ => dimensionMatched compareWidth ▸ readWidth, dimRead, ?_⟩
    intro present
    cases dim with
    | none => simp at present
    | some dim =>
      have finishEq : finish = 2#usize :=
        UScalar.eq_of_val_eq (incrementValue finishRead)
      exact finishEq ▸ noExtra
  all_goals
    obtain ⟨finish, finishRead, h⟩ := bindOk h
    obtain ⟨baseRead, dimRead, noExtra⟩ := readType terms v h
    refine { base := baseRead, nominalWidth := ?_, dimension := dimRead, noExtra := ?_ }
    · intro impossible
      cases impossible
    intro present
    cases dim with
    | none => simp at present
    | some dim =>
      have finishEq : finish = 1#usize :=
        UScalar.eq_of_val_eq (incrementValue finishRead)
      exact finishEq ▸ noExtra

end Types

private theorem pushed {α : Type} {v out : alloc.vec.Vec α} {x : α}
    (h : v.push x = .ok out) : out.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  simp only at h
  split at h
  · simpa [List.concat_eq_append] using
      congrArg alloc.vec.Vec.val (Result.ok_injective h).symm
  · simp at h

private theorem copyNameLoop (nameBytes : Slice U8) (i : Usize) (v out : alloc.vec.Vec U8)
    (h : check.values.copy_name_loop nameBytes v i = .ok out) :
    out.val = v.val ++ nameBytes.val.drop i.val := by
  rw [check.values.copy_name_loop.eq_def] at h
  by_cases inside : i < nameBytes.len
  · rw [ite_eq_left inside] at h
    obtain ⟨byte, read, h⟩ := bindOk h
    obtain ⟨v', push, h⟩ := bindOk h
    obtain ⟨next, increment, h⟩ := bindOk h
    have lt : i.val < nameBytes.val.length := inside
    have atIndex : nameBytes.val[i.val] = byte := by
      simpa only [List.getElem?_eq_getElem lt, Option.some.injEq] using sliceIndex read
    rw [copyNameLoop nameBytes next v' out h, pushed push, incrementValue increment,
      List.drop_eq_getElem_cons lt, atIndex, List.append_assoc]
    rfl
  · rw [ite_eq_right inside] at h
    rw [← Result.ok_injective h, List.drop_eq_nil_of_le (Nat.le_of_not_lt inside), List.append_nil]
termination_by nameBytes.val.length - i.val
decreasing_by
  change i.val < nameBytes.val.length at inside
  have := incrementValue increment
  omega

private theorem appendBinding {before after : check.values.Scope} {source : Usize}
    {targetName : Slice U8} (full : before.used.val = before.locals.val.length)
    (h : check.values.Scope.bind before source targetName = .ok after) :
    after.used.val = before.used.val + 1 ∧ after.environment = before.environment ∧
    ∃ slot, after.locals.val = before.locals.val ++ [slot] ∧
      slot.source = source ∧ slot.target.val = targetName.val := by
  unfold check.values.Scope.bind at h
  obtain ⟨copied, readCopy, h⟩ := bindOk h
  have copiedBytes : copied.val = targetName.val := by
    simpa [check.values.copy_name, alloc.vec.Vec.new] using
      copyNameLoop targetName 0#usize (alloc.vec.Vec.new U8) copied readCopy
  simp only at h
  rw [ite_eq_left (UScalar.eq_of_val_eq full : before.used = before.locals.len)] at h
  obtain ⟨slots, push, h⟩ := bindOk h
  obtain ⟨next, increment, h⟩ := bindOk h
  cases Result.ok_injective h
  exact ⟨incrementValue increment, rfl, ⟨source, copied⟩, pushed push, rfl, copiedBytes⟩

section Shadowing

variable {M Key : Type} (names : check.values.Names M Key) (model : M) (key : Key)

/-- The name comparison visits every older live slot and preserves the
equality pattern between source spellings on the retained side. -/
private theorem shadowingFrom (scope : check.values.Scope) (spelling targetName : Slice U8)
    (i j finish : Usize) (start : i.val ≤ j.val) (bound : j.val < scope.used.val)
    (h : check.values.same_shadowing_loop names model key scope spelling targetName i =
      .ok (finish, finish)) :
    ∃ prior priorSpelling, scope.locals.val[j.val]? = some prior ∧
      names.local_name model key prior.source = .ok (some priorSpelling) ∧
      (priorSpelling = spelling ↔ prior.target.val = targetName.val) := by
  have inside : i < scope.used := by change i.val < scope.used.val; omega
  rw [check.values.same_shadowing_loop.eq_def, ite_eq_left inside] at h
  obtain ⟨prior, readPrior, h⟩ := bindOk h
  obtain ⟨same, compare, h⟩ := bindOk h
  have sameTrue : same = true := by
    cases same with
    | true => rfl
    | false =>
      have stop : scope.used = finish ∧ i = finish := by simpa using h
      have eq : i = scope.used := stop.2.trans stop.1.symm
      simp [eq] at inside
  subst same
  rw [ite_eq_left rfl] at h
  by_cases here : i = j
  · subst j
    rw [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize] at readPrior
    have atSlot := sliceIndex readPrior
    unfold check.values.same_collision at compare
    obtain ⟨readName, sourceName, compare⟩ := bindOk compare
    cases readName with
    | none => simp at compare
    | some priorSpelling =>
      obtain ⟨sourceSame, sourceCompared, compare⟩ := bindOk compare
      obtain ⟨targetSame, targetCompared, compare⟩ := bindOk compare
      have eq : sourceSame = targetSame := by simpa using compare
      subst targetSame
      have targetEq : prior.target.deref = targetName ↔ prior.target.val = targetName.val := by
        constructor
        · intro sameSlice
          simpa only [alloc.vec.Vec.deref, Slice.from_val] using congrArg Slice.val sameSlice
        · intro sameBytes
          apply Slice.ext
          simpa only [alloc.vec.Vec.deref, Slice.from_val] using sameBytes
      unfold check.values.same_name at targetCompared
      exact ⟨prior, priorSpelling, atSlot, sourceName,
        (comparedBytes sourceCompared).symm.trans ((comparedBytes targetCompared).trans targetEq)⟩
  · obtain ⟨next, increment, h⟩ := bindOk h
    have advance := incrementValue increment
    have diff : i.val ≠ j.val := fun eq => here (UScalar.eq_of_val_eq eq)
    exact shadowingFrom scope spelling targetName next j finish (by omega) bound h
termination_by j.val - i.val

private theorem declareParameter {before after : check.values.Scope} {source : Usize}
    {targetName : Slice U8} (full : before.used.val = before.locals.val.length)
    (h : check.values.declare names model key before source targetName = .ok (true, after)) :
    after.used.val = before.used.val + 1 ∧ after.environment = before.environment ∧
    ∃ slot spelling,
      after.locals.val = before.locals.val ++ [slot] ∧ slot.source = source ∧
      slot.target.val = targetName.val ∧
      names.local_name model key source = .ok (some spelling) ∧
      ∀ j : Usize, j.val < before.used.val → ∃ prior priorSpelling,
        before.locals.val[j.val]? = some prior ∧
        names.local_name model key prior.source = .ok (some priorSpelling) ∧
        (priorSpelling = spelling ↔ prior.target.val = targetName.val) := by
  unfold check.values.declare at h
  obtain ⟨nameRead, readSpelling, h⟩ := bindOk h
  cases nameRead with
  | none => simp at h
  | some spelling =>
    obtain ⟨same, compare, h⟩ := bindOk h
    obtain ⟨rfl, h⟩ := checked (by simp) h
    obtain ⟨bound, bindOk', h⟩ := bindOk h
    have eq : bound = after := by simpa using h
    subst bound
    obtain ⟨used, env, slot, slots, sourceEq, targetEq⟩ := appendBinding full bindOk'
    unfold check.values.same_shadowing at compare
    obtain ⟨⟨last, stop⟩, scan, eq⟩ := bindOk compare
    have sameStop : stop = last := by simpa using eq
    subst stop
    exact ⟨used, env, slot, spelling, slots, sourceEq, targetEq, readSpelling,
      fun j hj => shadowingFrom names model key before spelling targetName 0#usize j last
        (by simp) hj scan⟩

end Shadowing

section

variable {A V M F C Entry Input Output Auth Route S E Ty Id Err SourceEntry EntryModel Key : Type}
variable (syntaxApi : check.functions.Syntax A F C Entry Input Output Auth Route S E)
variable (values : check.values.Values V F Ty S E)
variable (helpers : check.values.Helpers M S Id Err SourceEntry EntryModel Key)

private theorem parameterStep (a : A) (v : V) (model : M) (key : Key) (target : F)
    {i next : Usize} {before after : check.values.Scope}
    (old : ParametersInScope syntaxApi values helpers a v model key target before i)
    (h : check.values.parameter syntaxApi values helpers a v model key i target before =
      .ok (true, after))
    (increment : (i + 1#usize : Result Usize) = .ok next) :
    ParametersInScope syntaxApi values helpers a v model key target after next := by
  unfold check.values.parameter at h
  obtain ⟨_ | id, readSource, h⟩ := bindOk h
  · simp at h
  obtain ⟨_ | ⟨targetName, summary⟩, readTarget, h⟩ := bindOk h
  · simp at h
  obtain ⟨_ | sourceTy, readSourceTy, h⟩ := bindOk h
  · simp at h
  obtain ⟨_ | targetTy, readTargetTy, h⟩ := bindOk h
  · simp at h
  obtain ⟨same, matched, h⟩ := bindOk h
  obtain ⟨rfl, declaration⟩ := checked (by simp) h
  have full : before.used.val = before.locals.val.length := by rw [old.active, old.size]
  obtain ⟨used, env, slot, spelling, slots, slotId, slotName, sourceName, shadowing⟩ :=
    declareParameter helpers.NamesInst model key full declaration
  have advance := incrementValue increment
  have active : after.used = next := by
    apply UScalar.eq_of_val_eq
    rw [used, old.active, advance]
  have size : after.locals.val.length = next.val := by
    simp [slots, old.size, advance]
  have keep : ∀ j : Usize, j.val < i.val →
      after.locals.val[j.val]? = before.locals.val[j.val]? := by
    intro j hj
    rw [slots, List.getElem?_append_left (old.size ▸ hj)]
  refine ⟨active, size, env.trans old.environment, ?_⟩
  intro j bound
  by_cases current : j = i
  · subst j
    have atSlot : after.locals.val[i.val]? = some slot := by
      rw [slots, List.getElem?_append_right (by rw [old.size]), old.size, Nat.sub_self]
      rfl
    refine ⟨id, targetName, spelling, summary, sourceTy, targetTy, slot, readSource,
      readTarget, readSourceTy, readTargetTy, declared_type_sound values.TermsInst v
        sourceTy targetTy matched, sourceName, atSlot, slotId, slotName, ?_⟩
    intro j hj
    obtain ⟨prior, priorName, atPrior, readPrior, collision⟩ :=
      shadowing j (old.active.symm ▸ hj)
    exact ⟨prior, priorName, (keep j hj).trans atPrior, readPrior, collision⟩
  · have lt : j.val < i.val := by
      have dif : j.val ≠ i.val := fun eq => current (UScalar.eq_of_val_eq eq)
      omega
    obtain ⟨id, argName, spelling, summary, sourceTy, targetTy, slot, readSource,
      readTarget, readSourceTy, readTargetTy, matched, readName, atSlot, idEq,
      nameEq, collisions⟩ := old.parameter j lt
    refine ⟨id, argName, spelling, summary, sourceTy, targetTy, slot, readSource,
      readTarget, readSourceTy, readTargetTy, matched, readName,
      (keep j lt).trans atSlot, idEq, nameEq, ?_⟩
    intro k hk
    obtain ⟨prior, spelling, atPrior, readPrior, collision⟩ := collisions k hk
    exact ⟨prior, spelling, (keep k (Nat.lt_trans hk lt)).trans atPrior,
      readPrior, collision⟩

/-- The signature scan reaches its declared parameter count only through
successful checks at successive positions. -/
private theorem parametersFrom (a : A) (v : V) (model : M) (key : Key) (target : F)
    (arity i : Usize) (before after : check.values.Scope)
    (old : ParametersInScope syntaxApi values helpers a v model key target before i)
    (h : check.values.signature_loop syntaxApi values helpers a v model key target
      before arity i = .ok (after, arity)) :
    ParametersInScope syntaxApi values helpers a v model key target after arity := by
  rw [check.values.signature_loop.eq_def] at h
  by_cases inside : i < arity
  · rw [ite_eq_left inside] at h
    obtain ⟨⟨same, updated⟩, step, h⟩ := bindOk h
    have pass : same = true := by
      cases same with
      | true => rfl
      | false =>
        have iEq : i = arity := (Prod.mk.inj (Result.ok_injective h)).2
        simp [iEq] at inside
    subst same
    simp at h
    obtain ⟨next, increment, h⟩ := bindOk h
    exact parametersFrom a v model key target arity next updated after
      (parameterStep syntaxApi values helpers a v model key target old step increment) h
  · rw [ite_eq_right inside] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact old
termination_by arity.val - i.val
decreasing_by
  change i.val < arity.val at inside
  have := incrementValue increment
  omega

private theorem signatureVerified (a : A) (v : V) (model : M) (key : Key) (target : F)
    (params returns : Usize) {empty scope : check.values.Scope}
    (fresh : check.values.Scope.new = .ok empty)
    (h : check.values.signature syntaxApi values helpers a v model key (params, returns)
      target empty = .ok (true, scope)) :
    ParametersInScope syntaxApi values helpers a v model key target scope params ∧
    ReturnsMatch values helpers v model key target returns := by
  unfold check.values.signature at h
  obtain ⟨⟨checkedScope, stop⟩, scan, h⟩ := bindOk h
  simp only at h
  by_cases stopAtArity : stop = params
  swap
  · have diff : stop.val ≠ params.val := fun eq => stopAtArity (UScalar.eq_of_val_eq eq)
    simp [diff] at h
  subst stop
  simp at h
  have initial : ParametersInScope syntaxApi values helpers a v model key target empty 0#usize := by
    have emptyEq := Result.ok_injective fresh
    rw [← emptyEq]
    exact ⟨rfl, rfl, rfl, fun _ i => (Nat.not_lt_zero _ i).elim⟩
  have parameters := parametersFrom syntaxApi values helpers a v model key target params 0#usize
    empty checkedScope initial scan
  suffices checkReturns : checkedScope = scope ∧ ReturnsMatch values helpers v model key target returns by
    exact ⟨checkReturns.1 ▸ parameters, checkReturns.2⟩
  split at h
  · rename_i noReturns
    obtain ⟨resultType, readResult, h⟩ := bindOk h
    cases resultType with
    | some ty => simp at h
    | none =>
      simp at h
      obtain ⟨returnType, readTarget, h⟩ := bindOk h
      cases returnType with
      | some ty => simp at h
      | none => exact ⟨(Prod.mk.inj (Result.ok_injective h)).2,
          .inl ⟨noReturns, readResult, readTarget⟩⟩
  · rename_i oneReturn
    obtain ⟨resultType, readResult, h⟩ := bindOk h
    cases resultType with
    | none => simp at h
    | some sourceTy =>
      obtain ⟨returnType, readTarget, h⟩ := bindOk h
      cases returnType with
      | none => simp at h
      | some targetTy =>
        obtain ⟨same, matched, h⟩ := bindOk h
        obtain ⟨rfl, h⟩ := checked (by simp) h
        obtain ⟨extra, extraRead, h⟩ := bindOk h
        cases extra with
        | some ty => simp at h
        | none =>
          exact ⟨(Prod.mk.inj (Result.ok_injective h)).2, .inr ⟨oneReturn, sourceTy, targetTy,
            readResult, readTarget, declared_type_sound values.TermsInst v sourceTy targetTy
              matched, extraRead⟩⟩
  · simp at h

private theorem helperVerified (a : A) (v : V) (model : M) (id : Id)
    (functions : Slice F) (index : Usize) (target : F)
    (position : functions.val[index.val]? = some target)
    (h : check.values.helper syntaxApi values helpers a v model id target index = .ok (.Ok ())) :
    ∃ source key scope, HelperVerified syntaxApi values helpers a v model id functions index
      source target key scope := by
  unfold check.values.helper at h
  obtain ⟨declaration, readDeclaration, h⟩ := bindOk h
  cases declaration <;> try (solve | simp at h)
  rename_i source
  obtain ⟨callable, readKey, h⟩ := bindOk h
  cases callable <;> try (solve | simp at h)
  rename_i key
  obtain ⟨empty, fresh, h⟩ := bindOk h
  obtain ⟨targetName, readName, h⟩ := bindOk h
  obtain ⟨mismatch, compareName, h⟩ := bindOk h
  cases mismatch <;> try (solve | simp at h)
  simp only [Bool.false_eq_true, ite_false] at h
  obtain ⟨count, readCount, h⟩ := bindOk h
  by_cases arityEq : source.params = count
  swap
  · rw [ite_eq_left (show (source.params != count) = true by simpa using arityEq)] at h
    simp at h
  subst count
  simp at h
  obtain ⟨⟨signatureOk, scope⟩, signature, h⟩ := bindOk h
  obtain ⟨rfl, h⟩ := checked (by simp) h
  obtain ⟨body, readBody, h⟩ := bindOk h
  obtain ⟨⟨bodyOk, after⟩, block, h⟩ := bindOk h
  have blockPassed : bodyOk = true := by cases bodyOk <;> simp_all
  obtain ⟨params, returns⟩ := signatureVerified syntaxApi values helpers a v model key target
    source.params source.returns fresh signature
  exact ⟨source, key, scope, {
    declaration := readDeclaration
    position := position
    callable := readKey
    targetName := (nameMatched compareName).symm ▸ readName
    arity := readCount
    parameters := params
    returns := returns
    body := ⟨body, after, readBody, blockPassed ▸ block,
      (Preservation.sound syntaxApi values helpers.NamesInst a v model key).block
        (blockPassed ▸ block)⟩
  }⟩

private theorem coverRange (stop : Nat) (accepted covered : Usize → Prop)
    (step : ∀ i : Usize, i.val < stop → accepted i →
      covered i ∧ ∃ next : Usize, next.val = i.val + 1 ∧ accepted next)
    (i k : Usize) (start : i.val ≤ k.val) (bound : k.val < stop)
    (success : accepted i) : covered k := by
  by_cases here : i = k
  · subst k
    exact (step i bound success).1
  · have diff : i.val ≠ k.val := fun eq => here (UScalar.eq_of_val_eq eq)
    obtain ⟨_, next, advance, rest⟩ := step i (by omega) success
    exact coverRange stop accepted covered step next k (by omega) bound rest
termination_by k.val - i.val

/-- Successful actor validation checks the entire authored helper prefix
of the contract supplied by the reader. -/
theorem actor_sound (a : A) (v : V) (model : M) (id : Id) (contract : C)
    (h : check.values.actor syntaxApi values helpers a v model id contract = .ok (.Ok ())) :
    ActorVerified syntaxApi values helpers a v model id contract := by
  unfold check.values.actor at h
  obtain ⟨count, readCount, h⟩ := bindOk h
  cases count <;> try (solve | simp at h)
  rename_i count
  obtain ⟨functions, readFunctions, h⟩ := bindOk h
  by_cases short : functions.len < count
  · simp [short] at h
  rw [ite_eq_right short] at h
  have enough : count.val ≤ functions.val.length := Nat.le_of_not_lt short
  refine ⟨count, functions, readCount, readFunctions, enough, ?_⟩
  intro k bound
  apply coverRange count.val
    (fun i => check.values.actor_loop syntaxApi values helpers a v model id count functions i =
      .ok (.Ok ())) _ ?_ 0#usize k (by simp) bound h
  intro i hi h
  rw [check.values.actor_loop.eq_def, ite_eq_left (show i < count from hi)] at h
  obtain ⟨target, indexed, h⟩ := bindOk h
  obtain ⟨result, helperAccepted, h⟩ := bindOk h
  cases result <;> try (solve | simp at h)
  rename_i success
  cases success
  obtain ⟨next, increment, rest⟩ := bindOk h
  obtain ⟨source, key, scope, verified⟩ :=
    helperVerified syntaxApi values helpers a v model id functions i target
      (sliceIndex indexed) helperAccepted
  exact ⟨⟨source, target, key, scope, verified⟩, next, incrementValue increment, rest⟩

/-- Success of the extracted compiler gate establishes signature fidelity
and full-body checker acceptance for every authored helper in every actor. -/
theorem sound : Sound := by
  intro A V M F C Entry Input Output Auth Route S E Ty Id Err SourceEntry EntryModel Key
    Compiled syntaxApi values helpers contracts a v model compiled h
  have loop : check.values.check_loop syntaxApi values helpers contracts a v model compiled
      0#usize = .ok (.Ok ()) := h
  have entry := loop
  rw [check.values.check_loop.eq_def] at entry
  obtain ⟨app, readApp, _⟩ := bindOk entry
  refine ⟨app, readApp, ?_⟩
  intro k bound
  apply coverRange app.actor_count.val
    (fun i => check.values.check_loop syntaxApi values helpers contracts a v model compiled i =
      .ok (.Ok ())) _ ?_ 0#usize k (by simp) bound loop
  intro i hi h
  rw [check.values.check_loop.eq_def, readApp, bind_ok,
    ite_eq_left (show i < app.actor_count from hi)] at h
  obtain ⟨selection, readActor, h⟩ := bindOk h
  cases selection <;> try (solve | simp at h)
  rename_i selection
  obtain ⟨id, label⟩ := selection
  obtain ⟨contract, readContract, h⟩ := bindOk h
  cases contract <;> try (solve | simp at h)
  rename_i retained
  obtain ⟨result, actorAccepted, h⟩ := bindOk h
  cases result <;> try (solve | simp at h)
  rename_i success
  cases success
  obtain ⟨next, increment, rest⟩ := bindOk h
  exact ⟨⟨id, label, retained, readActor, readContract,
      actor_sound syntaxApi values helpers a v model id retained actorAccepted⟩,
    next, incrementValue increment, rest⟩

end

end ValueGate
