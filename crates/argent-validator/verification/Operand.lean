import OperandSpec
import ReaderProof
import ReaderBind

open Aeneas Aeneas.Std Validator ReaderProof

namespace Operand

private theorem incrementValue {i j : Usize} (h : (i + 1#usize : Result Usize) = .ok j) :
    j.val = i.val + 1 := by
  have arithmetic := UScalar.add_equiv i (1#usize)
  rw [h] at arithmetic
  exact arithmetic.2.1

private theorem pushed {α : Type*} {v out : alloc.vec.Vec α} {x : α}
    (h : v.push x = .ok out) : out.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  simp only at h
  split at h
  · simpa [List.concat_eq_append] using
      (congrArg alloc.vec.Vec.val (Result.ok_injective h).symm)
  · simp at h

private theorem copyNameLoop (spelling : Slice U8) (i : Usize) (v out : alloc.vec.Vec U8)
    (h : check.values.copy_name_loop spelling v i = .ok out) :
    out.val = v.val ++ spelling.val.drop i.val := by
  rw [check.values.copy_name_loop.eq_def] at h
  by_cases inside : i < spelling.len
  · rw [ite_eq_left inside] at h
    obtain ⟨byte, read, h⟩ := bindOk h
    obtain ⟨v', push, h⟩ := bindOk h
    obtain ⟨next, increment, h⟩ := bindOk h
    have advance := incrementValue increment
    have lt : i.val < spelling.val.length := inside
    have atIndex : spelling.val[i.val] = byte := by
      simpa only [List.getElem?_eq_getElem lt, Option.some.injEq] using sliceIndex read
    rw [copyNameLoop spelling next v' out h, pushed push, advance,
      List.drop_eq_getElem_cons lt, atIndex, List.append_assoc]
    rfl
  · rw [ite_eq_right inside] at h
    rw [← Result.ok_injective h, List.drop_eq_nil_of_le (Nat.le_of_not_lt inside), List.append_nil]
termination_by spelling.val.length - i.val
decreasing_by
  change i.val < spelling.val.length at inside
  omega

private theorem vectorIndex {α : Type*} {v : alloc.vec.Vec α} {i : Usize} {x : α} :
    v.index_usize i = .ok x ↔ v.val[i.val]? = some x := by
  unfold alloc.vec.Vec.index_usize
  change (match v.val[i.val]? with
    | none => Result.fail .arrayOutOfBounds
    | some value => .ok value) = .ok x ↔ _
  cases v.val[i.val]? <;> simp

private theorem installed (before after : check.values.Scope) (id : Usize) (spelling : Slice U8)
    (h : check.values.Scope.bind before id spelling = .ok after) :
    InstallsLocal before after id spelling := by
  unfold check.values.Scope.bind at h
  obtain ⟨copied, copy, h⟩ := bindOk h
  have sameBytes : copied.val = spelling.val := by
    simpa [check.values.copy_name, alloc.vec.Vec.new] using
      copyNameLoop spelling 0#usize (alloc.vec.Vec.new U8) copied copy
  obtain ⟨locals, placed, h⟩ := bindOk h
  obtain ⟨used, increment, h⟩ := bindOk h
  have shape : after = { before with locals := locals, used := used } :=
    (Result.ok_injective h).symm
  let slot : check.values.Local := ⟨id, copied⟩
  suffices layout : (∀ i < before.used.val, locals.val[i]? = before.locals.val[i]?) ∧
      locals.val[before.used.val]? = some slot by
    rw [shape]
    exact ⟨incrementValue increment, rfl, layout.1, slot, layout.2, rfl, sameBytes⟩
  by_cases appended : before.used = before.locals.len
  · rw [ite_eq_left appended] at placed
    have offset : before.used.val = before.locals.val.length := congrArg UScalar.val appended
    rw [pushed placed, offset]
    exact ⟨fun i lt => List.getElem?_append_left lt,
      by rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl⟩
  · rw [ite_eq_right appended] at placed
    obtain ⟨⟨old, set⟩, indexed, placed⟩ := bindOk placed
    rw [alloc.vec.Vec.index_mut_slice_index] at indexed
    have read := indexed
    unfold alloc.vec.Vec.index_mut_usize at read
    obtain ⟨previous, read, _⟩ := bindOk read
    have inside := List.getElem?_eq_some_iff.mp (vectorIndex.mp read)
    obtain ⟨inBounds, _⟩ := inside
    have spec := alloc.vec.Vec.index_mut_usize_spec before.locals before.used inBounds
    rw [indexed, WP.spec_ok] at spec
    have update : locals = before.locals.set before.used slot :=
      (Result.ok_injective placed).symm.trans (congrFun spec.2 slot)
    rw [update, alloc.vec.Vec.set_val_eq]
    refine ⟨fun i lt => ?_, ?_⟩
    · simp [Nat.ne_of_gt lt]
    · simp [inBounds]

/-- Looking up the newly installed spelling selects the source identity in
the newest live slot, even if an older slot uses the same spelling. -/
theorem InstallsLocal.resolves {before after : check.values.Scope} {id : Usize}
    {spelling : Slice U8} (installed : InstallsLocal before after id spelling) :
    check.values.local after spelling = .ok (some id) := by
  obtain ⟨used, _, _, slot, atIndex, identity, sameBytes⟩ := installed
  have enough : (1#usize : Usize) ≤ after.used := by
    change 1 ≤ after.used.val
    omega
  obtain ⟨latest, subtracted, pos, _⟩ := specReturn (Usize.sub_spec enough)
  have latestVal : latest.val = before.used.val := by
    change latest.val = after.used.val - 1 at pos
    omega
  have read : after.locals.index_usize latest = .ok slot :=
    vectorIndex.mpr (latestVal ▸ atIndex)
  have sameName : slot.target.deref = spelling := by
    apply Slice.ext
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using sameBytes
  have eqBytes : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 spelling spelling =
      .ok true := by
    have spec := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8
      spelling spelling (fun _ _ => by simp [WP.spec_ok])
    obtain ⟨same, compared, equality⟩ := specReturn spec
    rw [equality.mpr rfl] at compared
    exact compared
  have nonzero : after.used.val ≠ 0 := by omega
  have checked : check.values.same_name slot.target.deref spelling = .ok true := by
    simpa only [check.values.same_name, sameName] using eqBytes
  unfold check.values.local
  rw [check.values.local_loop.eq_def]
  simp only [bne_iff_ne, core.option.Option.is_none]
  rw [subtracted, bind_ok, alloc.vec.Vec.index_slice_index, read, bind_ok, checked, bind_ok]
  rw [check.values.local_loop.eq_def]
  by_cases empty : latest = 0#usize <;> simp [empty, identity, core.option.Option.is_none, nonzero]

private theorem binderNames {M Key : Type*} (names : check.values.Names M Key)
    (model : M) (key : Key) (before after : check.values.Scope)
    (left right : check.values.Binder) (binding : check.values.Binding)
    (resolved : names.binding model key left.site .Binder = .ok binding)
    (accepted : check.values.statements.binder_name names model key before binding
      left.name right.name = .ok (true, after)) :
    BinderNames names model key before after left right := by
  unfold check.values.statements.binder_name at accepted
  cases binding <;> try (solve | simp at accepted)
  case Local id =>
    unfold check.values.declare at accepted
    obtain ⟨spelling, read, accepted⟩ := bindOk accepted
    cases spelling with
    | none => simp at accepted
    | some spelling =>
      obtain ⟨ok, checked, accepted⟩ := bindOk accepted
      cases ok
      · simp at accepted
      · obtain ⟨output, installed, accepted⟩ := bindOk accepted
        simp only [Result.ok.injEq, Prod.mk.injEq, true_and] at accepted
        exact .inl ⟨id, spelling, resolved, read, checked,
          Operand.installed before after id right.name (accepted ▸ installed)⟩
  case Entry entryName =>
    obtain ⟨ok, comparedLeft, accepted⟩ := bindOk accepted
    cases ok
    · simp at accepted
    · obtain ⟨ok, comparedRight, accepted⟩ := bindOk accepted
      simp only [Result.ok.injEq, Prod.mk.injEq] at accepted
      obtain ⟨rfl, rfl⟩ := accepted
      have sameLeft := byteEq entryName left.name comparedLeft
      have sameRight := byteEq entryName right.name comparedRight
      exact .inr ⟨sameLeft ▸ resolved, sameLeft.symm.trans sameRight, rfl⟩

private theorem fullVec {α : Type*} (vec : alloc.vec.Vec α) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice α) vec () =
      .ok vec.deref := by
  simp [alloc.vec.Vec.index, alloc.vec.Vec.deref]
  apply Slice.ext
  simp [alloc.vec.Vec.val]

/-- Separate the width-sensitive literal case from the ordinary term check. -/
theorem argument_sound {V Ty S E M Key : Type*}
    (terms : check.values.Terms V Ty S E) (reader : V)
    (names : check.values.Names M Key) (model : M) (key : Key)
    (scope : check.values.Scope) (authored retained : E) (width : Option Usize)
    (h : check.values.dispatch.argument terms names reader model key scope authored retained
      width = .ok true) :
    AnswerMatches terms reader names model key scope authored retained width := by
  rw [check.values.dispatch.argument.eq_def] at h
  cases width with
  | none => exact .inl ⟨.inl rfl, h⟩
  | some width =>
    obtain ⟨head, read, h⟩ := bindOk h
    cases kind : head.kind <;> rw [kind, bind_ok] at h <;>
      try (solve | exact .inl ⟨.inr ⟨head, read, by rw [kind]; exact check.terms.Kind.noConfusion⟩, h⟩)
    case String =>
      rw [ite_eq_left (show true = true from rfl)] at h
      obtain ⟨view, literal, h⟩ := bindOk h
      cases view with
      | none => simp at h
      | some bytes =>
        dsimp only at h
        by_cases size : head.name.len = width
        · rw [ite_eq_left size, fullVec, bind_ok] at h
          have same := byteEq head.name bytes.deref h
          refine .inr ⟨width, head, bytes, rfl, read, kind,
            congrArg UScalar.val size, literal, ?_⟩
          simpa only [alloc.vec.Vec.deref, Slice.from_val] using
            (congrArg Slice.val same : head.name.val = bytes.deref.val)
        · rw [ite_eq_right size] at h
          simp at h

section Body

variable {A V T B C Q M : Type*} {TransitionTy CodecField : Type*}
variable {Func Contract Entry Input Output Auth Route : Type*}
variable {CodecContract CodecEntry CodecInput CodecOutput CodecAuth CodecRoute : Type*}
variable {S E ValueFunc ValueTy Authored SourceRoute Key : Type*}
variable (transition : check.transition.Syntax T TransitionTy S E)
variable (binding : check.bind.Syntax B S E)
variable (codec : check.codec.Syntax C CodecField Func CodecContract CodecEntry CodecInput
  CodecOutput CodecAuth CodecRoute S E)
variable (functions : check.functions.Syntax A Func Contract Entry Input Output Auth Route S E)
variable (values : check.values.Values V ValueFunc ValueTy S E)
variable (sourceReader : check.body.Source Q S E Authored SourceRoute)
variable (names : check.values.Names M Key)
variable (readers : check.body.Readers A V T B C Q) (model : M) (key : Key)

local notation "bindAt" => check.body.Readers.binding_at transition binding codec functions values
  sourceReader names readers model key

/-- A successful binding step validates the guard sequence and compares the
operands returned by that very sequence, before making the binder visible. -/
theorem bindingAt_sound (before after : check.values.Scope)
    (source : S) (target : Slice S) (at₀ next : Usize)
    (h : bindAt before source target at₀ = .ok (some next, after)) :
    BindingOperands values readers.values names model key
      (ReaderBind.Accepted readers.bindings binding source target at₀)
      source target at₀ next before after := by
  unfold check.body.Readers.binding_at at h
  obtain ⟨view, guards, h⟩ := bindOk h
  cases view with
  | none => simp at h
  | some checked =>
    obtain ⟨modifier, sourceModifier, h⟩ := bindOk h
    cases modifier <;> try (solve | simp [core.option.Option.is_some] at h)
    simp only [core.option.Option.is_some] at h
    obtain ⟨retained, targetRead, h⟩ := bindOk h
    obtain ⟨modifier, targetModifier, h⟩ := bindOk h
    cases modifier <;> try (solve | simp at h)
    obtain ⟨ok, indexCompared, h⟩ := bindOk h
    cases ok <;> simp only [Bool.false_eq_true, ite_false, ite_true, Result.ok.injEq,
      Prod.mk.injEq, reduceCtorEq, false_and] at h
    have finish
        (hashCompared : ∀ l r, checked.hash = some (l, r) →
          check.values.term.equivalent values.TermsInst names readers.values model key before
            l r = .ok true)
        (tail : (do
          let sourceBinder ← values.binder readers.values source 0#usize
          match sourceBinder with
          | none => .ok (none, before)
          | some left =>
            let targetBinder ← values.binder readers.values retained 0#usize
            match targetBinder with
            | none => .ok (none, before)
            | some right =>
              let resolved ← names.binding model key left.site .Binder
              let (valid, resultingScope) ← check.values.statements.binder_name names model key
                before resolved left.name right.name
              if valid then .ok (some checked.next, resultingScope)
              else .ok (none, resultingScope)) = .ok (some next, after)) :
        BindingOperands values readers.values names model key
          (ReaderBind.Accepted readers.bindings binding source target at₀)
          source target at₀ next before after := by
      obtain ⟨sourceView, sourceBinder, tail⟩ := bindOk tail
      cases sourceView with
      | none => simp at tail
      | some left =>
        obtain ⟨targetView, targetBinder, tail⟩ := bindOk tail
        cases targetView with
        | none => simp at tail
        | some right =>
          obtain ⟨resolved, resolution, tail⟩ := bindOk tail
          obtain ⟨⟨ok, output⟩, binderCompared, tail⟩ := bindOk tail
          cases ok <;> simp only [Bool.false_eq_true, ite_false, ite_true, Result.ok.injEq,
            Prod.mk.injEq, Option.some.injEq, reduceCtorEq, false_and] at tail
          obtain ⟨nextEq, rfl⟩ := tail
          exact ⟨checked, ReaderBind.accepted readers.bindings binding source target at₀ checked guards,
            nextEq, indexCompared, hashCompared,
            retained, left, right, sliceIndex targetRead, sourceModifier, targetModifier,
            sourceBinder, targetBinder,
            binderNames names model key before output left right resolved resolution binderCompared⟩
    cases hash : checked.hash with
    | none =>
      rw [hash] at h
      exact finish (by simp [hash]) h
    | some pair =>
      obtain ⟨left, right⟩ := pair
      rw [hash] at h
      obtain ⟨ok, compared, h⟩ := bindOk h
      cases ok <;> simp only [Bool.false_eq_true, ite_false, ite_true, Result.ok.injEq,
        Prod.mk.injEq, reduceCtorEq, false_and] at h
      refine finish (fun l r same => ?_) h
      rw [hash] at same
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj same)
      exact compared

local notation "serveAt" => check.body.Readers.serve transition binding codec functions values
  sourceReader names readers model key

local notation "silSequence" => check.body.Readers.sil_sequence transition binding codec functions
  values sourceReader names readers model key

theorem serve_sound (before after : check.values.Scope) (source : Authored) (position : Usize)
    (lambdaBody : Slice S) (answer : E) (target : S) (entrypoint : Func)
    (h : serveAt before source position lambdaBody answer target entrypoint = .ok (true, after)) :
    ServeResult transition binding codec functions values sourceReader names readers model key
      before after source position lambdaBody answer target entrypoint := by
  unfold check.body.Readers.serve at h
  obtain ⟨view, sourceRead, h⟩ := bindOk h
  cases view <;> try (solve | simp at h)
  rename_i method
  obtain ⟨view, paramRead, h⟩ := bindOk h
  cases view <;> try (solve | simp at h)
  rename_i param
  obtain ⟨bus, ty⟩ := param
  cases ty <;> try (solve | simp at h)
  obtain ⟨view, siteRead, h⟩ := bindOk h
  cases view <;> try (solve | simp at h)
  rename_i site
  obtain ⟨start, stop⟩ := site
  generalize siteEq : method.site = methodSite at h
  obtain ⟨expectedStart, expectedStop⟩ := methodSite
  obtain ⟨⟨returnedMethod, validSite⟩, siteChecked, h⟩ := bindOk h
  change Std.bind
    (if start = expectedStart then
      if stop = expectedStop then .ok true else .ok false
      else .ok false)
    (fun valid => .ok (method, valid)) = .ok (returnedMethod, validSite) at siteChecked
  by_cases hstart : start = expectedStart
  · by_cases hstop : stop = expectedStop
    · rw [ite_eq_left hstart, ite_eq_left hstop, bind_ok] at siteChecked
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective siteChecked)
      change (if true = true then _ else Result.ok (false, before)) = _ at h
      rw [ite_eq_left (show true = true from rfl)] at h
      have sameSite : method.site = (start, stop) := by rw [siteEq, hstart, hstop]
      obtain ⟨view, blockRead, h⟩ := bindOk h
      cases view <;> try (solve | simp at h)
      rename_i retained
      dsimp only at h
      obtain ⟨width, widthRead, h⟩ := bindOk h
      have sameWidth : width = resultWidth method.method.result := by
        cases result : method.method.result <;> simp [result, resultWidth] at widthRead ⊢ <;>
          exact widthRead.symm
      subst width
      obtain ⟨⟨valid, localScope⟩, prefixChecked, h⟩ := bindOk h
      change (if valid = true then _ else Result.ok (false, { localScope with used := before.used })) =
        _ at h
      cases valid <;> simp only [Bool.false_eq_true, ite_false, ite_true, Result.ok.injEq,
        Prod.mk.injEq, false_and] at h
      obtain ⟨compared, resultChecked, h⟩ := bindOk h
      obtain ⟨rfl, scopeEq⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨method, bus, retained, localScope, sourceRead, paramRead, sameSite ▸ siteRead,
        blockRead, prefixChecked, argument_sound _ _ _ _ _ _ _ _ _ resultChecked, scopeEq.symm⟩
    · rw [ite_eq_left hstart, ite_eq_right hstop, bind_ok] at siteChecked
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective siteChecked)
      simp at h
  · rw [ite_eq_right hstart, bind_ok] at siteChecked
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective siteChecked)
    simp at h

local notation "silAt" => check.body.Readers.sil_at transition binding codec functions values
  sourceReader names readers model key

local notation "unrestricted" => check.body.Readers.unrestricted transition binding codec functions
  values sourceReader readers

local notation "authoredAt" => check.body.Readers.authored_at transition binding codec functions
  values sourceReader names readers model key

local notation "binds" => check.bind.is_binding binding readers.bindings

local notation "bindingFacts" => fun before after statement target at₀ next =>
  BindingOperands values readers.values names model key
    (ReaderBind.Accepted readers.bindings binding statement target at₀)
    statement target at₀ next before after

/-- This is the dispatch step for bindings in both authored entries and
retained-Sil statement sequences, including a serve lambda's prefix. -/
theorem silAt_sound (before after : check.values.Scope) (statement : S)
    (target : Slice S) (at₀ next : Usize)
    (ordinary : unrestricted statement = .ok false)
    (bindRead : binds statement = .ok true)
    (accepted : silAt before statement target at₀ = .ok (some next, after)) :
    bindingFacts before after statement target at₀ next := by
  rw [check.body.Readers.sil_at.eq_def, ordinary, bind_ok, bindRead, bind_ok] at accepted
  exact bindingAt_sound transition binding codec functions values sourceReader names readers
    model key before after statement target at₀ next accepted

private theorem entryStep_sound (target : Slice S) (entrypoint : Func) (source : Authored)
    (before after : Cursor)
    (accepted : authoredAt before.scope before.selectors source before.position target before.offset
      (some entrypoint) = .ok (some after.offset, after.scope, after.selectors)) :
    EntryStep transition binding codec functions values sourceReader names readers model key
      target entrypoint source before after := by
  refine ⟨accepted, ?_, ?_⟩
  · intro statement read ordinary bindRead
    rw [check.body.Readers.authored_at.eq_def, read, bind_ok] at accepted
    obtain ⟨⟨result, scope⟩, silChecked, accepted⟩ := bindOk accepted
    have same := Result.ok_injective accepted
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, rfl, _⟩ := same
    exact silAt_sound transition binding codec functions values sourceReader names readers
      model key before.scope after.scope statement target before.offset after.offset
      ordinary bindRead silChecked
  · intro lambdaBody answer read
    rw [check.body.Readers.authored_at.eq_def, read, bind_ok] at accepted
    change (if before.offset ≥ target.len then Result.ok (none, before.scope, before.selectors)
      else _) = _ at accepted
    by_cases bound : before.offset ≥ target.len
    · rw [ite_eq_left bound] at accepted
      simp at accepted
    rw [ite_eq_right bound] at accepted
    obtain ⟨retained, targetRead, accepted⟩ := bindOk accepted
    obtain ⟨⟨matched, scope⟩, checked, accepted⟩ := bindOk accepted
    change (if matched = true then _ else Result.ok (none, scope, before.selectors)) = _
      at accepted
    cases matched <;> simp only [Bool.false_eq_true, ite_false, ite_true, Result.ok.injEq,
      Prod.mk.injEq, reduceCtorEq, false_and] at accepted
    obtain ⟨next, increment, accepted⟩ := bindOk accepted
    have same := Result.ok_injective accepted
    simp only [Prod.mk.injEq, Option.some.injEq] at same
    obtain ⟨rfl, rfl, _⟩ := same
    exact ⟨retained, sliceIndex targetRead, incrementValue increment,
      serve_sound transition binding codec functions values sourceReader names readers model key
        before.scope after.scope source before.position lambdaBody answer retained entrypoint checked⟩

local notation "entryStep" => EntryStep transition binding codec functions values sourceReader names
  readers model key

local notation "bodyLoop" => check.body.Readers.authored_block_loop transition binding codec
  functions values sourceReader names readers model key

private theorem stepsOfLoop (source : Slice Authored) (target : Slice S) (entrypoint : Func)
    (before after : Cursor)
    (sourceEnd : after.position = source.len) (targetEnd : after.offset = target.len)
    (h : bodyLoop before.scope before.selectors source target (some entrypoint)
      before.position before.offset = .ok (after.scope, after.selectors, after.position, after.offset)) :
    BodySteps source.val target.val.length (entryStep target entrypoint) before after := by
  rw [check.body.Readers.authored_block_loop.eq_def] at h
  by_cases more : before.position < source.len
  · rw [ite_eq_left more] at h
    obtain ⟨statement, read, h⟩ := bindOk h
    obtain ⟨⟨view, scope, selectors⟩, checked, h⟩ := bindOk h
    cases view with
    | none =>
      have same := Result.ok_injective h
      have stopped := congrArg (fun (state : check.values.Scope × check.body.Selectors × Usize × Usize) =>
        state.2.2.1) same
      exact False.elim (Nat.ne_of_lt more (congrArg UScalar.val (stopped.trans sourceEnd)))
    | some next =>
      obtain ⟨position, increment, h⟩ := bindOk h
      have advance := incrementValue increment
      let middle : Cursor := ⟨position, next, scope, selectors⟩
      exact .more (sliceIndex read) advance
        (entryStep_sound transition binding codec functions values sourceReader names readers model key
          target entrypoint statement before middle checked)
        (stepsOfLoop source target entrypoint middle after sourceEnd targetEnd h)
  · rw [ite_eq_right more] at h
    cases before
    cases after
    have same := Result.ok_injective h
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, rfl, rfl, rfl⟩ := same
    exact .done (congrArg UScalar.val sourceEnd) (congrArg UScalar.val targetEnd)
termination_by source.val.length - before.position.val
decreasing_by
  change before.position.val < source.val.length at more
  omega

/-- Acceptance by the public entry-body check yields an ordered traversal of
the authored body and the exact retained suffix. Each top-level bind and serve
step carries its operand obligations at the scopes actually used by the checker. -/
theorem sound (initial output : check.values.Scope) (source : Slice Authored)
    (entrypoint : Func) (start : Usize)
    (accepted : check.body.check functions values transition binding codec names sourceReader
      readers model key initial source entrypoint start = .ok (true, output)) :
    ∃ body suffix selectors after,
      functions.astProgramInst.body readers.syntax entrypoint = .ok body ∧
      start.val ≤ body.val.length ∧ suffix.val = body.val.drop start.val ∧
      check.body.Selectors.new = .ok selectors ∧
      BodySteps source.val suffix.val.length (entryStep suffix entrypoint)
        ⟨0#usize, 0#usize, initial, selectors⟩ after ∧
      output = { after.scope with used := initial.used } := by
  unfold check.body.check at accepted
  obtain ⟨body, bodyRead, accepted⟩ := bindOk accepted
  by_cases bounded : start ≤ body.len
  · rw [ite_eq_right (show ¬ body.len < start from not_lt_of_ge bounded)] at accepted
    obtain ⟨selectors, created, accepted⟩ := bindOk accepted
    obtain ⟨suffix, suffixRead, accepted⟩ := bindOk accepted
    obtain ⟨⟨valid, scope, finalSelectors⟩, block, accepted⟩ := bindOk accepted
    obtain ⟨rfl, restored⟩ := Prod.mk.inj (Result.ok_injective accepted)
    have suffixSpec := core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
      ⟨start⟩ body bounded
    rw [Slice.index_SliceIndexRangeFromUsizeSliceInst] at suffixRead
    rw [suffixRead, WP.spec_ok] at suffixSpec
    rw [check.body.Readers.authored_block.eq_def] at block
    obtain ⟨⟨finalScope, selectorsOut, position, offset⟩, loop, block⟩ := bindOk block
    change (if position = source.len then
        Result.ok (decide (offset = suffix.len), finalScope, selectorsOut)
      else Result.ok (false, finalScope, selectorsOut)) = _ at block
    by_cases done : position = source.len
    · rw [ite_eq_left done] at block
      have same := Result.ok_injective block
      simp only [Prod.mk.injEq] at same
      obtain ⟨exactEnd, rfl, rfl⟩ := same
      have targetEnd : offset = suffix.len := of_decide_eq_true exactEnd
      let last : Cursor := ⟨position, offset, finalScope, selectorsOut⟩
      exact ⟨body, suffix, selectors, last, bodyRead, bounded, suffixSpec.1, created,
        stepsOfLoop transition binding codec functions values sourceReader names readers model key
          source suffix entrypoint ⟨0#usize, 0#usize, initial, selectors⟩ last done targetEnd loop,
        restored.symm⟩
    · rw [ite_eq_right done] at block
      simp at block
  · rw [ite_eq_left (show body.len < start from lt_of_not_ge bounded)] at accepted
    simp at accepted

end Body
end Operand
