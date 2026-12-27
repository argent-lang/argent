import BodyRouteSpec
import ReaderProof

open Aeneas Aeneas.Std Aeneas.Std.WP Validator ReaderProof
open Validator.check.body (Selectors)
open Validator.check.values (Scope)

namespace BodyRoute

private theorem increment {i next : Usize} (h : (i + 1#usize : Result Usize) = .ok next) :
    next.val = i.val + 1 := by
  have arithmetic := UScalar.add_equiv i (1#usize)
  rw [h] at arithmetic
  simpa using arithmetic.2.1

private theorem containsFrom (selectors : Selectors) (id i limit stop : Usize)
    (h : check.body.Selectors.contains_loop selectors id i = .ok (limit, stop)) :
    limit = selectors.used ∧
      (stop < limit ↔ ∃ j, i.val ≤ j ∧ j < selectors.used.val ∧
        selectors.ids.val[j]? = some id) := by
  rw [check.body.Selectors.contains_loop.eq_1] at h
  split at h
  · rename_i live
    obtain ⟨value, read, h⟩ := bindOk h
    rw [alloc.vec.Vec.index_slice_index] at read
    have indexed : selectors.ids.val[i.val]? = some value :=
      sliceIndex (s := selectors.ids.slice) (i := i) read
    split at h
    · rename_i different
      obtain ⟨next, added, h⟩ := bindOk h
      have advanced := increment added
      have ⟨endEq, found⟩ := containsFrom selectors id next limit stop h
      refine ⟨endEq, found.trans ?_⟩
      constructor
      · rintro ⟨j, lower, beforeEnd, atId⟩
        exact ⟨j, by omega, beforeEnd, atId⟩
      · rintro ⟨j, lower, beforeEnd, atId⟩
        have distinct : j ≠ i.val := by
          rintro rfl
          simp_all
        exact ⟨j, by omega, beforeEnd, atId⟩
    · rename_i same
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have eq : value = id := UScalar.eq_of_val_eq (by simpa using same)
      exact ⟨rfl, ⟨fun _ => ⟨i.val, le_rfl, live, eq ▸ indexed⟩, fun _ => live⟩⟩
  · rename_i finished
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, ⟨fun bad => (finished bad).elim, by
      rintro ⟨j, lower, beforeEnd, _⟩
      exact (finished (show i < selectors.used from by scalar_tac)).elim⟩⟩
termination_by selectors.used.val - i.val
decreasing_by scalar_tac

private theorem containsSound {selectors : Selectors} {id : Usize} {visible : Bool}
    (accepted : check.body.Selectors.contains selectors id = .ok visible) :
    visible = true ↔ id ∈ visibleIds selectors := by
  unfold check.body.Selectors.contains at accepted
  obtain ⟨⟨limit, stop⟩, searched, h⟩ := bindOk accepted
  change Result.ok (decide (stop < limit)) = _ at h
  simp only [Result.ok.injEq] at h
  rw [← h, decide_eq_true_eq, (containsFrom selectors id _ _ _ searched).2]
  constructor
  · rintro ⟨j, _, live, found⟩
    apply List.mem_of_getElem? (i := j)
    simpa [visibleIds, List.getElem?_take, live] using found
  · intro member
    obtain ⟨j, valid, found⟩ := List.mem_iff_getElem.mp member
    have live : j < selectors.used.val := by
      simp only [visibleIds, List.length_take] at valid
      omega
    have indexed : (visibleIds selectors)[j]? = some id := by
      rw [List.getElem?_eq_getElem valid, found]
    exact ⟨j, by simp, live, by simpa [visibleIds, List.getElem?_take, live] using indexed⟩

private theorem insertSound {selectors after : Selectors} {id : Usize}
    (accepted : check.body.Selectors.insert selectors id = .ok after) :
    visibleIds after = visibleIds selectors ++ [id] := by
  unfold check.body.Selectors.insert at accepted
  obtain ⟨ids, stored, h⟩ := bindOk accepted
  obtain ⟨used, added, h⟩ := bindOk h
  have advanced := increment added
  simp only [Result.ok.injEq] at h
  subst after
  change ids.val.take used.val = selectors.ids.val.take selectors.used.val ++ [id]
  rw [advanced]
  split at stored
  · rename_i full
    have sizeEq : selectors.used.val = selectors.ids.val.length := by
      simpa using congrArg UScalar.val full
    have room : selectors.ids.val.length < Usize.max := by
      scalar_tac
    have spec := alloc.vec.Vec.push_spec selectors.ids id room
    rw [stored, spec_ok] at spec
    rw [spec]
    simp [sizeEq, List.take_append]
  · rw [alloc.vec.Vec.index_mut_slice_index] at stored
    obtain ⟨⟨_, replace⟩, indexed, h⟩ := bindOk stored
    have room : selectors.used.val < selectors.ids.val.length := by
      unfold alloc.vec.Vec.index_mut_usize at indexed
      obtain ⟨value, read, _⟩ := bindOk indexed
      have seen : selectors.ids.val[selectors.used.val]? = some value :=
        sliceIndex (s := selectors.ids.slice) (i := selectors.used) read
      exact List.getElem?_eq_some_iff.mp seen |>.choose
    have spec := alloc.vec.Vec.index_mut_usize_spec selectors.ids selectors.used room
    rw [indexed, spec_ok] at spec
    simp only [WP.uncurry'] at spec
    change Result.ok (replace id) = .ok ids at h
    simp only [Result.ok.injEq] at h
    rw [← h, spec.2]
    simp only [alloc.vec.Vec.set_val_eq]
    rw [List.take_add_one, List.take_set, List.set_eq_of_length_le (by simp)]
    simp [room]

private theorem readVisibility {selectors : Selectors} {selector selected : Option Usize}
    {visible : Bool}
    (h : (match (generalizing := false) selector with
      | none => Result.ok (none, false)
      | some id => do
        let known ← check.body.Selectors.contains selectors id
        Result.ok (selector, known)) = Result.ok (selected, visible)) :
    selected = selector ∧ (visible = true ↔ selectorVisible selectors selector) := by
  cases selector with
  | none => simpa [selectorVisible, eq_comm] using h
  | some id =>
    obtain ⟨known, searched, h⟩ := bindOk h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, by simpa [selectorVisible] using containsSound searched⟩

private theorem finishRoute {selector : Option Usize} {visible : Bool}
    {before after : Selectors} {cursor next : Usize}
    (known : visible = true ↔ selectorVisible before selector)
    (h : (match (generalizing := false) selector with
      | none => Result.ok (some cursor, before)
      | some id =>
        if visible then Result.ok (some cursor, before)
        else do
          let added ← check.body.Selectors.insert before id
          Result.ok (some cursor, added)) = Result.ok (some next, after)) :
    cursor = next ∧ SelectorsAdvance before after selector := by
  cases selector with
  | none => simpa [SelectorsAdvance, eq_comm] using h
  | some id =>
    have mem : visible = true ↔ id ∈ visibleIds before := by
      simpa [selectorVisible] using known
    cases visible with
    | false =>
      have fresh : id ∉ visibleIds before := by simpa using mem.symm
      obtain ⟨added, inserted, h⟩ := bindOk h
      simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simpa [SelectorsAdvance, fresh] using insertSound inserted
    | true =>
      have existing := mem.mp rfl
      simpa [SelectorsAdvance, existing, eq_comm] using h

open Lean.Order Aeneas.Data.Coinductive in
unseal Result in
/-- Successful returns are already present in an approximation of a
partial fixpoint. This lets us induct on the mutually recursive readers
even when the reader interfaces carry no structural size information. -/
private theorem returnedMember {approximations : Result α → Prop} {value : α}
    {ordered : chain approximations} (returned : CCPO.csup ordered = .ok value) :
    approximations (.ok value) :=
  ITree.csup_ret_mem ordered returned

section
variable {A V T B C Q M Ty Field F Contract Entry Input Output Auth SilRoute
    CodecContract CodecEntry CodecInput CodecOutput CodecAuth CodecRoute VF VT S E Node R Key :
    Type*}
variable (transitionApi : check.transition.Syntax T Ty S E)
  (bindApi : check.bind.Syntax B S E)
  (codecApi : check.codec.Syntax C Field F CodecContract CodecEntry CodecInput CodecOutput
    CodecAuth CodecRoute S E)
  (syntaxApi : check.functions.Syntax A F Contract Entry Input Output Auth SilRoute S E)
  (valuesApi : check.values.Values V VF VT S E)
  (sourceApi : check.body.Source Q S E Node R)
  (namesApi : check.values.Names M Key)
  (readers : check.body.Readers A V T B C Q) (names : M) (key : Key)

local notation "termCheck" =>
  check.values.term.equivalent valuesApi.TermsInst namesApi readers.values names key

/-- Success at a single cursor identifies the actual route and transition
match, and establishes operand correspondence and selector visibility. -/
theorem routeAtSound {scope : Scope} {before after : Selectors} {source : R}
    {target : Slice S} {start next : Usize}
    (accepted : check.body.Readers.route_at transitionApi bindApi codecApi syntaxApi valuesApi
      sourceApi namesApi readers names key scope before source target start = .ok (some next, after)) :
    RouteAt (sourceApi.route readers.source)
      (check.transition.check transitionApi readers.transitions)
      (termCheck scope) source target start next before after := by
  unfold check.body.Readers.route_at at accepted
  obtain ⟨result, read, h⟩ := bindOk accepted
  cases result with
  | none => simp at h
  | some route =>
    obtain ⟨⟨selected, visible⟩, visibility, h⟩ := bindOk h
    have ⟨selectedEq, known⟩ := readVisibility visibility
    subst selected
    obtain ⟨result, checked, h⟩ := bindOk h
    cases result with
    | none => simp at h
    | some matched =>
      dsimp only at h
      refine ⟨route, matched, visible, read, known, checked, ?_⟩
      cases actual : matched.source with
      | none =>
        rw [actual] at h
        have ⟨cursor, advance⟩ := finishRoute (cursor := matched.next) (next := next) (after := after) known (by
          cases selected : route.selector <;> simpa [selected] using h)
        exact ⟨cursor, by simp [StateMatches], advance⟩
      | some retained =>
        rw [actual] at h
        cases state : route.state with
        | none => simp [state] at h
        | some authored =>
          rw [state] at h
          obtain ⟨equal, compared, h⟩ := bindOk h
          cases equal with
          | false => simp at h
          | true =>
            have ⟨cursor, advance⟩ := finishRoute (cursor := matched.next) (next := next) (after := after) known (by
              cases selected : route.selector <;> simpa [selected] using h)
            refine ⟨cursor, ?_, advance⟩
            intro expr eq
            cases eq
            exact ⟨authored, rfl, compared⟩

local notation "routeContract[" scope ", " target "]" =>
  fun source start next before after =>
    RouteAt (sourceApi.route readers.source)
      (check.transition.check transitionApi readers.transitions)
      (termCheck scope) source target start next before after

private theorem routesFromSound (scope : Scope) (source : Slice R) (target : Slice S)
    (i start next : Usize) (before after : Selectors)
    (accepted : check.body.Readers.routes_loop transitionApi bindApi codecApi syntaxApi
      valuesApi sourceApi namesApi readers names key scope before source target start i =
      .ok (some next, after)) :
    Routes (routeContract[scope, target]) (source.val.drop i.val) start next before after := by
  rw [check.body.Readers.routes_loop.eq_1] at accepted
  split at accepted
  · rename_i live
    obtain ⟨route, indexed, h⟩ := bindOk accepted
    obtain ⟨⟨result, current⟩, checked, h⟩ := bindOk h
    cases result with
    | none => simp at h
    | some middle =>
      obtain ⟨j, added, remaining⟩ := bindOk h
      have advanced := increment added
      have tail := routesFromSound scope source target j middle next current after remaining
      have seen := sliceIndex indexed
      rw [List.drop_eq_getElem_cons (show i.val < source.val.length from live)]
      rw [List.getElem?_eq_getElem (show i.val < source.val.length from live),
        Option.some.injEq] at seen
      rw [seen, ← advanced]
      exact .more (routeAtSound _ _ _ _ _ _ _ _ _ _ checked) tail
  · rename_i exhausted
    have dropped : source.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    rw [dropped]
    simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at accepted
    obtain ⟨rfl, rfl⟩ := accepted
    exact .done
termination_by source.val.length - i.val
decreasing_by scalar_tac

/-- The cursor and selectors from each route feed directly into the next
invocation, in authored slice order. -/
theorem routesSound {scope : Scope} {source : Slice R} {target : Slice S}
    {start next : Usize} {before after : Selectors}
    (accepted : check.body.Readers.routes transitionApi bindApi codecApi syntaxApi
      valuesApi sourceApi namesApi readers names key scope before source target start =
      .ok (some next, after)) :
    Routes (routeContract[scope, target]) source.val start next before after := by
  simpa using routesFromSound transitionApi bindApi codecApi syntaxApi valuesApi sourceApi
    namesApi readers names key scope source target 0#usize start next before after accepted

local notation "covered" =>
  Coverage (sourceApi.authored readers.source) (syntaxApi.command readers.syntax)
    (fun stmt => valuesApi.TermsInst.accessSyntaxInst.termsTreeInst.operand readers.values stmt 0#usize)
    termCheck
    (check.body.Readers.sil_at transitionApi bindApi codecApi syntaxApi valuesApi sourceApi
      namesApi readers names key)
    (fun scope target => routeContract[scope, target])

/-- Induct on the six mutually recursive authored-body readers, limiting
the loop claim to traversals that reach the end of their source slice. -/
private theorem authoredBlockSound :
    ∀ scope selectors (source : Slice Node) (target : Slice S) entrypoint result,
      check.body.Readers.authored_block transitionApi bindApi codecApi syntaxApi
        valuesApi sourceApi namesApi readers names key scope selectors source target entrypoint =
        .ok result →
      result.1 = true →
      covered (.sequence source.val target 0#usize target.len) (scope, selectors) result.2 := by
  apply check.body.Readers.authored_block.fixpoint_induct transitionApi bindApi codecApi
    syntaxApi valuesApi sourceApi namesApi readers names key
    (motive_1 := fun f => ∀ scope selectors source target entry i start result,
      f scope selectors source target entry i start = .ok result →
      result.2.2.1 = source.len →
      covered (.sequence (source.val.drop i.val) target start result.2.2.2)
        (scope, selectors) (result.1, result.2.1))
    (motive_2 := fun f => ∀ scope selectors source i target start entry result,
      f scope selectors source i target start entry = .ok result →
      ∀ next, result.1 = some next →
      covered (.statement source target start next) (scope, selectors) result.2)
    (motive_3 := fun f => ∀ scope selectors condition yes no target result,
      f scope selectors condition yes no target = .ok result →
      result.1 = true →
      covered (.conditional condition yes no target) (scope, selectors) result.2)
    (motive_4 := fun f => ∀ scope selectors source target result,
      f scope selectors source target = .ok result →
      result.1 = true →
      covered (.elseArm source target) (scope, selectors) result.2)
    (motive_5 := fun f => ∀ scope selectors source target result,
      f scope selectors source target = .ok result →
      result.1 = true →
      covered (.scoped source target) (scope, selectors) result.2)
    (motive_6 := fun f => ∀ scope selectors source target entry result,
      f scope selectors source target entry = .ok result →
      result.1 = true →
      covered (.sequence source.val target 0#usize target.len) (scope, selectors) result.2)
  case adm_1 | adm_2 | adm_3 | adm_4 | adm_5 | adm_6 =>
    -- Project the chain to this call's arguments, then lift the returned
    -- value back to one of the original approximations.
    intro approximations chain all
    repeat' first
      | intro returned
        simp only [← Lean.Order.fun_csup_eq, Lean.Order.fun_csup] at returned
        obtain ⟨f, member, call⟩ := returnedMember returned
        repeat' obtain ⟨g, member, rfl⟩ := member
        first
          | exact all _ member _ _ _ _ _ _ _ _ call
          | exact all _ member _ _ _ _ _ _ _ call
          | exact all _ member _ _ _ _ _ _ call
          | exact all _ member _ _ _ _ _ call
      | intro argument
  case h_1 =>
    intro loop statement loopIH statementIH scope selectors source target entry i start
    rintro ⟨scopeAfter, selectorsAfter, iAfter, next⟩ h endReached
    dsimp only [Aeneas.Std.uncurry, Function.uncurry] at h endReached ⊢
    split at h
    · rename_i live
      obtain ⟨node, read, h⟩ := bindOk h
      obtain ⟨⟨result, scopeMid, selectorsMid⟩, checked, h⟩ := bindOk h
      dsimp only [Aeneas.Std.uncurry, Function.uncurry] at h
      cases result with
      | none =>
        simp only [Result.ok.injEq, Prod.mk.injEq] at h
        have : i = source.len := h.2.2.1.trans endReached
        exact (ne_of_lt live this).elim
      | some middle =>
        obtain ⟨j, added, h⟩ := bindOk h
        have advanced := increment added
        have seen := sliceIndex read
        rw [List.drop_eq_getElem_cons (show i.val < source.val.length from live)]
        rw [List.getElem?_eq_getElem (show i.val < source.val.length from live),
          Option.some.injEq] at seen
        rw [seen, ← advanced]
        exact .sequence (statementIH _ _ _ _ _ _ _ _ checked middle rfl)
          (loopIH _ _ _ _ _ _ _ _ h endReached)
    · rename_i finished
      have dropped : source.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rw [dropped]
      exact .empty
  case h_2 =>
    intro ifReader blockReader ifIH blockIH scope selectors source position target start entrypoint
    rintro ⟨result, scopeAfter, selectorsAfter⟩ h next (eq : result = some next)
    subst result
    obtain ⟨shape, readSource, h⟩ := bindOk h
    cases shape with
    | Sil statement =>
      obtain ⟨⟨ret, scopeNew⟩, checked, h⟩ := bindOk h
      dsimp only [Aeneas.Std.uncurry, Function.uncurry] at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .sil readSource checked
    | Block body =>
      dsimp only [Aeneas.Std.uncurry, Function.uncurry] at h
      split at h
      · simp at h
      obtain ⟨stmt, indexed, h⟩ := bindOk h
      obtain ⟨command, readCommand, h⟩ := bindOk h
      cases command <;> simp at h
      rename_i retained
      obtain ⟨⟨valid, newScope, newSelectors⟩, checked, h⟩ := bindOk h
      dsimp only [Aeneas.Std.uncurry, Function.uncurry] at h
      split at h
      · rename_i passed
        obtain ⟨j, added, h⟩ := bindOk h
        simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact .block readSource (sliceIndex indexed) readCommand (increment added)
          (blockIH _ _ _ _ _ checked passed)
      · simp at h
    | If condition yes no =>
      dsimp only [Aeneas.Std.uncurry, Function.uncurry] at h
      split at h
      · simp at h
      obtain ⟨stmt, indexed, h⟩ := bindOk h
      obtain ⟨⟨valid, newScope, newSelectors⟩, checked, h⟩ := bindOk h
      dsimp only [Aeneas.Std.uncurry, Function.uncurry] at h
      split at h
      · rename_i passed
        obtain ⟨j, added, h⟩ := bindOk h
        simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact .ifStmt readSource (sliceIndex indexed) (increment added)
          (ifIH _ _ _ _ _ _ _ checked passed)
      · simp at h
    | Become routes =>
      obtain ⟨⟨ret, newSelectors⟩, checked, h⟩ := bindOk h
      dsimp only [Aeneas.Std.uncurry, Function.uncurry] at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .become readSource (routesSound _ _ _ _ _ _ _ _ _ _ checked)
    | ForeignBecome routes =>
      obtain ⟨⟨ret, newSelectors⟩, checked, h⟩ := bindOk h
      dsimp only [Aeneas.Std.uncurry, Function.uncurry] at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .foreignBecome readSource (routesSound _ _ _ _ _ _ _ _ _ _ checked)
    | Serve statements answer =>
      dsimp only [Aeneas.Std.uncurry, Function.uncurry] at h
      split at h
      · simp at h
      cases entrypoint with
      | none => simp at h
      | some function =>
        obtain ⟨stmt, indexed, h⟩ := bindOk h
        obtain ⟨⟨valid, newScope⟩, _, h⟩ := bindOk h
        dsimp only [Aeneas.Std.uncurry, Function.uncurry] at h
        split at h
        · obtain ⟨j, added, h⟩ := bindOk h
          simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact .serve readSource (sliceIndex indexed) (increment added)
        · simp at h
    | Unchecked output =>
      obtain ⟨handle, _, h⟩ := bindOk h
      cases handle with
      | none => simp at h
      | some handle =>
        obtain ⟨matched, _, h⟩ := bindOk h
        split at h
        · simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact .unchecked readSource
        · simp at h
  case h_3 =>
    intro elseReader blockReader elseIH blockIH scope selectors condition yes no target
    rintro ⟨valid, scopeAfter, selectorsAfter⟩ h (ok : valid = true)
    subst valid
    obtain ⟨command, readCommand, h⟩ := bindOk h
    cases command <;> simp at h
    rename_i retainedYes retainedNo
    obtain ⟨shape, readYes, h⟩ := bindOk h
    cases shape <;> simp at h
    rename_i yesBody
    obtain ⟨test, readTest, h⟩ := bindOk h
    cases test with
    | none => simp at h
    | some expr =>
      obtain ⟨equal, compared, h⟩ := bindOk h
      cases equal with
      | false => simp at h
      | true =>
        simp only [ite_true] at h
        obtain ⟨⟨valid, scopeMid, selectorsMid⟩, checked, h⟩ := bindOk h
        dsimp only [Aeneas.Std.uncurry, Function.uncurry] at h
        split at h
        · rename_i passed
          have yesCovered := blockIH _ _ _ _ _ checked passed
          cases no <;> cases retainedNo
          · simp only [Result.ok.injEq, Prod.mk.injEq, true_and] at h
            obtain ⟨rfl, rfl⟩ := h
            exact .ifThen readCommand readYes readTest compared yesCovered
          · simp at h
          · simp at h
          · exact .ifElse readCommand readYes readTest compared yesCovered
              (elseIH _ _ _ _ _ h rfl)
        · simp at h
  case h_4 =>
    intro ifReader blockReader ifIH blockIH scope selectors source target
    rintro ⟨valid, scopeAfter, selectorsAfter⟩ h (ok : valid = true)
    subst valid
    obtain ⟨shape, read, h⟩ := bindOk h
    cases shape <;> simp at h
    · exact .elseBlock read (blockIH _ _ _ _ _ h rfl)
    · split at h
      · rename_i one
        obtain ⟨stmt, indexed, h⟩ := bindOk h
        have single : target.val = [stmt] := by
          have len : target.val.length = 1 := by simpa using congrArg UScalar.val one
          have seen := sliceIndex indexed
          cases contents : target.val with
          | nil => simp [contents] at len
          | cons head tail =>
            have tailEmpty : tail = [] := by simpa [contents] using len
            have headEq : head = stmt := by simpa [contents] using seen
            simp [headEq, tailEmpty]
        exact .elseIf read single (ifIH _ _ _ _ _ _ _ h rfl)
      · simp at h
  case h_5 =>
    intro block blockIH scope selectors source target
    rintro ⟨valid, scopeAfter, selectorsAfter⟩ h (ok : valid = true)
    subst valid
    obtain ⟨⟨passed, scopeNew, selectorsNew⟩, checked, h⟩ := bindOk h
    dsimp only [Aeneas.Std.uncurry, Function.uncurry] at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .scopedBlock (blockIH _ _ _ _ _ _ checked rfl)
  case h_6 =>
    intro loop loopIH scope selectors source target entrypoint
    rintro ⟨valid, scopeAfter, selectorsAfter⟩ h (ok : valid = true)
    subst valid
    obtain ⟨⟨scopeNew, selectorsNew, i, next⟩, checked, h⟩ := bindOk h
    dsimp only [Aeneas.Std.uncurry, Function.uncurry] at h
    split at h
    · rename_i endReached
      simp only [Result.ok.injEq, Prod.mk.injEq, decide_eq_true_eq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simpa using loopIH _ _ _ _ _ _ _ _ checked endReached
    · simp at h

/-- Acceptance by the extracted body checker covers every authored route
in the retained suffix, including routes nested in blocks and branches. -/
theorem sound {scope finalScope : Scope} {source : Slice Node} {target : F} {start : Usize}
    (accepted : check.body.check syntaxApi valuesApi transitionApi bindApi codecApi namesApi
      sourceApi readers names key scope source target start = .ok (true, finalScope)) :
    CoversEntry (syntaxApi.astProgramInst.body readers.syntax) covered source target start
      scope finalScope := by
  unfold check.body.check at accepted
  obtain ⟨body, readBody, h⟩ := bindOk accepted
  dsimp only [Aeneas.Std.uncurry, Function.uncurry] at h
  split at h
  · simp at h
  rename_i inBounds
  have bound : start ≤ body.len := le_of_not_gt inBounds
  obtain ⟨before, initialized, h⟩ := bindOk h
  obtain ⟨suffix, readSuffix, h⟩ := bindOk h
  have suffixSpec := core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
    { start := start } body bound
  rw [Slice.index_SliceIndexRangeFromUsizeSliceInst] at readSuffix
  rw [readSuffix, spec_ok] at suffixSpec
  obtain ⟨⟨valid, scopeAfter, selectorsAfter⟩, checked, h⟩ := bindOk h
  dsimp only [Aeneas.Std.uncurry, Function.uncurry] at h
  simp only [Result.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨body, suffix, before, scopeAfter, selectorsAfter, readBody, bound, suffixSpec.1, ?_, rfl, ?_⟩
  · simp only [check.body.Selectors.new, Result.ok.injEq] at initialized
    simp [← initialized, visibleIds]
  · exact authoredBlockSound transitionApi bindApi codecApi syntaxApi valuesApi sourceApi
      namesApi readers names key scope before source suffix (some target) _ checked rfl

end

end BodyRoute
