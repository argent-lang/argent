import ReaderProof
import ReaderSpec
import Bus

open ReaderProof
open Aeneas Aeneas.Std Aeneas.Std.WP Validator Validator.check.bus

namespace ReaderBus

private theorem acceptedSpec {m : Result Bool} {p : Prop}
    (correct : m ⦃ yes => yes = true → p ⦄) (accepted : m = .ok true) : p := by
  rw [accepted] at correct
  exact (spec_ok _).mp correct rfl

variable {A Func Contract Decl Input Output Auth Route S E : Type*}
variable (api : ast.Program A Func Contract Decl Input Output Auth Route S E)
variable (a : A) (target : Func)

private theorem frameBound (header literal : Slice U8) (width : U32)
    (active bound : Bool) (start stop : I64)
    (h : bus.frame header width literal active bound start stop = .ok true) :
    bound = true := by
  cases active <;> cases bound <;> simp_all [bus.frame]

private theorem frameTail (first parameter base : Slice U8) (suffix : Option Usize)
    (header literal : Slice U8) (width : U32) (right : E) (active : Bool) (start stop : I64)
    (h : (do
      let bound ← do
        let named ← bus_name first base suffix
        if named then do
          let unique ← unique_parameter api a target first
          if unique then ast.named api.SourceInst.SilInst a right first else .ok false
        else .ok false
      let yes ← bus.frame header width literal active bound start stop
      if yes then .ok (some first) else .ok none : Result (Option (Slice U8))) =
        .ok (some parameter)) :
    first = parameter ∧ bus_name first base suffix = .ok true ∧
    unique_parameter api a target first = .ok true ∧
    ast.named api.SourceInst.SilInst a right first = .ok true ∧
    bus.frame header width literal active true start stop = .ok true := by
  obtain ⟨bound, readBound, h⟩ := bindOk h
  obtain ⟨yes, framed, h⟩ := bindOk h
  have yesTrue : yes = true := by cases yes <;> simp_all
  subst yes
  have same := Option.some.inj (Result.ok_injective h)
  obtain rfl := frameBound header literal width active bound start stop framed
  obtain ⟨named, readName, readBound⟩ := bindOk readBound
  cases named <;> simp only [Bool.false_eq_true, ite_false, ite_true, Result.ok.injEq] at readBound
  obtain ⟨unique, readUnique, readBound⟩ := bindOk readBound
  cases unique <;> simp only [Bool.false_eq_true, ite_false, ite_true, Result.ok.injEq] at readBound
  exact ⟨same, readName, readUnique, readBound, framed⟩

private theorem noneNotSome (x : α) (h : Result.ok none = Result.ok (some x)) : False :=
  by cases Result.ok_injective h

private theorem frameAccepted (method : Option (Method × Usize)) (base parameter : Slice U8)
    (h : check_frame api a target method base = .ok (some parameter)) :
    ∃ (body : Slice S) (literal : Slice U8) (active : Bool) (start stop : I64),
      match (generalizing := false) method with
      | none => FrameGuard api a target body parameter base none emptyHeader 0#u32
          literal active start stop
      | some (layout, n) =>
          layout.statement_len.val ≤ U32.max ∧
          FrameGuard api a target body parameter base (some n) (alloc.vec.Vec.deref layout.push_header)
            (UScalar.cast .U32 layout.statement_len) literal active start stop := by
  unfold check_frame at h
  replace h := bindOk h
  obtain ⟨body, readBody, h⟩ := h
  replace h := bindOk h
  obtain ⟨empty, _, h⟩ := h
  cases empty <;> try exact (noneNotSome parameter h).elim
  simp only [Bool.false_eq_true, ite_false] at h
  replace h := bindOk h
  obtain ⟨stmt, readStmt, h⟩ := h
  replace h := bindOk h
  obtain ⟨pair, readPair, h⟩ := h
  cases pair <;> try exact False.elim (noneNotSome parameter h)
  rename_i pair
  obtain ⟨read, push⟩ := pair
  replace h := bindOk h
  obtain ⟨bounds, readBounds, h⟩ := h
  cases bounds <;> try exact False.elim (noneNotSome parameter h)
  rename_i bounds
  obtain ⟨active, start, stop⟩ := bounds
  replace h := bindOk h
  obtain ⟨expr, readExpr, h⟩ := h
  cases expr <;> try exact False.elim (noneNotSome parameter h)
  case Binary op left right =>
    cases op <;> try exact False.elim (noneNotSome parameter h)
    case Add =>
      replace h := bindOk h
      obtain ⟨literal, readLiteral, h⟩ := h
      cases literal <;> try exact False.elim (noneNotSome parameter h)
      rename_i bytes
      replace h := bindOk h
      obtain ⟨param, readParam, h⟩ := h
      cases param <;> try exact False.elim (noneNotSome parameter h)
      rename_i param
      obtain ⟨first, ty⟩ := param
      cases ty <;> try exact False.elim (noneNotSome parameter h)
      case Bytes =>
        refine ⟨body, alloc.vec.Vec.deref bytes, active, start, stop, ?_⟩
        have finish (suffix : Option Usize) (header : Slice U8) (width : U32)
            (h : (do
              let bound ← do
                let named ← bus_name first base suffix
                if named then do
                  let unique ← unique_parameter api a target first
                  if unique then ast.named api.SourceInst.SilInst a right first else .ok false
                else .ok false
              let yes ← bus.frame header width (alloc.vec.Vec.deref bytes) active bound start stop
              if yes then .ok (some first) else .ok none : Result (Option (Slice U8))) =
                .ok (some parameter)) :
            FrameGuard api a target body parameter base suffix header width
              (alloc.vec.Vec.deref bytes) active start stop := by
          obtain ⟨same, readName, unique, named, framed⟩ :=
            frameTail api a target first parameter base suffix header _ width right active start stop h
          subst first
          exact ⟨readBody, framed, stmt, read, push, left, right, bytes, readStmt, readPair,
            readBounds, readExpr, readLiteral, rfl, readParam, readName, unique, named⟩
        cases method with
        | none =>
          apply finish none emptyHeader 0#u32
          simpa only [emptyHeader, uncurry_apply_pair, lift, bind_ok, Std.bind_assoc] using h
        | some pair =>
          obtain ⟨layout, n⟩ := pair
          simp only [uncurry_apply_pair, lift, bind_ok] at h
          split at h
          · simp at h
          · rename_i fits
            refine ⟨?_, ?_⟩
            · have maxVal : core.num.U32.MAX.val = U32.max := by rw [U32.max_eq]; decide
              have room : core.num.U32.MAX.val ≤ UScalar.max .Usize := by
                rw [maxVal, UScalar.max_USize_eq]
                rcases Usize.bounds_eq with h32 | h64
                · rw [h32]
                · rw [h64, U32.max_eq, U64.max_eq]
                  decide
              have widened := UScalar.cast_inBounds_spec .Usize core.num.U32.MAX room
              simp only [lift, spec_ok, maxVal] at widened
              exact widened ▸ Nat.le_of_not_gt fits
            · apply finish (some n) (alloc.vec.Vec.deref layout.push_header)
                (UScalar.cast .U32 layout.statement_len)
              simpa only [Std.bind_assoc] using h

private theorem selectorSite (body : Slice S) (parameter : Slice U8) (position : Usize)
    (h : selector_position api.SourceInst.SilInst a body parameter = .ok (some position)) :
    SelectorSite api a body parameter position := by
  unfold selector_position at h
  dsimp only at h
  split at h
  · exact (noneNotSome position h).elim
  · obtain ⟨stmt, indexed, h⟩ := bindOk h
    obtain ⟨node, read, h⟩ := bindOk h
    cases node <;> try exact (noneNotSome position h).elim
    case Require =>
      exact Or.inl (Option.some.inj (Result.ok_injective h)).symm
    case Let ident ty init =>
      obtain ⟨same, compared, h⟩ := bindOk h
      cases same <;> try exact (noneNotSome position h).elim
      simp only [Bool.false_eq_true, ite_false] at h
      split at h
      · exact (noneNotSome position h).elim
      · obtain ⟨guard, guardIndex, h⟩ := bindOk h
        obtain ⟨node, guardRead, h⟩ := bindOk h
        cases node <;> try exact (noneNotSome position h).elim
        case Require expr =>
          have distinct : ident ≠ parameter := by
            have comparison := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8
              ident parameter (fun _ _ => by simp [spec_ok])
            rw [compared] at comparison
            simpa [spec_ok] using comparison
          exact Or.inr ⟨(Option.some.inj (Result.ok_injective h)).symm,
            stmt, guard, ident, ty, init, expr, indexed, read, distinct, guardIndex, guardRead⟩

private theorem selectorAccepted (method : Method) (parameter : Slice U8)
    (h : check_selector api a target method parameter = .ok true) :
    ∃ body literal first lo hi, SelectorGuard api a target body parameter method literal first lo hi := by
  unfold check_selector at h
  obtain ⟨body, readBody, h⟩ := bindOk h
  obtain ⟨position, readPosition, h⟩ := bindOk h
  cases position <;> try (solve | simp at h)
  rename_i position
  obtain ⟨stmt, readStmt, h⟩ := bindOk h
  obtain ⟨pair, readPair, h⟩ := bindOk h
  cases pair <;> try (solve | simp at h)
  rename_i pair
  obtain ⟨slice, expected⟩ := pair
  obtain ⟨expr, readExpr, h⟩ := bindOk h
  cases expr <;> try (solve | simp at h)
  case Slice buffer start stop =>
    obtain ⟨lo, readLo, h⟩ := bindOk h
    cases lo <;> try (solve | simp at h)
    case Int lo =>
      obtain ⟨hi, readHi, h⟩ := bindOk h
      cases hi <;> try (solve | simp at h)
      case Int hi =>
        obtain ⟨first, readFirst, h⟩ := bindOk h
        obtain ⟨bytes, readBytes, h⟩ := bindOk h
        cases bytes <;> try (solve | simp at h)
        rename_i bytes
        refine ⟨body, _, first, lo, hi, readBody, ?_, position, stmt, slice, expected, buffer,
          start, stop, bytes, selectorSite api a body parameter position readPosition,
          readStmt, readPair, readExpr, readLo, readHi,
          readFirst, readBytes, rfl⟩
        simpa only [lift, bind_ok] using h

section ServeScan

variable {SS SE : Type*}
variable (source : ast.Source A Decl Input Output Auth Route SS SE)

private theorem servesAt (body : Slice Auth) (i : Usize) (stmt : Auth) (found : Bool)
    (indexed : Slice.index_usize body i = .ok stmt)
    (classified : is_serve source a stmt = .ok found) :
    Serves a source body i ↔ found = true := by
  unfold is_serve at classified
  obtain ⟨node, read, classified⟩ := bindOk classified
  constructor
  · rintro ⟨other, sameIndex, serves⟩
    obtain rfl := Result.ok_injective (sameIndex.symm.trans indexed)
    obtain rfl := Result.ok_injective (serves.symm.trans read)
    exact (Result.ok_injective classified).symm
  · intro yes
    subst found
    cases node <;> simp_all [Serves]

private theorem indexInBounds (body : Slice α) (i : Usize) (stmt : α)
    (h : Slice.index_usize body i = .ok stmt) : i.val < body.val.length := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i present
    exact (List.getElem?_eq_some_iff.mp present).1

private theorem serveScan (body : Slice Auth) (i : Usize) (saved found : Option Usize)
    (returned : serve_position_loop source a body saved i = .ok (some found)) :
    ∀ j, found = some j ↔ saved = some j ∨ (i.val ≤ j.val ∧ Serves a source body j) := by
  intro j
  rw [serve_position_loop.eq_1] at returned
  split at returned
  · rename_i inRange
    obtain ⟨stmt, indexed, returned⟩ := bindOk returned
    obtain ⟨serves, classified, returned⟩ := bindOk returned
    have atIndex := servesAt a source body i stmt serves indexed classified
    have nextIndex (next : Usize) (added : (i + 1#usize : Result Usize) = Result.ok next) :
        next.val = i.val + 1 := by
      have bound := body.property
      have before : i.val < body.val.length := inRange
      obtain ⟨n, ok, val⟩ := specReturn
        (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
      obtain rfl := Result.ok_injective (ok.symm.trans added)
      simpa using val
    cases serves
    · simp only [Bool.false_eq_true, ite_false] at returned
      obtain ⟨next, added, loop⟩ := bindOk returned
      rw [serveScan body next saved found loop j, nextIndex next added]
      constructor
      · rintro (h | ⟨later, serve⟩)
        · exact Or.inl h
        · exact Or.inr ⟨by omega, serve⟩
      · rintro (h | ⟨later, serve⟩)
        · exact Or.inl h
        · refine Or.inr ⟨?_, serve⟩
          by_contra early
          have equal : i = j := UScalar.eq_of_val_eq (by omega)
          subst j
          simp [atIndex] at serve
    · simp only [ite_true] at returned
      cases saved with
      | some old => simp [core.option.Option.is_some] at returned
      | none =>
        simp only [core.option.Option.is_some] at returned
        obtain ⟨next, added, loop⟩ := bindOk returned
        rw [serveScan body next (some i) found loop j, nextIndex next added]
        simp only [Option.some.injEq, reduceCtorEq, false_or]
        constructor
        · rintro (rfl | ⟨later, serve⟩)
          · exact ⟨Nat.le_refl _, atIndex.mpr rfl⟩
          · exact ⟨by omega, serve⟩
        · rintro ⟨later, serve⟩
          by_cases same : i.val = j.val
          · exact Or.inl (UScalar.eq_of_val_eq same)
          · exact Or.inr ⟨by omega, serve⟩
  · rename_i past
    obtain rfl := Option.some.inj (Result.ok_injective returned)
    constructor
    · exact Or.inl
    · rintro (h | ⟨later, stmt, indexed, _⟩)
      · exact h
      · have before := indexInBounds body j stmt indexed
        have past' : ¬ i.val < body.val.length := past
        omega
termination_by body.val.length - i.val
decreasing_by
  all_goals
    rw [nextIndex next added]
    have : i.val < body.val.length := by assumption
    omega

/-- A successful scan reports exactly the serve positions in the authored
body. Since the result is optional, there can be at most one. -/
theorem servePosition (body : Slice Auth) (found : Option Usize)
    (scanned : serve_position source a body = .ok (some found)) :
    ∀ j, Serves a source body j ↔ found = some j := by
  intro j
  simpa using (serveScan a source body 0#usize none found scanned j).symm

end ServeScan

variable {M Id Err Entry EntryModel : Type*}
variable (dispatchApi : Dispatch M Auth Id Err Entry EntryModel)
variable (dispatch : M) (entry : EntryModel)

/-- With the bus enabled, acceptance witnesses either an empty frame and
no serve, or a uniquely located serve with both guards on the same body.
The reader functions are fixed for these observations. For a compiler
application they must faithfully report the same retained body and layout. -/
theorem acceptedGuards (body : Slice Auth)
    (enabled : dispatchApi.ModelInst.has_bus dispatch = .ok true)
    (accepted : check api dispatchApi a dispatch entry body target = .ok true) :
    (∀ j, ¬ Serves a api.SourceInst body j) ∧
      (∃ sil parameter literal active start stop,
        FrameGuard api a target sil parameter busName none emptyHeader 0#u32
          literal active start stop) ∨
    ∃ position method ids n sil parameter frameLiteral active start stop selectorLiteral first lo hi,
      (∀ j, Serves a api.SourceInst body j ↔ j = position) ∧
      dispatchApi.method_at dispatch entry position = .ok (some method) ∧
      dispatchApi.method_ids dispatch = .ok ids ∧
      ordinal (alloc.vec.Vec.deref ids) method.method_id = .ok (some n) ∧
      method.statement_len.val ≤ U32.max ∧
      FrameGuard api a target sil parameter busName (some n) (alloc.vec.Vec.deref method.push_header)
        (UScalar.cast .U32 method.statement_len) frameLiteral active start stop ∧
      ast.body_reaches_next api.SourceInst.SilInst a sil (some parameter) = .ok true ∧
      SelectorGuard api a target sil parameter method selectorLiteral first lo hi := by
  rw [check, enabled] at accepted
  simp only [bind_ok, ite_true] at accepted
  obtain ⟨scan, scanned, accepted⟩ := bindOk accepted
  cases scan <;> try (solve | simp at accepted)
  rename_i found
  cases found with
  | none =>
    simp only [lift, bind_ok] at accepted
    obtain ⟨parameter, frameOk, accepted⟩ := bindOk accepted
    cases parameter <;> try (solve | simp [core.option.Option.is_some] at accepted)
    rename_i parameter
    obtain ⟨sil, literal, active, start, stop, guard⟩ :=
      frameAccepted api a target none busName parameter frameOk
    exact Or.inl ⟨fun j serves => by
      simpa using (servePosition a api.SourceInst body none scanned j).mp serves,
      sil, parameter, literal, active, start, stop, guard⟩
  | some position =>
    obtain ⟨method, methodRead, accepted⟩ := bindOk accepted
    cases method <;> try (solve | simp at accepted)
    rename_i method
    obtain ⟨ids, idsRead, accepted⟩ := bindOk accepted
    obtain ⟨n, ordinalRead, accepted⟩ := bindOk accepted
    cases n <;> try (solve | simp at accepted)
    rename_i n
    simp only [lift, bind_ok] at accepted
    obtain ⟨parameter, frameOk, accepted⟩ := bindOk accepted
    cases parameter <;> try (solve | simp at accepted)
    rename_i parameter
    obtain ⟨sil, literal, active, start, stop, fits, frameGuard⟩ :=
      frameAccepted api a target (some (method, n)) busName parameter frameOk
    obtain ⟨code, bodyRead, scanRest⟩ := bindOk accepted
    cases Result.ok_injective (frameGuard.1.symm.trans bodyRead)
    obtain ⟨safe, protectedBus, passed⟩ := bindOk scanRest
    cases safe <;> try (solve | simp at passed)
    obtain ⟨selectorBody, selectorLiteral, first, lo, hi, selectorGuard⟩ :=
      selectorAccepted api a target method parameter passed
    have sameBody := Result.ok_injective (selectorGuard.1.symm.trans frameGuard.1)
    subst selectorBody
    refine Or.inr ⟨position, method, ids, n, sil, parameter, literal, active, start, stop,
      selectorLiteral, first, lo, hi, ?_, methodRead, idsRead, ordinalRead, fits,
      frameGuard, protectedBus, selectorGuard⟩
    intro j
    simpa [eq_comm] using servePosition a api.SourceInst body (some position) scanned j

private theorem frameSound {sil parameter suffix header width literal active start stop}
    {script busBytes : List U8}
    (guard : FrameGuard api a target sil parameter busName suffix header width literal active start stop)
    (execution : Execution api a target script busBytes) :
    Bus.framed script busBytes header width := by
  have runs := execution.frame _ _ _ _ _ _ _ _ _ guard
  exact acceptedSpec (Bus.sound script busBytes header width literal active true start stop)
    guard.2.1 runs

theorem FrameGuard.parameter {sil param base suffix header width literal active start stop}
    (guard : FrameGuard api a target sil param base suffix header width literal active start stop) :
    api.param a target 0#usize = .ok (some (param, .Bytes)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, read, _⟩ := guard
  exact read

private theorem selectorSound {sil parameter method literal first lo hi} {script busBytes : List U8}
    (param : api.param a target 0#usize = .ok (some (parameter, .Bytes)))
    (guard : SelectorGuard api a target sil parameter method literal first lo hi)
    (execution : Execution api a target script busBytes) :
    Bus.selected busBytes (Array.to_slice method.method_id) := by
  have runs := execution.selector _ _ _ _ _ _ _ param guard
  exact (acceptedSpec (Bus.selectorSound busBytes _ literal first lo hi) guard.2.1).2 runs

theorem verified : Sound := by
  intro A Func Contract Decl Input Output Auth Route S E M Id Err Entry EntryModel
    api a target dispatchApi dispatch entry body script busBytes enabled accepted execution
  rcases acceptedGuards api a target dispatchApi dispatch entry body enabled accepted with
    ⟨noServe, sil, parameter, literal, active, start, stop, guard⟩ |
    ⟨position, method, ids, n, sil, parameter, frameLiteral, active, start, stop,
      selectorLiteral, first, lo, hi, unique, boundMethod, _, _, fits, frameGuard, _, selectorGuard⟩
  · have framed := frameSound api a target guard execution
    exact Or.inl ⟨noServe, List.length_eq_zero_iff.mp (by simpa using framed.1), framed⟩
  · have framed := frameSound api a target frameGuard execution
    have width : (UScalar.cast .U32 method.statement_len).val = method.statement_len.val := by
      simpa only [lift, spec_ok] using UScalar.cast_inBounds_spec .U32 method.statement_len (by simpa using fits)
    exact Or.inr ⟨position, method, unique, boundMethod, framed.1.trans width, framed,
      selectorSound api a target (FrameGuard.parameter api a target frameGuard) selectorGuard execution⟩

end ReaderBus
