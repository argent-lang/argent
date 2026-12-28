import ReaderProof
import ReaderSpec
import Binding

open ReaderProof
open Aeneas Aeneas.Std Aeneas.Std.WP Validator Validator.check.successor

namespace ReaderSuccessor

private theorem addOne {i next : Usize} (h : (i + 1#usize : Result Usize) = .ok next) :
    next.val = i.val + 1 := by
  change UScalar.tryMk .Usize (i.val + (1#usize).val) = .ok next at h
  unfold UScalar.tryMk UScalar.tryMkOpt at h
  split at h
  · simp only [Result.ofOption, Result.ok.injEq] at h
    rw [← h]
    simp
  · simp [Result.ofOption] at h

private theorem indexInBounds {body : Slice α} {i : Usize} {stmt : α}
    (h : Slice.index_usize body i = .ok stmt) : i.val < body.val.length := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i present
    exact (List.getElem?_eq_some_iff.mp present).1

private theorem stopped {A S E : Type} (reader : ast.Sil A S E) (a : A) (body : Slice S)
    (index : Slice U8) (proof : Proof) (i pos : Usize)
    (h : proof_after_loop reader a body index proof i = .ok pos) (inBounds : pos < body.len) :
    i.val ≤ pos.val ∧ ∃ stmt, Slice.index_usize body pos = .ok stmt ∧
      matches_proof reader a stmt index proof = .ok true := by
  rw [proof_after_loop.eq_1] at h
  split at h
  · rename_i hi
    obtain ⟨stmt, indexed, h⟩ := bindOk h
    obtain ⟨hit, matched, h⟩ := bindOk h
    cases hit
    · simp only [Bool.false_eq_true, ite_false] at h
      obtain ⟨next, added, h⟩ := bindOk h
      obtain ⟨later, witnessed⟩ := stopped reader a body index proof next pos h inBounds
      have nextVal := addOne added
      exact ⟨by omega, witnessed⟩
    · simp only [ite_true, Result.ok.injEq] at h
      subst pos
      exact ⟨le_rfl, stmt, indexed, matched⟩
  · rename_i hi
    obtain rfl := Result.ok_injective h
    exact (hi inBounds).elim
termination_by body.val.length - i.val
decreasing_by
  have before : i.val < body.val.length := by assumption
  rw [addOne added]
  omega

private theorem laterProof {A S E : Type} (reader : ast.Sil A S E) (a : A) (body : Slice S)
    (index : Slice U8) (proof : Proof) (bound : Usize)
    (h : proof_after reader a body index bound proof = .ok true) :
    ∃ position stmt, bound.val < position.val ∧ Slice.index_usize body position = .ok stmt ∧
      matches_proof reader a stmt index proof = .ok true := by
  unfold proof_after at h
  obtain ⟨start, added, h⟩ := bindOk h
  obtain ⟨pos, found, h⟩ := bindOk h
  have inBounds : pos < body.len := by simpa using Result.ok_injective h
  obtain ⟨later, stmt, indexed, matched⟩ := stopped reader a body index proof start pos found inBounds
  have startVal := addOne added
  exact ⟨pos, stmt, by omega, indexed, matched⟩

section Proofs

variable {A Segment Func Contract Decl Input Output Auth Route S E M Id Err EntryModel R B : Type}
variable (api : Syntax A Segment Func Contract Decl Input Output Auth Route S E)
variable (model : check.Model M Id Err Decl EntryModel) (resolved : ResolvedRoutes R Route Id B)
variable (a : A) (actors : M) (entry : R) (sil : Contract) (body : Slice S)

private theorem fixedScan (key localName : alloc.vec.Vec U8) (constant bound i : Usize)
    (saved : Option Usize)
    (beforeKey : ∀ j s, j.val < i.val → Slice.index_usize body j = .ok s →
      ast.preserves api.astProgramInst.SourceInst.SilInst a s (alloc.vec.Vec.deref key) = .ok true)
    (beforeLocal : ∀ j s, j.val < i.val → Slice.index_usize body j = .ok s → saved ≠ some j →
      ast.preserves api.astProgramInst.SourceInst.SilInst a s (alloc.vec.Vec.deref localName) = .ok true)
    (savedLocal : ∀ j, saved = some j → ∃ stmt, j.val < bound.val ∧
      Slice.index_usize body j = .ok stmt ∧
      fixed_script_local api a sil stmt constant (alloc.vec.Vec.deref localName)
        (alloc.vec.Vec.deref key) = .ok true)
    (h : fixed_script_binding_loop api a sil body bound key constant localName saved.isSome i =
      .ok (true, body.len)) :
    ∃ position stmt, position.val < bound.val ∧ Slice.index_usize body position = .ok stmt ∧
      fixed_script_local api a sil stmt constant (alloc.vec.Vec.deref localName)
        (alloc.vec.Vec.deref key) = .ok true ∧
      ∀ j s, Slice.index_usize body j = .ok s →
        ast.preserves api.astProgramInst.SourceInst.SilInst a s (alloc.vec.Vec.deref key) = .ok true ∧
        (j ≠ position →
          ast.preserves api.astProgramInst.SourceInst.SilInst a s (alloc.vec.Vec.deref localName) = .ok true) := by
  rw [fixed_script_binding_loop.eq_1] at h
  by_cases inRange : i < body.len
  · rw [ite_eq_left inRange] at h
    obtain ⟨stmt, indexed, h⟩ := bindOk h
    obtain ⟨keySafe, keptKey, h⟩ := bindOk h
    have stoppedEarly : Result.ok (saved.isSome, i) ≠ Result.ok (true, body.len) :=
      fun bad => ne_of_lt inRange (congrArg Prod.snd (Result.ok_injective bad))
    cases keySafe <;> try exact (stoppedEarly h).elim
    simp only [ite_true] at h
    obtain ⟨localSafe, keptLocal, h⟩ := bindOk h
    have advance {next : Usize} (added : (i + 1#usize : Result Usize) = .ok next)
        {j : Usize} (beforeNext : j.val < next.val) : j.val < i.val ∨ j = i := by
      have nextVal := addOne added
      by_cases old : j.val < i.val
      · exact Or.inl old
      · exact Or.inr (UScalar.eq_of_val_eq (by omega))
    have newKey {next : Usize} (added : (i + 1#usize : Result Usize) = .ok next)
        (j : Usize) (s : S) (beforeNext : j.val < next.val)
        (read : Slice.index_usize body j = .ok s) :
        ast.preserves api.astProgramInst.SourceInst.SilInst a s (alloc.vec.Vec.deref key) = .ok true := by
      rcases advance added beforeNext with earlier | rfl
      · exact beforeKey j s earlier read
      · obtain rfl := Result.ok_injective (indexed.symm.trans read)
        exact keptKey
    cases localSafe
    · simp only [Bool.false_eq_true, ite_false] at h
      cases saved with
      | some _ => exact (stoppedEarly h).elim
      | none =>
        have noStop : Result.ok (false, i) ≠ Result.ok (true, body.len) := stoppedEarly
        simp only [Option.isSome, Bool.false_eq_true, ite_false] at h
        split at h
        · exact (noStop h).elim
        · rename_i earlier
          obtain ⟨valid, localOk, h⟩ := bindOk h
          cases valid <;> try exact (noStop h).elim
          simp only [ite_true] at h
          obtain ⟨next, added, h⟩ := bindOk h
          apply fixedScan key localName constant bound next (some i) (newKey added) _ _ h
          · intro j s beforeNext read other
            rcases advance added beforeNext with earlier | rfl
            · exact beforeLocal j s earlier read (by simp)
            · exact (other rfl).elim
          · intro j same
            obtain rfl := Option.some.inj same
            exact ⟨stmt, Nat.lt_of_not_ge earlier, indexed, localOk⟩
    · simp only [ite_true] at h
      obtain ⟨next, added, h⟩ := bindOk h
      apply fixedScan key localName constant bound next saved (newKey added) _ savedLocal h
      intro j s beforeNext read other
      rcases advance added beforeNext with earlier | rfl
      · exact beforeLocal j s earlier read other
      · obtain rfl := Result.ok_injective (indexed.symm.trans read)
        exact keptLocal
  · rw [ite_eq_right inRange] at h
    cases saved with
    | none => simp at h
    | some position =>
      obtain ⟨stmt, earlier, indexed, localOk⟩ := savedLocal position rfl
      refine ⟨position, stmt, earlier, indexed, localOk, ?_⟩
      intro j s read
      have bounds := indexInBounds read
      have past : ¬ i.val < body.val.length := inRange
      exact ⟨beforeKey j s (by omega) read, fun other =>
        beforeLocal j s (by omega) read (fun same => other (Option.some.inj same).symm)⟩
termination_by body.val.length - i.val
decreasing_by
  all_goals
    have before : i.val < body.val.length := by assumption
    rw [addOne added]
    omega

private theorem fixedBinding (stem : Slice U8) (bound : Usize)
    (h : fixed_script_binding api a sil body stem bound = .ok (some ())) :
    FixedBinding api a sil body stem bound := by
  simp only [fixed_script_binding, lift, bind_ok] at h
  obtain ⟨key, generatedKey, h⟩ := bindOk h
  obtain ⟨constant, readConstant, h⟩ := bindOk h
  cases constant with
  | none => simp at h
  | some constant =>
    obtain ⟨localName, generatedLocal, h⟩ := bindOk h
    obtain ⟨state, scanned, h⟩ := bindOk h
    obtain ⟨found, stop⟩ := state
    simp only [uncurry_apply_pair] at h
    split at h
    · rename_i atEnd
      subst stop
      cases found <;> try (solve | simp at h)
      obtain ⟨position, stmt, earlier, indexed, localOk, kept⟩ :=
        fixedScan api a sil body key localName constant bound 0#usize none
          (by simp) (by simp) (by simp) scanned
      exact ⟨key, localName, constant, position, stmt, generatedKey, generatedLocal,
        readConstant, earlier, indexed, localOk, kept⟩
    · simp at h

private theorem boundWitness (index : Slice U8) (proof : Proof) (bound : Usize)
    (h : check_bound_proof api a sil body index bound proof = .ok (some ())) :
    proof_after api.astProgramInst.SourceInst.SilInst a body index bound proof = .ok true ∧
    match (generalizing := false) proof with
    | .Fixed stem => fixed_script_binding api a sil body (alloc.vec.Vec.deref stem) bound = .ok (some ())
    | _ => True := by
  have passed {m : Result Bool}
      (ok : (do let yes ← m; if yes then .ok (some ()) else .ok none : Result (Option Unit)) =
        .ok (some ())) : m = .ok true := by
    obtain ⟨yes, checked, ok⟩ := bindOk ok
    cases yes <;> simp_all
  cases proof <;> unfold check_bound_proof at h
  case Fixed stem =>
    obtain ⟨fixed, fixedOk, h⟩ := bindOk h
    cases fixed with
    | none => simp [core.option.Option.is_none] at h
    | some done =>
      cases done
      simp only [core.option.Option.is_none] at h
      exact ⟨passed h, fixedOk⟩
  all_goals exact ⟨passed h, trivial⟩

private theorem ordered (output : Slice U8) (proof : Proof)
    (h : check_proof api a sil body output proof = .ok (some ())) :
    OrderedProof api a sil body output proof := by
  simp only [check_proof, lift, bind_ok] at h
  obtain ⟨index, generated, h⟩ := bindOk h
  obtain ⟨binding, read, h⟩ := bindOk h
  cases binding with
  | none => simp at h
  | some pair =>
    obtain ⟨bound, init⟩ := pair
    obtain ⟨after, fixed⟩ := boundWitness api a sil body _ proof bound h
    obtain ⟨position, stmt, later, indexed, matched⟩ := laterProof _ a body _ proof bound after
    refine ⟨index, bound, init, position, stmt, generated,
      Binding.sound _ a body _ .Int bound init read, later, indexed, matched, ?_⟩
    cases proof <;> first | exact trivial | exact fixedBinding api a sil body _ bound fixed

private theorem targetView (route : Route) (target : DirectTarget Id)
    (h : direct_target api resolved a entry route = .ok (some target)) :
    TargetView api resolved a entry route target := by
  unfold direct_target at h
  obtain ⟨shape, readShape, h⟩ := bindOk h
  cases shape with
  | SelfRef =>
    cases Option.some.inj (Result.ok_injective h)
    exact readShape
  | Constructed many =>
    cases many
    · simp only [Bool.false_eq_true, ite_false] at h
      obtain ⟨rr, readRoute, h⟩ := bindOk h
      cases rr <;> try (solve | simp at h)
      rename_i rr
      cases hit : rr.target <;> try (solve | simp [hit] at h)
      rename_i kind
      simp only [hit] at h
      cases kind with
      | Fixed id =>
        cases Option.some.inj (Result.ok_injective h)
        exact ⟨readShape, rr, readRoute, hit⟩
      | Local id =>
        cases Option.some.inj (Result.ok_injective h)
        exact Or.inr ⟨readShape, rr, readRoute, Or.inr ⟨id, hit⟩⟩
      | Other =>
        cases Option.some.inj (Result.ok_injective h)
        exact Or.inr ⟨readShape, rr, readRoute, Or.inl hit⟩
    · cases Option.some.inj (Result.ok_injective h)
      exact Or.inl readShape

private theorem routeGuard (route : Route)
    (h : check_route api resolved model.coremarkerCopyInst model.corecmpOrdInst model
      a actors entry route sil body = .ok (some ())) :
    RouteGuard api model resolved a actors entry sil body route := by
  unfold check_route at h
  obtain ⟨outputs, readPath, h⟩ := bindOk h
  have singleton : outputs.len = 1#usize := by
    by_contra different
    simp [different] at h
  have singleLength : outputs.val.length = 1 := by
    have lenEq := congrArg UScalar.val singleton
    simpa using lenEq
  simp only [singleton] at h
  obtain ⟨target, readTarget, h⟩ := bindOk h
  cases target with
  | none => simp at h
  | some target =>
    refine ⟨outputs, target, readPath, singleLength, targetView api resolved a entry route target readTarget, ?_⟩
    cases target with
    | Indirect => trivial
    | SelfRef =>
      obtain ⟨segment, indexed, h⟩ := bindOk h
      obtain ⟨output, readOutput, h⟩ := bindOk h
      exact ⟨segment, output, indexed, readOutput, ordered api a sil body output .SameScript h⟩
    | Fixed id =>
      obtain ⟨targetName, readName, h⟩ := bindOk h
      cases targetName <;> try (solve | simp at h)
      rename_i actor
      obtain ⟨fields, readFields, h⟩ := bindOk h
      cases fields <;> try (solve | simp at h)
      rename_i fields
      obtain ⟨owner, readOwner, h⟩ := bindOk h
      obtain ⟨same, compared, h⟩ := bindOk h
      obtain ⟨proof, selected, h⟩ := bindOk h
      obtain ⟨segment, indexed, h⟩ := bindOk h
      obtain ⟨output, readOutput, h⟩ := bindOk h
      refine ⟨owner, segment, output, readOwner, indexed, readOutput, actor, fields, same,
        readName, readFields, compared, ?_⟩
      have guard := ordered api a sil body output proof h
      cases same <;> by_cases zero : fields = 0#usize <;>
        simp only [zero, Bool.false_eq_true, ite_false, ite_true] at selected ⊢
      · obtain ⟨stem, readStem, selected⟩ := bindOk selected
        cases Result.ok_injective selected
        exact ⟨stem, readStem, guard⟩
      · obtain ⟨stem, readStem, selected⟩ := bindOk selected
        cases Result.ok_injective selected
        exact ⟨stem, readStem, guard⟩
      · cases Result.ok_injective selected
        exact guard
      · cases Result.ok_injective selected
        exact guard

private theorem loopEnd {xs : Slice α} {cursor : Usize}
    (h : (if cursor = xs.len then Result.ok (some ()) else Result.ok none) = .ok (some ())) :
    cursor = xs.len := by
  split at h <;> simp_all

private theorem routesCovered (routes : Slice Route) (i j : Usize) (route : Route)
    (indexed : Slice.index_usize routes j = .ok route) (remaining : i.val ≤ j.val)
    (h : check_routes_loop api resolved model.coremarkerCopyInst model.corecmpOrdInst model
      a actors entry routes sil body i = .ok routes.len) :
    RouteGuard api model resolved a actors entry sil body route := by
  have before := indexInBounds indexed
  have inRange : i < routes.len := by change i.val < routes.val.length; omega
  rw [check_routes_loop.eq_1, ite_eq_left inRange] at h
  obtain ⟨read, readAtI, h⟩ := bindOk h
  obtain ⟨result, checked, h⟩ := bindOk h
  cases result with
  | none =>
    exact (ne_of_lt inRange (Result.ok_injective h)).elim
  | some done =>
    by_cases same : i = j
    · subst j
      have equal := Result.ok_injective (readAtI.symm.trans indexed)
      subst read
      exact routeGuard api model resolved a actors entry sil body route checked
    · simp only [core.option.Option.is_none] at h
      obtain ⟨next, added, h⟩ := bindOk h
      have nextVal := addOne added
      have different : i.val ≠ j.val := fun eq => same (UScalar.eq_of_val_eq eq)
      exact routesCovered routes next j route indexed (by omega) h
termination_by routes.val.length - i.val
decreasing_by
  change i.val < routes.val.length at inRange
  omega

private theorem bodyCovered (authored : Slice Auth) (i j : Usize) (node : Auth) (routes : Slice Route)
    (indexed : Slice.index_usize authored j = .ok node)
    (become : api.astProgramInst.SourceInst.authored a node = .ok (.Become routes))
    (remaining : i.val ≤ j.val)
    (h : check_body_loop api resolved model.coremarkerCopyInst model.corecmpOrdInst model
      a actors entry authored sil body i = .ok authored.len) :
    check_routes api resolved model.coremarkerCopyInst model.corecmpOrdInst model
      a actors entry routes sil body = .ok (some ()) := by
  have before := indexInBounds indexed
  have inRange : i < authored.len := by change i.val < authored.val.length; omega
  rw [check_body_loop.eq_1, ite_eq_left inRange] at h
  obtain ⟨read, readAtI, h⟩ := bindOk h
  obtain ⟨view, classified, h⟩ := bindOk h
  have recurse (different : i ≠ j)
      (tail : (do
        let next ← i + 1#usize
        check_body_loop api resolved model.coremarkerCopyInst model.corecmpOrdInst model
          a actors entry authored sil body next) = .ok authored.len) :
      check_routes api resolved model.coremarkerCopyInst model.corecmpOrdInst model
        a actors entry routes sil body = .ok (some ()) := by
    obtain ⟨next, added, tail⟩ := bindOk tail
    have nextVal := addOne added
    have differentVal : i.val ≠ j.val := fun eq => different (UScalar.eq_of_val_eq eq)
    exact bodyCovered authored next j node routes indexed become (by omega) tail
  have atNode (same : i = j) : view = .Become routes := by
    subst j
    have equal := Result.ok_injective (readAtI.symm.trans indexed)
    subst read
    exact Result.ok_injective (classified.symm.trans become)
  cases view
  case Become current =>
    obtain ⟨result, checked, h⟩ := bindOk h
    cases result with
    | none => exact (ne_of_lt inRange (Result.ok_injective h)).elim
    | some done =>
      by_cases same : i = j
      · cases atNode same
        exact checked
      · simp only [core.option.Option.is_none] at h
        exact recurse same h
  all_goals exact recurse (by intro same; cases atNode same) h
termination_by authored.val.length - i.val
decreasing_by
  change i.val < authored.val.length at inRange
  omega

end Proofs

theorem verified : Sound := by
  intro A Segment Func Contract Decl Input Output Auth Route S E M Id Err EntryModel R B
    api model resolved a actors entry authored sil target accepted
  unfold check.successor.check at accepted
  obtain ⟨body, readBody, accepted⟩ := bindOk accepted
  unfold check_body at accepted
  obtain ⟨endBody, scanned, accepted⟩ := bindOk accepted
  obtain rfl := loopEnd accepted
  refine ⟨body, readBody, ?_⟩
  intro i node routes j route indexed become indexedRoute
  have allRoutes := bodyCovered api model resolved a actors entry sil body
    authored 0#usize i node routes indexed become (by simp) scanned
  unfold check_routes at allRoutes
  obtain ⟨endRoutes, checked, allRoutes⟩ := bindOk allRoutes
  obtain rfl := loopEnd allRoutes
  exact routesCovered api model resolved a actors entry sil body routes 0#usize j route
    indexedRoute (by simp) checked

end ReaderSuccessor
