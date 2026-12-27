import ReaderSpec

open Aeneas Aeneas.Std Validator

/-!
The extracted role check establishes two source-level properties.
`busSound` characterizes the bus flag using declared interfaces.
`delegateSound` reconstructs the ordered references from bound source delegates.
-/

namespace Roles
variable {A M Entry Input Output Auth Route S E Id Err EntryModel : Type}
variable (src : ast.Source A Entry Input Output Auth Route S E)
variable (view : check.Model M Id Err Entry EntryModel) (a : A) (model : M)

-- Both the translation and the Rust function have a result layer. A
-- successful bind exposes the intermediate value in the translation layer.
private theorem bindSuccess {X Y : Type} {r : Result X} {f : X → Result Y} {y : Y}
    (h : Aeneas.Std.bind r f = .ok y) :
    ∃ x, r = .ok x ∧ f x = .ok y := by
  cases r <;> simp_all

private theorem nextIndex {i j : Usize} (h : (i + 1#usize) = Result.ok j) :
    j.val = i.val + 1 := by
  have added := UScalar.add_equiv i 1#usize
  rw [h] at added
  simpa using added.2.1

-- The actor's delegate scan can reject the actor but cannot change the
-- interface flag computed from its declaration.
private theorem actorLoopFlag (index : Usize) (seen : alloc.vec.Vec Usize)
    (interfaces : Usize) (entries : Slice Entry) (i : Usize)
    (flag : Bool) (next : alloc.vec.Vec Usize)
    (h : check.roles.actor_loop src view a model index seen interfaces entries i =
      .ok (.Ok (flag, next))) :
    flag = true ↔ interfaces.val ≠ 0 := by
  rw [check.roles.actor_loop.eq_def] at h
  simp only at h
  split at h
  next inside =>
    obtain ⟨entry, _, h⟩ := bindSuccess h
    obtain ⟨observation, _, h⟩ := bindSuccess h
    cases observation with
    | Err e => simp at h
    | Ok slot =>
      obtain ⟨updated, _, h⟩ := bindSuccess h
      obtain ⟨j, added, h⟩ := bindSuccess h
      have hj := nextIndex added
      exact actorLoopFlag index updated interfaces entries j flag next h
  next =>
    have equal := congrArg Prod.fst (core.result.Result.Ok.inj (Result.ok_injective h))
    change (interfaces != 0#usize) = flag at equal
    rw [← equal]
    simp
termination_by entries.val.length - i.val
decreasing_by
  have inside : i < entries.len := by assumption
  change i.val < entries.val.length at inside
  omega

private theorem actorFlag (index : Usize) (seen : alloc.vec.Vec Usize)
    (flag : Bool) (next : alloc.vec.Vec Usize)
    (h : check.roles.actor src view a model index seen = .ok (.Ok (flag, next))) :
    flag = true ↔ ImplementsAt view model index := by
  unfold check.roles.actor at h
  obtain ⟨actor, found, h⟩ := bindSuccess h
  cases actor with
  | none => simp at h
  | some actor =>
    obtain ⟨id, label⟩ := actor
    obtain ⟨decl, declared, h⟩ := bindSuccess h
    cases decl with
    | Err e => simp at h
    | Ok decl =>
      obtain ⟨declName, interfaces⟩ := decl
      obtain ⟨entries, _, h⟩ := bindSuccess h
      cases entries with
      | Err e => simp at h
      | Ok entries =>
        rw [actorLoopFlag src view a model index seen interfaces entries 0#usize flag next h]
        constructor
        · exact fun nonzero => ⟨id, label, declName, interfaces, found, declared, nonzero⟩
        · rintro ⟨other, otherLabel, otherName, otherCount, hActor, hDecl, nonzero⟩
          simp [found] at hActor
          obtain ⟨rfl, rfl⟩ := hActor
          simp [declared] at hDecl
          obtain ⟨rfl, rfl⟩ := hDecl
          exact nonzero

-- At an intermediate position, the final flag is the disjunction of the
-- accumulated flag and the existence of an implementer in the suffix.
private theorem busLoop (count : Usize) (seen : alloc.vec.Vec Usize)
    (bus : Bool) (index : Usize)
    (h : check.roles.check_loop src view a model count seen bus index = .ok (.Ok ())) :
    ∃ hasBus, view.has_bus model = .ok hasBus ∧
      (hasBus = true ↔ bus = true ∨
        ∃ i : Usize, index.val ≤ i.val ∧ i.val < count.val ∧ ImplementsAt view model i) := by
  rw [check.roles.check_loop.eq_def] at h
  split at h
  next inside =>
    obtain ⟨result, observed, h⟩ := bindSuccess h
    cases result with
    | Err e => simp at h
    | Ok result =>
      obtain ⟨implements, next⟩ := result
      have flag := actorFlag src view a model index seen implements next observed
      obtain ⟨j, added, h⟩ := bindSuccess h
      have hj := nextIndex added
      obtain ⟨hasBus, readBus, rest⟩ := busLoop count next (bus || implements) j h
      refine ⟨hasBus, readBus, rest.trans ?_⟩
      simp only [Bool.or_eq_true, flag]
      constructor
      · rintro ((prior | here) | ⟨i, lower, upper, found⟩)
        · exact Or.inl prior
        · exact Or.inr ⟨index, Nat.le_refl _, inside, here⟩
        · exact Or.inr ⟨i, by omega, upper, found⟩
      · rintro (prior | ⟨i, lower, upper, found⟩)
        · exact Or.inl (Or.inl prior)
        · by_cases same : i = index
          · exact Or.inl (Or.inr (same ▸ found))
          · have different : i.val ≠ index.val := fun eq => same ((by scalar_tac))
            exact Or.inr ⟨i, by omega, upper, found⟩
  next done =>
    obtain ⟨hasBus, readBus, h⟩ := bindSuccess h
    split at h
    next => simp at h
    next equal =>
      have same : bus = hasBus := by simpa using equal
      refine ⟨hasBus, readBus, ?_⟩
      rw [same]
      exact Iff.symm (or_iff_left_of_imp (fun ⟨i, lower, upper, _⟩ =>
        False.elim (done (show index.val < count.val by omega))))
termination_by count.val - index.val
decreasing_by
  have inside : index < count := by assumption
  change index.val < count.val at inside
  omega

/-- A successful role check agrees with the source declarations on whether
the app uses a bus. The existential ranges over exactly the app's actors. -/
theorem busSound (h : check.roles.check src view a model = .ok (.Ok ())) :
    ∃ app hasBus, view.app model = .ok app ∧ view.has_bus model = .ok hasBus ∧
      (hasBus = true ↔ ∃ i : Usize, i.val < app.actor_count.val ∧ ImplementsAt view model i) := by
  unfold check.roles.check at h
  obtain ⟨app, readApp, h⟩ := bindSuccess h
  obtain ⟨seen, _, h⟩ := bindSuccess h
  obtain ⟨hasBus, readBus, bus⟩ := busLoop src view a model app.actor_count seen false 0#usize h
  exact ⟨app, hasBus, readApp, readBus, by simpa using bus⟩

private theorem positionLoop (idEq : SoundIdEquality view) (leader : Id)
    (i slot : Usize) (h : check.roles.position_loop view model leader i = .ok (some slot)) :
    ∃ app label, view.app model = .ok app ∧ slot.val < app.actor_count.val ∧
      view.actor model slot = .ok (some (leader, label)) := by
  rw [check.roles.position_loop.eq_def] at h
  obtain ⟨app, readApp, h⟩ := bindSuccess h
  split at h
  next inside =>
    obtain ⟨actor, found, h⟩ := bindSuccess h
    cases actor with
    | none => simp at h
    | some actor =>
      obtain ⟨id, label⟩ := actor
      obtain ⟨equal, compared, h⟩ := bindSuccess h
      split at h
      next yes =>
        have same := idEq id leader (by rwa [yes] at compared)
        have atSlot : i = slot := by simpa using h
        exact ⟨app, label, readApp, atSlot ▸ inside, atSlot ▸ (same ▸ found)⟩
      next =>
        obtain ⟨j, added, h⟩ := bindSuccess h
        have hj := nextIndex added
        exact positionLoop idEq leader j slot h
  next => simp at h
termination_by
  (match (view.app model).match with
    | .ok app => app.actor_count.val
    | _ => 0) - i.val
decreasing_by
  have readApp : view.app model = .ok app := by assumption
  have inside : i < app.actor_count := by assumption
  change i.val < app.actor_count.val at inside
  simp [readApp]
  omega

open Aeneas.Std.WP in
private theorem matchingBytes (left right : Slice U8)
    (h : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 left right = .ok true) :
    left = right := by
  have eqSpec : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 left right
      ⦃ yes => yes = true ↔ left = right ⦄ := by
    apply core.slice.cmp.PartialEqSlice.eq_homo_spec
    intro x y
    simp [spec_ok]
  rw [h, spec_ok] at eqSpec
  exact eqSpec.mp rfl

private theorem compareKind (kind : ast.Kind) :
    core.cmp.PartialEq.ne.trait_default ast.Kind.Insts.CoreCmpPartialEqKind
      kind ast.Kind.Delegate = .ok (match kind with | .Leader => true | .Delegate => false) := by
  cases kind <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    ast.Kind.Insts.CoreCmpPartialEqKind.eq, ast.Kind.read_discriminant]

private theorem observeDelegate (idEq : SoundIdEquality view)
    (actorIndex entryIndex : Usize) (entry : Entry) (seen : Slice Usize)
    (slot : Option Usize)
    (kind : src.kind a entry = .ok .Delegate)
    (h : check.roles.observe src view a model actorIndex entryIndex entry seen = .ok (.Ok slot)) :
    ∃ leaderSlot ordinal, slot = some leaderSlot ∧
      Slice.index_usize seen leaderSlot = .ok ordinal ∧
      ReferenceAt src view a model actorIndex entryIndex leaderSlot ordinal entry := by
  unfold check.roles.observe at h
  simp only [kind, bind_ok, compareKind, Bool.false_eq_true, ite_false] at h
  obtain ⟨actor, found, h⟩ := bindSuccess h
  cases actor with
  | none => simp at h
  | some actor =>
    obtain ⟨id, label⟩ := actor
    obtain ⟨decl, declared, h⟩ := bindSuccess h
    cases decl with
    | Err e => simp at h
    | Ok decl =>
      obtain ⟨owner, interfaces⟩ := decl
      obtain ⟨target, bound, h⟩ := bindSuccess h
      cases target with
      | none => simp at h
      | some leader =>
        obtain ⟨inputs, readInputs, h⟩ := bindSuccess h
        split at h
        next one =>
          obtain ⟨position, located, h⟩ := bindSuccess h
          cases position with
          | none => simp at h
          | some leaderSlot =>
            obtain ⟨ordinal, counted, h⟩ := bindSuccess h
            obtain ⟨reference, readRef, h⟩ := bindSuccess h
            cases reference with
            | none => simp at h
            | some reference =>
              obtain ⟨planOwner, planMethod⟩ := reference
              obtain ⟨equal, compared, h⟩ := bindSuccess h
              split at h
              next yes =>
                have ownerEq := matchingBytes planOwner owner (by rwa [yes] at compared)
                obtain ⟨method, readMethod, h⟩ := bindSuccess h
                obtain ⟨equal, compared, h⟩ := bindSuccess h
                split at h
                next yes =>
                  have methodEq := matchingBytes planMethod method (by rwa [yes] at compared)
                  rw [ownerEq, methodEq] at readRef
                  obtain ⟨app, leaderLabel, readApp, inside, foundLeader⟩ :=
                    positionLoop view model idEq leader 0#usize leaderSlot located
                  have slotEq : slot = some leaderSlot := by simpa using h.symm
                  have oneInput : inputs.val.length = 1 := by
                    have eq := congrArg UScalar.val one
                    simpa using eq
                  exact ⟨leaderSlot, ordinal, slotEq, counted, id, label, owner, interfaces,
                    inputs, leader, app, leaderLabel, method, found, declared, readInputs,
                    oneInput, bound, readApp, inside, foundLeader, readMethod, readRef⟩
                next => simp at h
              next => simp at h
        next => simp at h

private def Counts (count : Usize) (seen : alloc.vec.Vec Usize)
    (visits : List (Visit Entry)) : Prop :=
  seen.val.length = count.val ∧
    ∀ slot : Usize, slot.val < count.val →
      seen.val[slot.val]?.map UScalar.val = some (visitsTo slot visits)

private theorem sliceRead {X : Type} {xs : Slice X} {i : Usize} {x : X}
    (h : xs.index_usize i = .ok x) : xs.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h <;> simp_all

private theorem initialCounters (count : Usize) (seen : alloc.vec.Vec Usize) (i : Usize)
    (prev : seen.val = List.replicate i.val (0#usize)) (out : alloc.vec.Vec Usize)
    (h : check.roles.counters_loop count seen i = .ok out) (inside : i.val ≤ count.val) :
    out.val = List.replicate count.val (0#usize) := by
  rw [check.roles.counters_loop.eq_def] at h
  split at h
  next more =>
    have pushBound : seen.val.length < Usize.max := by
      have ib : i.val < count.val := more
      rw [prev, List.length_replicate]
      scalar_tac
    obtain ⟨next, pushed, h⟩ := bindSuccess h
    have nextVal := alloc.vec.Vec.push_spec seen 0#usize pushBound
    rw [pushed, WP.spec_ok] at nextVal
    obtain ⟨j, added, h⟩ := bindSuccess h
    have hj := nextIndex added
    have prevNext : next.val = List.replicate j.val (0#usize) := by
      rw [nextVal, prev, hj, List.replicate_succ']
    exact initialCounters count next j prevNext out h
      (by have : i.val < count.val := more; omega)
  next done =>
    have outEq := Result.ok_injective h
    have final : i.val = count.val := Nat.le_antisymm inside (Nat.le_of_not_lt done)
    rw [← outEq, prev, final]
termination_by count.val - i.val
decreasing_by
  have more : i < count := by assumption
  change i.val < count.val at more
  omega

private theorem zeroCounts (count : Usize) (seen : alloc.vec.Vec Usize)
    (h : check.roles.counters count = .ok seen) : Counts (Entry := Entry) count seen [] := by
  have zero := initialCounters count (alloc.vec.Vec.new Usize) 0#usize (by rfl) seen h (by simp)
  refine ⟨by simp [zero], ?_⟩
  intro slot inside
  simp [zero, inside, visitsTo]

private theorem incrementCounts (count : Usize) (seen updated : alloc.vec.Vec Usize)
    (visits : List (Visit Entry)) (visit : Visit Entry)
    (prior : Counts count seen visits)
    (ordinal : seen.deref.index_usize visit.slot = .ok visit.ordinal)
    (mutated : (do
      let (old, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Usize)
        seen visit.slot
      let n ← old + 1#usize
      Result.ok (back n)) = .ok updated) :
    visit.ordinal.val = visitsTo visit.slot visits ∧ Counts count updated (visit :: visits) := by
  have read := sliceRead ordinal
  simp only [alloc.vec.Vec.deref, Slice.from_val] at read
  have inside : visit.slot.val < count.val := by
    rw [← prior.1]
    exact List.getElem?_eq_some_iff.mp read |>.choose
  have counted := prior.2 visit.slot inside
  rw [read, Option.map_some, Option.some.injEq] at counted
  simp only [alloc.vec.Vec.index_mut_slice_index] at mutated
  obtain ⟨p, indexMut, mutated⟩ := bindSuccess mutated
  obtain ⟨old, back⟩ := p
  have indexSpec := alloc.vec.Vec.index_mut_usize_spec seen visit.slot
    (show visit.slot.val < seen.length from by simpa only [alloc.vec.Vec.length, prior.1] using inside)
  rw [indexMut] at indexSpec
  simp only [WP.spec_ok] at indexSpec
  obtain ⟨oldEq, backEq⟩ := indexSpec
  have same : old = visit.ordinal := by
    rw [List.getElem?_eq_getElem (by rw [prior.1]; exact inside)] at read
    exact oldEq.trans (Option.some.inj read)
  obtain ⟨n, added, mutated⟩ := bindSuccess mutated
  have hn := nextIndex added
  have updatedEq : updated = seen.set visit.slot n := by
    have equal := Result.ok_injective mutated
    rw [backEq] at equal
    exact equal.symm
  refine ⟨counted, ?_⟩
  rw [updatedEq]
  refine ⟨by simp [prior.1], ?_⟩
  intro slot bound
  by_cases sameSlot : slot = visit.slot
  · subst slot
    have insideList : visit.slot.val < seen.val.length := by rwa [prior.1]
    simp [alloc.vec.Vec.set_val_eq, insideList, visitsTo, hn, same, counted]
  · have different : slot.val ≠ visit.slot.val := fun eq => sameSlot (by scalar_tac)
    simpa [alloc.vec.Vec.set_val_eq, List.getElem?_set, Ne.symm different, visitsTo, Ne.symm sameSlot]
      using prior.2 slot bound

private theorem observePosition (actorIndex entryIndex : Usize)
    (entry : Entry) (seen : Slice Usize) (slot : Option Usize)
    (h : check.roles.observe src view a model actorIndex entryIndex entry seen =
      .ok (.Ok slot)) :
    (src.kind a entry = .ok .Leader ∧ slot = none) ∨ src.kind a entry = .ok .Delegate := by
  unfold check.roles.observe at h
  obtain ⟨kind, readKind, h⟩ := bindSuccess h
  cases kind with
  | Delegate => exact Or.inr readKind
  | Leader =>
    simp [compareKind] at h
    exact Or.inl ⟨readKind, h.symm⟩

-- The vector counts visits to each leader. An ordinary entry advances the
-- source position, and a delegate appends one visit at its leader's next ordinal.
private theorem traceEntries (idEq : SoundIdEquality view) (count actorIndex : Usize)
    (seen : alloc.vec.Vec Usize) (interfaces : Usize) (entries : Slice Entry) (i : Usize)
    (sourceEntries : ∀ j entry, entries.val[j.val]? = some entry →
      src.kind a entry = .ok .Delegate → SourceDelegateAt src view a model actorIndex j entry)
    (visits : List (Visit Entry)) (ordered : OrderedReferences src view a model visits)
    (counts : Counts count seen visits) (before : ∀ v ∈ visits, v.Before actorIndex i)
    (flag : Bool) (next : alloc.vec.Vec Usize)
    (h : check.roles.actor_loop src view a model actorIndex seen interfaces entries i =
      .ok (.Ok (flag, next))) :
    ∃ final, OrderedReferences src view a model final ∧ Counts count next final ∧
      visits ⊆ final ∧ (∀ v ∈ final, v.actorIndex.val ≤ actorIndex.val) ∧
      ∀ j : Usize, i.val ≤ j.val → ∀ entry, entries.val[j.val]? = some entry →
        src.kind a entry = .ok .Delegate → ContainsVisit final actorIndex j entry := by
  rw [check.roles.actor_loop.eq_def] at h
  simp only at h
  split at h
  next inside =>
    obtain ⟨entry, readEntry, h⟩ := bindSuccess h
    obtain ⟨result, observed, h⟩ := bindSuccess h
    cases result with
    | Err e => simp at h
    | Ok slot =>
      obtain ⟨updated, update, h⟩ := bindSuccess h
      obtain ⟨j, added, h⟩ := bindSuccess h
      have hj := nextIndex added
      have advance (v : Visit Entry) (earlier : v.Before actorIndex i) :
          v.Before actorIndex j := by
        rcases earlier with priorActor | ⟨sameActor, earlierEntry⟩
        · exact Or.inl priorActor
        · exact Or.inr ⟨sameActor, by omega⟩
      rcases observePosition src view a model actorIndex i entry seen.deref slot observed with
        ⟨leader, noSlot⟩ | delegate
      · have unchanged : updated = seen := by
          rw [noSlot] at update
          exact (Result.ok_injective update).symm
        have nextCounts : Counts count updated visits := unchanged.symm ▸ counts
        obtain ⟨final, order, chosen, kept, earlier, remaining⟩ :=
          traceEntries idEq count actorIndex updated interfaces entries j sourceEntries visits
            ordered nextCounts (fun v mem => advance v (before v mem)) flag next h
        refine ⟨final, order, chosen, kept, earlier, ?_⟩
        intro k lower candidate atK isDelegate
        by_cases same : k = i
        · rw [same, sliceRead readEntry, Option.some.injEq] at atK
          rw [← atK, leader] at isDelegate
          exact ast.Kind.noConfusion (Result.ok_injective isDelegate)
        · have different : k.val ≠ i.val := fun eq => same (by scalar_tac)
          exact remaining k (by omega) candidate atK isDelegate
      · obtain ⟨leaderSlot, ordinal, slotEq, counted, reference⟩ :=
          observeDelegate src view a model idEq actorIndex i entry seen.deref slot delegate observed
        rw [slotEq] at update
        let visit : Visit Entry := ⟨actorIndex, i, entry, leaderSlot, ordinal⟩
        obtain ⟨ordinalEq, nextCounts⟩ :=
          incrementCounts count seen updated visits visit counts counted update
        have order : OrderedReferences src view a model (visit :: visits) :=
          .cons ordered before (sourceEntries i entry (sliceRead readEntry) delegate)
            reference ordinalEq
        have nextBefore : ∀ v ∈ visit :: visits, v.Before actorIndex j := by
          intro v mem
          rcases List.mem_cons.mp mem with rfl | prior
          · exact Or.inr ⟨rfl, by change i.val < j.val; omega⟩
          · exact advance v (before v prior)
        obtain ⟨final, order, chosen, kept, earlier, remaining⟩ :=
          traceEntries idEq count actorIndex updated interfaces entries j sourceEntries
            (visit :: visits) order nextCounts nextBefore flag next h
        refine ⟨final, order, chosen, fun v mem => kept (List.mem_cons_of_mem _ mem), earlier, ?_⟩
        intro k lower candidate atK isDelegate
        by_cases same : k = i
        · rw [same, sliceRead readEntry, Option.some.injEq] at atK
          exact ⟨visit, kept (List.mem_cons_self), rfl, same.symm, atK⟩
        · have different : k.val ≠ i.val := fun eq => same (by scalar_tac)
          exact remaining k (by omega) candidate atK isDelegate
  next done =>
    have equal := congrArg Prod.snd (core.result.Result.Ok.inj (Result.ok_injective h))
    change seen = next at equal
    refine ⟨visits, ordered, equal ▸ counts, fun _ mem => mem, ?_, ?_⟩
    · intro v mem
      rcases before v mem with earlier | ⟨same, _⟩
      · exact Nat.le_of_lt earlier
      · exact Nat.le_of_eq (congrArg UScalar.val same)
    · intro k lower entry atK _
      have upper := (List.getElem?_eq_some_iff.mp atK).choose
      change ¬ i.val < entries.val.length at done
      omega
termination_by entries.val.length - i.val
decreasing_by
  all_goals
    have inside : i < entries.len := by assumption
    change i.val < entries.val.length at inside
    omega

private theorem traceActor (idEq : SoundIdEquality view) (count actorIndex : Usize)
    (seen : alloc.vec.Vec Usize) (visits : List (Visit Entry))
    (ordered : OrderedReferences src view a model visits) (counts : Counts count seen visits)
    (before : ∀ v ∈ visits, v.actorIndex.val < actorIndex.val)
    (flag : Bool) (next : alloc.vec.Vec Usize)
    (h : check.roles.actor src view a model actorIndex seen = .ok (.Ok (flag, next))) :
    ∃ final, OrderedReferences src view a model final ∧ Counts count next final ∧
      visits ⊆ final ∧ (∀ v ∈ final, v.actorIndex.val ≤ actorIndex.val) ∧
      ∀ j entry, SourceDelegateAt src view a model actorIndex j entry →
        ContainsVisit final actorIndex j entry := by
  unfold check.roles.actor at h
  obtain ⟨actor, found, h⟩ := bindSuccess h
  cases actor with
  | none => simp at h
  | some actor =>
    obtain ⟨id, label⟩ := actor
    obtain ⟨decl, _, h⟩ := bindSuccess h
    cases decl with
    | Err e => simp at h
    | Ok decl =>
      obtain ⟨_, interfaces⟩ := decl
      obtain ⟨entries, readEntries, h⟩ := bindSuccess h
      cases entries with
      | Err e => simp at h
      | Ok entries =>
        have sourceEntries : ∀ j entry, entries.val[j.val]? = some entry →
            src.kind a entry = .ok .Delegate →
            SourceDelegateAt src view a model actorIndex j entry :=
          fun _ _ atJ kind => ⟨id, label, entries, found, readEntries, atJ, kind⟩
        obtain ⟨final, order, chosen, kept, earlier, remaining⟩ :=
          traceEntries src view a model idEq count actorIndex seen interfaces entries 0#usize
            sourceEntries visits ordered counts (fun v mem => Or.inl (before v mem)) flag next h
        refine ⟨final, order, chosen, kept, earlier, ?_⟩
        rintro j entry ⟨other, otherLabel, otherEntries, readActor, hEntries, atJ, kind⟩
        simp [found] at readActor
        obtain ⟨rfl, rfl⟩ := readActor
        have : entries = otherEntries := by simpa [readEntries] using hEntries
        exact remaining j (by simp) entry (this ▸ atJ) kind

-- The completion scan asks every app actor for the first unseen ordinal.
private theorem completeLookup (seen : Slice Usize) (i : Usize)
    (h : check.roles.complete_loop view model seen i = .ok (.Ok ())) :
    ∀ k : Usize, i.val ≤ k.val → k.val < seen.val.length →
      ∀ leader label, view.actor model k = .ok (some (leader, label)) →
      ∃ ordinal, seen.val[k.val]? = some ordinal ∧ view.delegate model leader ordinal = .ok none := by
  intro k lower upper leader label found
  rw [check.roles.complete_loop.eq_def] at h
  simp only at h
  have inside : i < seen.len := show i.val < seen.val.length by omega
  rw [ite_eq_left inside] at h
  obtain ⟨actor, readActor, h⟩ := bindSuccess h
  cases actor with
  | none => simp at h
  | some actor =>
    obtain ⟨id, tag⟩ := actor
    obtain ⟨ordinal, counted, h⟩ := bindSuccess h
    obtain ⟨reference, readRef, h⟩ := bindSuccess h
    cases reference with
    | some reference => simp [core.option.Option.is_some] at h
    | none =>
      simp [core.option.Option.is_some] at h
      by_cases same : k = i
      · rw [same] at found ⊢
        have equal := congrArg Prod.fst (Option.some.inj (Result.ok_injective
          (found.symm.trans readActor)))
        change leader = id at equal
        exact ⟨ordinal, sliceRead counted, equal.symm ▸ readRef⟩
      · obtain ⟨j, added, h⟩ := bindSuccess h
        have hj := nextIndex added
        have different : k.val ≠ i.val := fun eq => same (by scalar_tac)
        exact completeLookup seen j h k (by omega) upper leader label found
termination_by seen.val.length - i.val
decreasing_by
  change i.val < seen.val.length at inside
  omega

private theorem traceActors (idEq : SoundIdEquality view) (count : Usize)
    (seen : alloc.vec.Vec Usize) (bus : Bool) (index : Usize)
    (visits : List (Visit Entry)) (ordered : OrderedReferences src view a model visits)
    (counts : Counts count seen visits) (before : ∀ v ∈ visits, v.actorIndex.val < index.val)
    (h : check.roles.check_loop src view a model count seen bus index = .ok (.Ok ())) :
    ∃ final, OrderedReferences src view a model final ∧ Exhausted view model count final ∧
      visits ⊆ final ∧
      ∀ i : Usize, index.val ≤ i.val → i.val < count.val →
        ∀ j entry, SourceDelegateAt src view a model i j entry → ContainsVisit final i j entry := by
  rw [check.roles.check_loop.eq_def] at h
  split at h
  next inside =>
    obtain ⟨result, observed, h⟩ := bindSuccess h
    cases result with
    | Err e => simp at h
    | Ok result =>
      obtain ⟨implements, next⟩ := result
      obtain ⟨traced, order, chosen, kept, earlier, thisActor⟩ :=
        traceActor src view a model idEq count index seen visits ordered counts before
          implements next observed
      obtain ⟨j, added, h⟩ := bindSuccess h
      have hj := nextIndex added
      obtain ⟨final, order, exhausted, preserved, later⟩ :=
        traceActors idEq count next (bus || implements) j traced order chosen
          (fun v mem => Nat.lt_of_le_of_lt (earlier v mem) (by omega)) h
      refine ⟨final, order, exhausted, fun v mem => preserved (kept mem), ?_⟩
      intro i lower upper entryIndex entry source
      by_cases same : i = index
      · rw [same] at source ⊢
        obtain ⟨visit, member, matched⟩ := thisActor entryIndex entry source
        exact ⟨visit, preserved member, matched⟩
      · have different : i.val ≠ index.val := fun eq => same (by scalar_tac)
        exact later i (by omega) upper entryIndex entry source
  next done =>
    obtain ⟨hasBus, _, h⟩ := bindSuccess h
    split at h
    next => simp at h
    next =>
      refine ⟨visits, ordered, ?_, fun _ mem => mem, ?_⟩
      · intro slot inside leader label lookup
        have bound : slot.val < seen.deref.val.length := by
          simpa [alloc.vec.Vec.deref, Slice.from_val, counts.1] using inside
        obtain ⟨ordinal, read, endRef⟩ :=
          completeLookup view model seen.deref 0#usize h slot (by simp) bound leader label lookup
        simp only [alloc.vec.Vec.deref, Slice.from_val] at read
        have ordinalEq := counts.2 slot inside
        rw [read, Option.map_some, Option.some.injEq] at ordinalEq
        exact ⟨ordinal, ordinalEq, endRef⟩
      · intro i lower upper
        exact False.elim (done (show index.val < count.val by omega))
termination_by count.val - index.val
decreasing_by
  have inside : index < count := by assumption
  change index.val < count.val at inside
  omega

/-- Acceptance reconstructs the leader references from the source delegates.
Every delegate has a visit, visits follow source declaration order in reverse,
and each visit matches the next reference on its bound leader. The completion
check establishes that the ordinal immediately after the reconstructed prefix
is absent for every app actor. -/
theorem delegateSound (idEq : SoundIdEquality view)
    (h : check.roles.check src view a model = .ok (.Ok ())) :
    ∃ app visits, view.app model = .ok app ∧ OrderedReferences src view a model visits ∧
      Exhausted view model app.actor_count visits ∧
      ∀ i : Usize, i.val < app.actor_count.val → ∀ j entry,
        SourceDelegateAt src view a model i j entry → ContainsVisit visits i j entry := by
  unfold check.roles.check at h
  obtain ⟨app, readApp, h⟩ := bindSuccess h
  obtain ⟨seen, initialized, h⟩ := bindSuccess h
  obtain ⟨visits, ordered, exhausted, _, covers⟩ :=
    traceActors src view a model idEq app.actor_count seen false 0#usize [] .nil
      (zeroCounts app.actor_count seen initialized) (by simp) h
  exact ⟨app, visits, readApp, ordered, exhausted, fun i inside => covers i (by simp) inside⟩

/-! ## Reference table domain -/

/-- Every ordinal in the reconstructed prefix belongs to a source delegate
whose name and binding agree with the planner's reference. -/
theorem OrderedReferences.referenceAtOrdinal {visits : List (Visit Entry)}
    (ordered : OrderedReferences src view a model visits) (slot : Usize) (ordinal : Nat)
    (inside : ordinal < visitsTo slot visits) :
    ∃ v ∈ visits, v.slot = slot ∧ v.ordinal.val = ordinal ∧
      ReferenceAt src view a model v.actorIndex v.entryIndex v.slot v.ordinal v.entry := by
  induction ordered with
  | nil => simp [visitsTo] at inside
  | @cons visit earlier _ _ _ reference ordinalEq ih =>
    have earlierVisit (bound : ordinal < visitsTo slot earlier) := ih bound
    by_cases same : visit.slot = slot
    · have length : visitsTo slot (visit :: earlier) = visitsTo slot earlier + 1 := by
        simp [visitsTo, same]
      by_cases last : ordinal = visitsTo slot earlier
      · refine ⟨visit, List.mem_cons_self, same, ?_, reference⟩
        rw [ordinalEq, same, last]
      · obtain ⟨v, mem, facts⟩ := earlierVisit (by omega)
        exact ⟨v, List.mem_cons_of_mem _ mem, facts⟩
    · have length : visitsTo slot (visit :: earlier) = visitsTo slot earlier := by
        simp [visitsTo, same]
      obtain ⟨v, mem, facts⟩ := earlierVisit (by omega)
      exact ⟨v, List.mem_cons_of_mem _ mem, facts⟩

/-- Indexing a list of planner references satisfies the no-gap contract. -/
theorem noReferenceGapsOfLists (references : Id → List (Slice U8 × Slice U8))
    (lookup : ∀ leader ordinal,
      view.delegate model leader ordinal = .ok (references leader)[ordinal.val]?) :
    NoReferenceGaps view model := by
  intro leader first later order absent
  rw [lookup] at absent ⊢
  have past := List.getElem?_eq_none_iff.mp (Result.ok_injective absent)
  rw [List.getElem?_eq_none (Nat.le_trans past order)]

/-- For a list-backed planner table, the reconstructed delegates account
for precisely the populated ordinals on every selected actor. -/
theorem referenceDomain (dense : NoReferenceGaps view model)
    {count : Usize} {visits : List (Visit Entry)}
    (ordered : OrderedReferences src view a model visits)
    (exhausted : Exhausted view model count visits) (slot ordinal : Usize) (leader : Id)
    (label : Str) (inside : slot.val < count.val)
    (found : view.actor model slot = .ok (some (leader, label))) :
    (∃ owner method, view.delegate model leader ordinal = .ok (some (owner, method))) ↔
      ordinal.val < visitsTo slot visits := by
  constructor
  · rintro ⟨owner, method, matched⟩
    by_contra past
    obtain ⟨first, countEq, absent⟩ := exhausted slot inside leader label found
    have missing := dense leader first ordinal (by omega) absent
    rw [matched] at missing
    simp at missing
  · intro within
    obtain ⟨visit, _, atSlot, atOrdinal, reference⟩ :=
      OrderedReferences.referenceAtOrdinal src view a model ordered slot ordinal.val within
    obtain ⟨_, _, owner, _, _, target, _, _, method, _, _, _, _, _, _, _,
      foundTarget, _, matched⟩ := reference
    rw [atSlot, found] at foundTarget
    have targetEq : leader = target :=
      congrArg Prod.fst (Option.some.inj (Result.ok_injective foundTarget))
    have ordinalEq : visit.ordinal = ordinal := by scalar_tac
    exact ⟨owner, method, targetEq.symm ▸ ordinalEq ▸ matched⟩

end Roles
