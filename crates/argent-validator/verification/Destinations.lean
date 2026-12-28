import DestinationsSpec
import ReaderProof

open Aeneas Aeneas.Std ReaderProof
open Validator.check.destinations DestinationsSpec

namespace Destinations

variable {A S R C ActorId LocalId Site ActorType : Type}
variable {api : Source A S R C ActorId LocalId Site ActorType} {a : A}

private theorem pass {p : Prop} [Decidable p] {rest : Result Bool}
    (h : (if p then rest else .ok false) = .ok true) : p ∧ rest = .ok true := by
  by_cases hp : p <;> simp_all

private theorem reject {p : Prop} [Decidable p] {rest : Result Bool}
    (h : (if p then .ok false else rest) = .ok true) : ¬ p ∧ rest = .ok true := by
  by_cases hp : p <;> simp_all

private theorem passTest {test rest : Result Bool}
    (h : (do let b ← test
             if b then rest else .ok false) = .ok true) :
    test = .ok true ∧ rest = .ok true := by
  obtain ⟨_, read, h⟩ := bindOk h
  obtain ⟨rfl, h⟩ := pass h
  exact ⟨read, h⟩

private theorem rejectTest {test rest : Result Bool}
    (h : (do let b ← test
             if b then .ok false else rest) = .ok true) :
    test = .ok false ∧ rest = .ok true := by
  obtain ⟨b, read, h⟩ := bindOk h
  obtain ⟨no, h⟩ := reject h
  cases b <;> simp_all

-- Invert a reader call whose missing value immediately rejects the input.
local macro "read_some " value:ident ", " read:ident ", " rest:ident " from " h:term : tactic =>
  `(tactic| (rcases bindOk $h with ⟨(_ | $value), $read, $rest⟩
             case none => simp at $rest:ident))

private theorem optionOkEq {x y : α} (h : Result.ok (some x) = .ok (some y)) : x = y := by
  simpa only [Result.ok.injEq, Option.some.injEq] using h

private theorem eqOfNotNe {eq : α → β → Result Bool} {x : α} {y : β}
    (h : core.cmp.PartialEq.ne.default eq x y = .ok false) : eq x y = .ok true := by
  obtain ⟨b, compared, h⟩ := bindOk h
  cases b <;> simp_all

private theorem byteNe {x y : Slice U8}
    (h : core.cmp.impls.PartialEqShared.ne
      (Validator.Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) x y = .ok false) :
    x = y :=
  byteEq x y (eqOfNotNe h)

private theorem groupEq {x y : Group}
    (h : Group.Insts.CoreCmpPartialEqGroup.eq x y = .ok true) : x = y := by
  cases x <;> cases y <;> simp_all [Group.Insts.CoreCmpPartialEqGroup.eq, Group.read_discriminant, lift]

private theorem groupCurrent {x : Group}
    (h : Group.Insts.CoreCmpPartialEqGroup.eq x .Current = .ok false) : x ≠ .Current := by
  rintro rfl
  simp [Group.Insts.CoreCmpPartialEqGroup.eq, Group.read_discriminant] at h

private theorem outputEq {x y : Output}
    (h : Output.Insts.CoreCmpPartialEqOutput.eq x y = .ok true) : x = y := by
  unfold Output.Insts.CoreCmpPartialEqOutput.eq at h
  obtain ⟨group, index⟩ := passTest h
  cases x
  cases y
  simp only [Output.mk.injEq]
  exact ⟨groupEq group, by simpa using index⟩

private theorem cardinalityEq {x y : Cardinality}
    (h : Cardinality.Insts.CoreCmpPartialEqCardinality.eq x y = .ok true) : x = y := by
  cases x <;> cases y <;> simp_all [Cardinality.Insts.CoreCmpPartialEqCardinality.eq, Cardinality.read_discriminant, lift]
  rename_i lo hi lo' hi'
  by_cases same : lo = lo' <;> simp_all

private theorem locationEq {x y : Location}
    (h : Location.Insts.CoreCmpPartialEqLocation.eq x y = .ok true) : x = y := by
  cases x <;> cases y <;> simp_all [Location.Insts.CoreCmpPartialEqLocation.eq, Location.read_discriminant, lift]
  rename_i start count start' count'
  by_cases same : start = start' <;> simp_all

private theorem optionalNameEq {x y : Option (Slice U8)}
    (h : same_name x y = .ok true) : x = y := by
  cases x <;> cases y <;> simp_all [same_name]
  exact byteEq _ _ h

private theorem actorAgrees {x y : Actor ActorId LocalId}
    (h : same_actor api a x y = .ok true) : ActorAgrees api a x y := by
  cases x <;> cases y <;> simp_all [same_actor, ActorAgrees, lift]

private theorem stateSiteAgrees {x y : Option Site}
    (h : same_state_site api a x y = .ok true) : StateSiteAgrees api a x y := by
  cases x <;> cases y <;> simp_all [same_state_site, StateSiteAgrees]

private theorem advance {i next : Usize}
    (h : (i + 1#usize : Result Usize) = .ok next) : next.val = i.val + 1 := by
  have spec := UScalar.add_equiv i 1#usize
  rw [h] at spec
  simpa using spec.2.1

private theorem difference {i j k : Usize}
    (h : (i - j : Result Usize) = .ok k) : k.val = i.val - j.val := by
  have spec := UScalar.sub_equiv i j
  rw [h] at spec
  have sum : i.val = k.val + j.val := spec.2.1
  omega

/-- A successful sequential loop checks each requested ordinal between its
start and bound. The step supplies the fact and the successful continuation. -/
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
    obtain ⟨_, next, nextIndex, rest⟩ := step i (by omega) success
    exact ih next (by omega) rest (by omega)

private theorem usizeIndex (s : Slice α) (i : Nat) (inside : i < s.val.length) :
    ∃ k : Usize, k.val = i := by
  have fits : i < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
  exact ⟨Usize.ofNatCore i fits, Usize.ofNatCore_val_eq fits⟩

private theorem prefixSound {variants table : Slice ActorId}
    (h : matches_prefix api a variants table = .ok true) :
    OrdinalPrefix api a variants.val table.val := by
  unfold matches_prefix at h
  obtain ⟨length, loop⟩ := reject h
  refine ⟨?_, ?_⟩
  · exact Nat.le_of_not_gt length
  intro i actor read
  have inside := (List.getElem?_eq_some_iff.mp read).choose
  obtain ⟨k, rfl⟩ := usizeIndex variants i inside
  apply rangeCoverage variants.val.length
    (fun j => matches_prefix_loop api a variants table j = .ok true)
    (fun j => variants.val[j.val]? = some actor →
      ∃ target, table.val[j.val]? = some target ∧ api.same_actor a actor target = .ok true)
    ?_ 0#usize k (by simp) inside loop read
  intro j within success
  rw [matches_prefix_loop.eq_def, ite_eq_left (show j < variants.len from within)] at success
  obtain ⟨source, readSource, rest⟩ := bindOk success
  obtain ⟨target, readTarget, rest⟩ := bindOk rest
  obtain ⟨same, rest⟩ := passTest rest
  obtain ⟨next, added, rest⟩ := bindOk rest
  refine ⟨?_, next, advance added, rest⟩
  intro atIndex
  rw [sliceIndex readSource, Option.some.injEq] at atIndex
  exact ⟨target, sliceIndex readTarget, atIndex ▸ same⟩

private theorem ownerMember {family : Slice ActorId} {owner : ActorId} {i : Usize}
    (h : contains_actor_loop api a family owner i = .ok true) :
    ∃ member ∈ family.val, api.same_actor a member owner = .ok true := by
  generalize distance : family.val.length - i.val = n
  induction n generalizing i with
  | zero =>
    rw [contains_actor_loop.eq_def, ite_eq_right (show ¬ i < family.len from by
      change ¬ i.val < family.val.length
      omega)] at h
    simp at h
  | succ n ih =>
    have inside : i < family.len := by
      change i.val < family.val.length
      omega
    rw [contains_actor_loop.eq_def, ite_eq_left inside] at h
    obtain ⟨candidate, read, rest⟩ := bindOk h
    obtain ⟨matched, compared, rest⟩ := bindOk rest
    cases matched with
    | true =>
      have atIndex := (List.getElem?_eq_some_iff.mp (sliceIndex read))
      obtain ⟨inside, exactActor⟩ := atIndex
      exact ⟨candidate, List.mem_iff_getElem.mpr ⟨i.val, inside, exactActor⟩, compared⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false] at rest
      obtain ⟨next, added, rest⟩ := bindOk rest
      have nextIndex := advance added
      exact ih rest (by omega)

private theorem fixedIndexSound {init selected : Option Usize} {assigned : Bool}
    (h : fixed_index init assigned selected = .ok true) :
    selected = (if assigned then none else init) := by
  cases init <;> cases selected <;> cases assigned <;> simp_all [fixed_index]

private theorem derefEq (v : alloc.vec.Vec α) : v.deref = v.slice :=
  Slice.ext _ _ (by simp [alloc.vec.Vec.deref, alloc.vec.Vec.val])

/-- Selection preserves authored enum ordinals in both the resolved variants
and the family table, and the family contains the entry owner. -/
theorem selectorSound {localId : LocalId} (h : selector api a localId = .ok true) :
    SelectorVerified api a localId := by
  unfold selector at h
  read_some source, readSource, rest from h
  read_some selected, readSelected, accepted from rest
  obtain ⟨sameLocal, rest⟩ := passTest accepted
  obtain ⟨sameName, rest⟩ := rejectTest rest
  obtain ⟨sameEnum, rest⟩ := rejectTest rest
  obtain ⟨owner, readOwner, rest⟩ := bindOk rest
  obtain ⟨member, rest⟩ := passTest rest
  obtain ⟨fixed, rest⟩ := passTest rest
  obtain ⟨length, rest⟩ := pass rest
  obtain ⟨variants, table⟩ := passTest rest
  refine ⟨source, selected, owner, readSource, readSelected, readOwner, sameLocal,
    byteNe sameName, byteNe sameEnum, fixedIndexSound fixed, ?_, ?_, ?_, ?_⟩
  · exact congrArg UScalar.val length
  · exact prefixSound (by simpa only [derefEq] using variants)
  · exact prefixSound (by simpa only [derefEq] using table)
  · exact ownerMember (i := 0#usize) (by simpa only [contains_actor, derefEq] using member)

theorem currentSound {r : R} {label : Slice U8} {source : Successor ActorId LocalId Site}
    (h : current api a r label source = .ok true) : CurrentVerified api a r label source := by
  unfold current at h
  read_some resolved, readResolved, rest from h
  obtain ⟨id, readId, rest⟩ := bindOk rest
  obtain ⟨idEq, rest⟩ := reject rest
  obtain ⟨nameEq, rest⟩ := rejectTest rest
  refine ⟨resolved, readResolved, ?_, byteNe nameEq, ?_⟩
  · exact readId.trans (congrArg Result.ok (UScalar.eq_of_val_eq (by simpa using idEq : resolved.id.val = id.val)).symm)
  cases source <;> cases resolvedSuccessor : resolved.successor <;>
    simp only [resolvedSuccessor, SuccessorAgrees] at rest ⊢
  case ExactSelf.Constructed | Constructed.ExactSelf => simp at rest
  case Constructed.Constructed authored actual =>
    obtain ⟨actorSite, rest⟩ := passTest rest
    obtain ⟨stateSite, rest⟩ := passTest rest
    obtain ⟨many, rest⟩ := reject rest
    obtain ⟨actor, rest⟩ := passTest rest
    refine ⟨actorSite, stateSiteAgrees stateSite, by simpa using many, actorAgrees actor, ?_⟩
    cases kind : actual.actor with
    | Static _ => trivial
    | Local localId =>
      rw [kind] at rest
      obtain ⟨single, selector⟩ := reject rest
      exact ⟨by simpa using single, selectorSound selector⟩
    | Field _ | Other => simp [kind] at rest

private theorem typedTemplate {output : Output} {selected : ActorType}
    (h : (do
      let binding ← api.open_binding a output
      if core.option.Option.is_some binding then .ok false else
        match ← api.actor_type a output with
        | none => .ok false
        | some expected => api.same_actor_type a expected selected) = .ok true) :
    api.open_binding a output = .ok none ∧
      ∃ expected, api.actor_type a output = .ok (some expected) ∧
        api.same_actor_type a expected selected = .ok true := by
  obtain ⟨binding, readBinding, rest⟩ := bindOk h
  cases binding with
  | some _ => simp [core.option.Option.is_some] at rest
  | none =>
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false] at rest
    read_some expected, readExpected, accepted from rest
    exact ⟨readBinding, expected, readExpected, accepted⟩

theorem foreignSound {output : Output} {source : Actor ActorId LocalId}
    (h : foreign api a output source = .ok true) : ForeignVerified api a output source := by
  unfold foreign at h
  read_some expected, readExpected, rest from h
  obtain ⟨same, rest⟩ := passTest rest
  obtain ⟨selected, readSelected, rest⟩ := bindOk rest
  cases expected <;> cases selected <;> try (solve | simp at rest)
  all_goals rename_i template; cases template <;> try (solve | simp at rest)
  all_goals refine ⟨_, _, readExpected, actorAgrees same, readSelected, ?_⟩
  case Static.some.Static => exact rest
  case Local.some.Binding =>
    rename_i label
    cases group : output.group <;> simp only [group, bind_ok] at rest
    case Current | Spawned => simp at rest
    case Observed =>
      obtain ⟨binding, readBinding, compare⟩ := bindOk rest
      have sameBinding := optionalNameEq compare
      rw [← group] at readBinding
      exact ⟨by rw [group]; trivial, readBinding.trans (congrArg Result.ok sameBinding)⟩
  case Local.some.ActorType | Field.some.ActorType => exact typedTemplate rest

private theorem extendBefore {P : Usize → Prop} {i next : Usize}
    (earlier : ∀ j, j.val < i.val → P j) (here : P i)
    (increment : next.val = i.val + 1) :
    ∀ j, j.val < next.val → P j := by
  intro j bound
  by_cases before : j.val < i.val
  · exact earlier j before
  · have same : i = j := UScalar.eq_of_val_eq (by omega)
    exact same ▸ here

/-- The location scan stops at the first declared range. The invariant records
each singleton encountered before that point. -/
private theorem locationLoopSound {group : Group} {outputIndex count start : Usize}
    {position : Location}
    (earlier : Singles api a group start.val)
    (h : location_loop api a group outputIndex count start = .ok (some position)) :
    LocationVerified api a ⟨group, outputIndex⟩ count position := by
  generalize distance : count.val - start.val = n
  induction n generalizing start with
  | zero =>
    have outside : ¬ start < count := by change ¬ start.val < count.val; omega
    rw [location_loop.eq_def, ite_eq_right outside] at h
    exact Or.inl ⟨fun j bound => earlier j (by omega), (optionOkEq h).symm⟩
  | succ n ih =>
    have inside : start < count := by change start.val < count.val; omega
    rw [location_loop.eq_def, ite_eq_left inside] at h
    read_some decl, readDecl, rest from h
    cases card : decl.cardinality with
    | One =>
      simp only [card, bind_ok, Bool.false_eq_true, ite_false] at rest
      obtain ⟨next, added, rest⟩ := bindOk rest
      have step := advance added
      exact ih (extendBefore earlier ⟨decl, readDecl, card⟩ step) rest (by omega)
    | Range lo hi =>
      simp only [card, bind_ok, ite_true] at rest
      refine Or.inr ⟨start, decl, lo, hi, inside, earlier, readDecl, card, ?_⟩
      by_cases before : outputIndex < start
      · rw [ite_eq_left before] at rest
        cases (optionOkEq rest).symm
        exact ⟨before, rfl⟩
      · rw [ite_eq_right before] at rest
        by_cases atRange : outputIndex = start
        · rw [ite_eq_left atRange] at rest
          obtain ⟨singletons, subtracted, rest⟩ := bindOk rest
          cases (optionOkEq rest).symm
          exact ⟨atRange, rfl, difference subtracted⟩
        · rw [ite_eq_right atRange] at rest
          obtain ⟨offset, subtracted, rest⟩ := bindOk rest
          cases (optionOkEq rest).symm
          have different : outputIndex.val ≠ start.val := fun same =>
            atRange (UScalar.eq_of_val_eq same)
          change ¬ outputIndex.val < start.val at before
          change start.val < outputIndex.val ∧ offset.val = count.val - outputIndex.val
          exact ⟨by omega, difference subtracted⟩

private theorem locationSound {output : Output} {count : Usize} {position : Location}
    (countRead : api.output_count a output.group = .ok count)
    (h : location api a output = .ok (some position)) :
    LocationVerified api a output count position := by
  unfold location at h
  rw [countRead, bind_ok] at h
  exact locationLoopSound (fun _ bound => by simp at bound) h

/-- Both foreign branches use the same name scan. A successful match supplies
the selected group and declaration index and rules out earlier matches. -/
private theorem foreignOutputLoop {group : Group} {label : Slice U8} {count : Usize}
    (loop : Usize → Result (Option Output))
    (unroll : ∀ i, loop i = (do
      if i < count then
        let read ← api.declaration a ⟨group, i⟩
        match read with
        | none => .ok none
        | some decl =>
          let matched ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 decl.name label
          if matched then .ok (some ⟨group, i⟩) else
            let next ← i + 1#usize
            loop next
      else .ok none))
    {start : Usize} {output : Output}
    (earlier : ∀ j : Usize, j.val < start.val →
      ∃ decl, api.declaration a ⟨group, j⟩ = .ok (some decl) ∧ decl.name ≠ label)
    (h : loop start = .ok (some output)) :
    output.group = group ∧
    ∀ j : Usize, j.val < output.index.val →
      ∃ decl, api.declaration a ⟨group, j⟩ = .ok (some decl) ∧ decl.name ≠ label := by
  generalize distance : count.val - start.val = n
  induction n generalizing start with
  | zero =>
    have outside : ¬ start < count := by change ¬ start.val < count.val; omega
    rw [unroll, ite_eq_right outside] at h
    simp at h
  | succ n ih =>
    have inside : start < count := by change start.val < count.val; omega
    rw [unroll, ite_eq_left inside] at h
    read_some decl, readDecl, rest from h
    obtain ⟨matched, compared, rest⟩ := bindOk rest
    cases matched with
    | true =>
      simp only [ite_true] at rest
      cases (optionOkEq rest).symm
      exact ⟨rfl, earlier⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false] at rest
      obtain ⟨next, added, rest⟩ := bindOk rest
      have step := advance added
      have different : decl.name ≠ label := by
        intro same
        have spec := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8
          decl.name label (fun _ _ => by simp [Aeneas.Std.WP.spec_ok])
        rw [compared] at spec
        simp [Aeneas.Std.WP.spec_ok, same] at spec
      exact ih (extendBefore earlier ⟨decl, readDecl, different⟩ step) rest (by omega)

private theorem outputSound {cursor : C} {group : Group} {label : Slice U8} {chosen : Output}
    (h : output api a cursor group label = .ok (some chosen)) :
    chosen.group = group ∧ OutputBound api a cursor chosen label := by
  unfold output at h
  rcases bindOk h with ⟨(_ | binding), readBinding, rest⟩
  · cases group <;> simp at rest
  cases group <;> cases binding <;> try (solve | simp at rest)
  case Current.Current index =>
    cases (optionOkEq rest).symm
    exact ⟨rfl, readBinding⟩
  case Observed.Foreign | Spawned.Foreign =>
    obtain ⟨count, _, rest⟩ := bindOk rest
    obtain ⟨groupEq, earlier⟩ := foreignOutputLoop (count := count) _
      (fun i => by first | exact output_loop0.eq_def .. | exact output_loop1.eq_def ..)
      (fun _ bound => by simp at bound) rest
    exact ⟨groupEq, by simpa only [OutputBound, groupEq] using And.intro readBinding earlier⟩

private theorem rangeTag (card : Cardinality) :
    (match card with
      | .One => Result.ok false
      | .Range _ _ => Result.ok true) = .ok (IsRange card) := by
  cases card <;> rfl

/-- At a route site the selected group and declaration supply the authored
output identity, cardinality and position, and the destination matches. -/
theorem routeSound {cursor : C} {group : Group} {r : R}
    (h : route api a cursor group r = .ok true) : RouteVerified api a cursor group r := by
  unfold route at h
  read_some label, readLabel, next from h
  read_some chosen, readOutput, next from next
  obtain ⟨count, readCount, next⟩ := bindOk next
  obtain ⟨bound, next⟩ := reject next
  read_some decl, readDecl, next from next
  read_some selected, readSelected, next from next
  read_some position, readPosition, next from next
  obtain ⟨sameGroup, next⟩ := rejectTest next
  obtain ⟨groupLabel, readGroupLabel, next⟩ := bindOk next
  obtain ⟨sameGroupLabel, next⟩ := passTest next
  obtain ⟨sameOutput, next⟩ := rejectTest next
  obtain ⟨sameHandle, next⟩ := rejectTest next
  obtain ⟨sameSelectedName, next⟩ := rejectTest next
  obtain ⟨sameDeclaredName, next⟩ := rejectTest next
  obtain ⟨sameCardinality, next⟩ := rejectTest next
  obtain ⟨sameLocation, next⟩ := rejectTest next
  read_some source, readSource, tail from next
  have selectedGroup := groupEq (eqOfNotNe sameGroup)
  have selectedOutput := outputEq (eqOfNotNe sameOutput)
  have labelRead := readGroupLabel.trans (congrArg Result.ok (optionalNameEq sameGroupLabel).symm)
  have cardEq := cardinalityEq (eqOfNotNe sameCardinality)
  have locationEqual := locationEq (eqOfNotNe sameLocation)
  have declEq : selected.declaration = decl := by
    have nameEqual := (byteNe sameSelectedName).trans (byteNe sameDeclaredName).symm
    generalize selected.declaration = x, decl = y at nameEqual cardEq ⊢
    cases x
    cases y
    cases nameEqual
    cases cardEq
    rfl
  obtain ⟨boundGroup, outputBound⟩ := outputSound readOutput
  cases chosen with
  | mk chosenGroup index =>
    change chosenGroup = group at boundGroup
    subst chosenGroup
    have layout := locationSound readCount readPosition
    rw [← locationEqual] at layout
    refine ⟨label, index, count, decl, selected, source, readLabel, readCount,
      by simpa using bound, readDecl, byteNe sameDeclaredName, outputBound, readSelected,
      selectedGroup, labelRead, selectedOutput, byteNe sameHandle, declEq, layout, readSource, ?_⟩
    obtain ⟨ranged, readRange, tail⟩ := bindOk tail
    have rangeEq : IsRange decl.cardinality = ranged := by
      have eq : Result.ok (IsRange decl.cardinality) = .ok ranged :=
        (rangeTag _).symm.trans readRange
      simpa only [Result.ok.injEq] using eq
    subst ranged
    cases group <;> cases source <;> simp only [DestinationVerified] at ⊢
    case Current.ExactSelf =>
      obtain ⟨single, checked⟩ := reject tail
      exact ⟨by simpa using single, currentSound checked⟩
    case Current.Constructed =>
      obtain ⟨arity, checked⟩ := reject tail
      exact ⟨by simpa using arity, currentSound checked⟩
    case Observed.ExactSelf | Spawned.ExactSelf => simp at tail
    case Observed.Constructed | Spawned.Constructed =>
      obtain ⟨arity, checked⟩ := reject tail
      exact ⟨by simpa using arity, foreignSound checked⟩

private theorem routeListSound {cursor : C} {group : Group} {routes : Slice R}
    (h : route_list api a cursor group routes = .ok true) :
    RoutesVerified api a cursor group routes := by
  intro i r atIndex
  have inside := (List.getElem?_eq_some_iff.mp atIndex).choose
  apply rangeCoverage routes.val.length
    (fun j => route_list_loop api a cursor group routes j = .ok true)
    (fun j => routes.val[j.val]? = some r →
      ∃ site, api.child a cursor (.Route j) = .ok site ∧ RouteVerified api a site group r)
    ?_ 0#usize i (by simp) inside h atIndex
  intro j bound success
  rw [route_list_loop.eq_def, ite_eq_left (show j < routes.len from bound)] at success
  obtain ⟨site, readSite, rest⟩ := bindOk success
  obtain ⟨candidate, readRoute, rest⟩ := bindOk rest
  obtain ⟨accepted, rest⟩ := passTest rest
  obtain ⟨next, added, rest⟩ := bindOk rest
  refine ⟨?_, next, advance added, rest⟩
  intro same
  rw [sliceIndex readRoute, Option.some.injEq] at same
  exact ⟨site, readSite, same ▸ routeSound accepted⟩

private theorem checkAt {root : C} {body : Slice S} {i : Usize} {stmt : S}
    (h : check api a root body = .ok true) (atIndex : body.val[i.val]? = some stmt) :
    ∃ cursor, api.child a root (.Statement i) = .ok cursor ∧
      statement api a cursor stmt = .ok true := by
  have inside := (List.getElem?_eq_some_iff.mp atIndex).choose
  rw [check.eq_def] at h
  apply rangeCoverage body.val.length
    (fun j => check_loop api a root body j = .ok true)
    (fun j => body.val[j.val]? = some stmt →
      ∃ cursor, api.child a root (.Statement j) = .ok cursor ∧
        statement api a cursor stmt = .ok true)
    ?_ 0#usize i (by simp) inside h atIndex
  intro j bound success
  rw [check_loop.eq_def, ite_eq_left (show j < body.len from bound)] at success
  obtain ⟨site, readSite, rest⟩ := bindOk success
  obtain ⟨candidate, readStmt, rest⟩ := bindOk rest
  obtain ⟨accepted, rest⟩ := passTest rest
  obtain ⟨next, added, rest⟩ := bindOk rest
  refine ⟨?_, next, advance added, rest⟩
  intro same
  rw [sliceIndex readStmt, Option.some.injEq] at same
  exact ⟨site, readSite, same ▸ accepted⟩

private theorem located {root : C} {body : Slice S} (h : check api a root body = .ok true) :
    StatementsLocated api a root body := by
  intro i stmt atIndex
  obtain ⟨cursor, read, _⟩ := checkAt h atIndex
  exact ⟨cursor, read⟩

/-- Induct on the authored path. Each block and branch inherits checker
success from its parent, so coverage needs no assumption about execution. -/
private theorem checkStatementAt {root cursor : C} {body : Slice S} {stmt : S}
    (h : check api a root body = .ok true) (path : StatementAt api a root body cursor stmt) :
    statement api a cursor stmt = .ok true := by
  induction path with
  | root inside child =>
    obtain ⟨_, read, accepted⟩ := checkAt h inside
    rw [child, Result.ok.injEq] at read
    exact read ▸ accepted
  | block _ shape inside child success =>
    rw [statement.eq_def, shape, bind_ok] at success
    obtain ⟨_, read, accepted⟩ := checkAt success inside
    rw [child, Result.ok.injEq] at read
    exact read ▸ accepted
  | thenBranch _ shape child success =>
    rw [statement.eq_def, shape, bind_ok] at success
    simp only [child, bind_ok] at success
    exact (passTest success).1
  | elseBranch _ shape child success =>
    rw [statement.eq_def, shape, bind_ok] at success
    obtain ⟨_, _, rest⟩ := bindOk success
    obtain ⟨_, rest⟩ := passTest rest
    simpa only [child, bind_ok] using rest

/-- Every current and foreign route in the entry body uses the checked
authored destination, including routes nested in either conditional arm. -/
theorem sound : DestinationsSpec.Sound := by
  intro A S R C ActorId LocalId Site ActorType api a root body h
  refine ⟨located h, ?_⟩
  intro cursor stmt path
  have accepted := checkStatementAt h path
  rw [statement.eq_def] at accepted
  obtain ⟨view, readView, accepted⟩ := bindOk accepted
  refine ⟨view, readView, ?_⟩
  cases view with
  | Block _ => exact located accepted
  | If _ other =>
    obtain ⟨yes, readYes, rest⟩ := bindOk accepted
    obtain ⟨_, rest⟩ := passTest rest
    refine ⟨⟨yes, readYes⟩, ?_⟩
    intro hasElse
    cases other with
    | none => simp at hasElse
    | some _ =>
      obtain ⟨no, readNo, _⟩ := bindOk rest
      exact ⟨no, readNo⟩
  | Other => trivial
  | Current _ => exact routeListSound accepted
  | Foreign routes =>
    read_some group, readGroup, rest from accepted
    read_some selected, readSelected, rest from rest
    obtain ⟨nonCurrent, rest⟩ := rejectTest rest
    obtain ⟨same, rest⟩ := rejectTest rest
    have sameGroup := groupEq (eqOfNotNe same)
    exact ⟨group, groupCurrent nonCurrent, readGroup,
      readSelected.trans (congrArg (fun g => Result.ok (some g)) sameGroup), routeListSound rest⟩

end Destinations
