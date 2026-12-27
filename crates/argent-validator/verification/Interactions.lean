import InteractionsSpec
import ReaderProof

open Aeneas Aeneas.Std Aeneas.Std.WP Validator ReaderProof Result
open Validator.check.interactions InteractionsSpec

namespace Interactions

private theorem addValue {x y z : Usize} (h : x + y = Result.ok z) :
    z.val = x.val + y.val := by
  have facts := UScalar.add_equiv x y
  rw [h] at facts
  exact facts.2.1

private theorem nextValue {i j : Usize} (h : i + 1#usize = Result.ok j) :
    j.val = i.val + 1 := by simpa using addValue h

private theorem trueBranch {test : Result Bool} {rest : Result Bool}
    (h : (do let yes ← test; if yes then rest else ok false) = .ok true) :
    test = .ok true ∧ rest = .ok true := by
  obtain ⟨yes, read, pass⟩ := bindOk h
  cases yes <;> simp_all

private theorem falseBranch {test : Result Bool} {rest : Result Bool}
    (h : (do let yes ← test; if yes then ok false else rest) = .ok true) :
    test = .ok false ∧ rest = .ok true := by
  obtain ⟨yes, read, pass⟩ := bindOk h
  cases yes <;> simp_all

private theorem byteNe {left right : Slice U8}
    (h : core.cmp.impls.PartialEqShared.ne
      (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) left right = .ok false) :
    left = right := by
  have comparison := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 left right
    (fun _ _ => by simp [spec_ok])
  have spec := core.cmp.PartialEq.ne.trait_default.spec
    (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) left right comparison
  change core.cmp.PartialEq.ne.trait_default
    (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) left right = .ok false at h
  rw [h, spec_ok] at spec
  by_contra different
  have impossible : (false : Bool) = true := spec.mpr different
  contradiction

private theorem handleSound {src art : Handle} (h : same_handle src art = .ok true) :
    src = art := by
  obtain ⟨names, rest⟩ := trueBranch h
  rcases src with ⟨sourceName, sourceCount⟩
  rcases art with ⟨reportedName, reportedCount⟩
  obtain rfl := byteEq sourceName reportedName names
  have counts : sourceCount = reportedCount := by
    cases sourceCount <;> cases reportedCount <;> simp at rest ⊢
    split at rest <;> simp_all
  cases counts
  rfl

/-! The ordered checks share the same scan: stop at the first failed
comparison or at the end. The interval lemma accounts for every visited
position, using the extracted loop's own equation and successful addition. -/

private def scanStep (limit : Usize) (test : Usize → Result Bool)
    (scan : Usize → Result Usize) (i : Usize) : Result Usize := do
  if i < limit then
    let yes ← test i
    if yes then
      let next ← i + 1#usize
      scan next
    else ok i
  else ok i

private theorem scanInterval {limit : Usize} {test : Usize → Result Bool}
    {scan : Usize → Result Usize}
    (equation : ∀ i, scan i = scanStep limit test scan i)
    {start stop : Usize} (bound : start.val ≤ limit.val)
    (run : scan start = .ok stop) :
    stop.val ≤ limit.val ∧
      ∀ j : Usize, start.val ≤ j.val → j.val < stop.val → test j = .ok true := by
  rw [equation, scanStep] at run
  by_cases inside : start < limit
  · rw [ite_eq_left inside] at run
    obtain ⟨yes, checked, run⟩ := bindOk run
    cases yes with
    | false =>
      have eq : start = stop := Result.ok_injective run
      subst stop
      exact ⟨bound, fun _ lo hi => by omega⟩
    | true =>
      obtain ⟨next, added, run⟩ := bindOk run
      have nextVal := nextValue added
      have hlt : start.val < limit.val := inside
      obtain ⟨ends, rest⟩ := scanInterval equation (by omega) run
      refine ⟨ends, fun j lo hi => ?_⟩
      by_cases same : start.val = j.val
      · rwa [← UScalar.eq_of_val_eq same]
      · exact rest j (by omega) hi
  · rw [ite_eq_right inside] at run
    have eq : start = stop := Result.ok_injective run
    subst stop
    exact ⟨bound, fun _ lo hi => by omega⟩
termination_by limit.val - start.val

private def row (left : Slice α) (right : Slice β) (test : Usize → α → β → Result Bool)
    (i : Usize) : Result Bool := do
  let s ← Slice.index_usize left i
  let a ← Slice.index_usize right i
  test i s a

private theorem orderedScan {left : Slice α} {right : Slice β}
    {test : Usize → α → β → Result Bool} {rel : Usize → α → β → Prop}
    {scan : Usize → Result Usize}
    (equation : ∀ i, scan i = scanStep left.len (row left right test) scan i)
    (soundRow : ∀ i s a, test i s a = .ok true → rel i s a)
    (lengths : left.len = right.len) (finished : scan 0#usize = .ok left.len) :
    Ordered left right rel := by
  refine ⟨congrArg UScalar.val lengths, fun i inside => ?_⟩
  have tested := (scanInterval equation (start := 0#usize) (by simp) finished).2 i
    (by simp) inside
  unfold row at tested
  obtain ⟨s, readSource, tested⟩ := bindOk tested
  obtain ⟨a, readArtifact, tested⟩ := bindOk tested
  exact ⟨s, a, sliceIndex readSource, sliceIndex readArtifact, soundRow i s a tested⟩

private theorem checkedEnd {length : Usize} {run : Result Usize}
    (h : (do let i ← run; ok (decide (i = length))) = .ok true) : run = .ok length := by
  obtain ⟨i, found, pass⟩ := bindOk h
  have eq : i = length := by simpa using pass
  simpa [eq] using found

private theorem matchingLengths {left right : Usize} {m : Result Bool}
    (h : (if left != right then ok false else m) = .ok true) :
    left = right ∧ m = .ok true := by
  by_cases eq : left = right <;> simp_all

section Readers

variable (src : Source S Actor C E O I P D) (art : Artifact A Name C' E' O' I' P' D')
  (s : S) (a : A)

private theorem consumeSound {node : C} {reported : C'}
    (h : check_consume src art s node a reported = .ok true) :
    ConsumeMatches src art s a node reported := by
  unfold check_consume at h
  obtain ⟨resolved, read, h⟩ := bindOk h
  rcases resolved with _ | ⟨handle, actor⟩
  · simp at h
  obtain ⟨⟨actual, reportedActor⟩, projected, h⟩ := bindOk h
  obtain ⟨handles, names⟩ := trueBranch h
  obtain rfl := handleSound handles
  obtain rfl := byteEq _ _ names
  exact ⟨handle, actor, read, projected⟩

private theorem consumesSound (h : check_consumes src art s a = .ok true) :
    ∃ nodes reported, src.consumes s = .ok nodes ∧ art.consumes a = .ok reported ∧
      Ordered nodes reported (fun _ => ConsumeMatches src art s a) := by
  unfold check_consumes at h
  obtain ⟨nodes, sourceRead, h⟩ := bindOk h
  obtain ⟨reported, artifactRead, h⟩ := bindOk h
  obtain ⟨lengths, run⟩ := matchingLengths h
  refine ⟨nodes, reported, sourceRead, artifactRead, ?_⟩
  apply orderedScan (scan := check_consumes_loop src art s a nodes reported)
    (test := fun _ node out => check_consume src art s node a out)
    (fun i => by rw [check_consumes_loop.eq_1]; simp only [scanStep, row, Std.bind_assoc])
    (fun _ _ _ => consumeSound src art s a) lengths (checkedEnd run)


section Domains
variable (view : core.convert.AsRef Name (Slice U8)) (names : Slice Name)

private theorem actorAtSound {actor : Actor} {position : Usize}
    (h : actor_at src view s actor names position = .ok true) :
    ActorAt src s view names position.val actor := by
  unfold actor_at at h
  obtain ⟨resolved, resolution, h⟩ := bindOk h
  cases resolved with
  | none => simp at h
  | some actorName =>
    dsimp only at h
    split at h
    · obtain ⟨item, indexed, h⟩ := bindOk h
      obtain ⟨reported, projected, h⟩ := bindOk h
      obtain rfl := byteEq _ _ h
      exact ⟨item, actorName, sliceIndex indexed, resolution, projected⟩
    · simp at h

private theorem enumSound {actors : Slice Actor} {offset stop : Usize}
    (h : enum_domain src view s actors names offset = .ok (some stop)) :
    DomainBlock src s view names (.Enumeration actors) offset.val stop.val := by
  unfold enum_domain at h
  obtain ⟨j, scanned, h⟩ := bindOk h
  dsimp only at h
  split at h
  next full =>
    obtain ⟨result, added, h⟩ := bindOk h
    obtain rfl := Option.some.inj (Result.ok_injective h)
    refine ⟨by simpa [Domain.actors, full] using addValue added, ?_⟩
    intro k actor present
    change actors.val[k]? = some actor at present
    have inside : k < actors.val.length := (List.getElem?_eq_some_iff.mp present).1
    let index := Usize.ofNatCore k (Nat.lt_trans inside actors.len.hBounds)
    have indexVal : index.val = k := by simp [index, Usize.ofNatCore_val_eq]
    let test (i : Usize) : Result Bool := do
      let member ← Slice.index_usize actors i
      let position ← offset + i
      actor_at src view s member names position
    have equation (i : Usize) :
        enum_domain_loop src view s actors names offset i =
          scanStep actors.len test (enum_domain_loop src view s actors names offset) i := by
      rw [enum_domain_loop.eq_1]
      simp only [scanStep, test, Std.bind_assoc]
    have tested := (scanInterval equation (start := 0#usize) (by simp) scanned).2 index
      (by simp) (by simpa [indexVal, full] using inside)
    unfold test at tested
    obtain ⟨member, indexed, tested⟩ := bindOk tested
    have same := sliceIndex indexed
    rw [indexVal, present] at same
    obtain rfl := Option.some.inj same
    obtain ⟨position, addedPosition, tested⟩ := bindOk tested
    have positionVal := addValue addedPosition
    simpa [positionVal, indexVal] using actorAtSound src s view names tested
  next => simp at h

private theorem domainStep {output member offset stop : Usize}
    (h : next_domain src view s output member names offset = .ok (some stop)) :
    ∃ domain, src.emit_domain s output member = .ok (some domain) ∧
      DomainBlock src s view names domain offset.val stop.val := by
  unfold next_domain at h
  obtain ⟨resolved, read, h⟩ := bindOk h
  cases resolved with
  | none => simp at h
  | some domain =>
    refine ⟨domain, read, ?_⟩
    cases domain with
    | Actor actor =>
      obtain ⟨yes, tested, h⟩ := bindOk h
      cases yes with
      | false => simp at h
      | true =>
        obtain ⟨result, added, h⟩ := bindOk h
        obtain rfl := Option.some.inj (Result.ok_injective h)
        refine ⟨by simpa [Domain.actors] using nextValue added, ?_⟩
        intro j member atMember
        change [actor][j]? = some member at atMember
        have inside := (List.getElem?_eq_some_iff.mp atMember).1
        have zero : j = 0 := by simpa using inside
        subst j
        obtain rfl : actor = member := by simpa using atMember
        simpa using actorAtSound src s view names tested
    | Enumeration actors => exact enumSound src s view names h

private theorem emitLoopSound (output count : Usize) {i offset stop : Usize}
    (bound : i.val ≤ count.val)
    (run : emit_domain_loop src view s output count names offset i = .ok (stop, count)) :
    DomainLayout src s view names output i.val count.val offset.val stop.val := by
  rw [emit_domain_loop.eq_1] at run
  by_cases inside : i < count
  · rw [ite_eq_left inside] at run
    obtain ⟨boundary, mapped, run⟩ := bindOk run
    cases boundary with
    | none =>
      have eq := (Prod.mk.inj (Result.ok_injective run)).2
      exact False.elim (Nat.lt_irrefl _ (eq ▸ inside))
    | some next =>
      obtain ⟨j, added, run⟩ := bindOk run
      obtain ⟨domain, declared, block⟩ := domainStep src s view names mapped
      have jVal := nextValue added
      have hlt : i.val < count.val := inside
      have tail := emitLoopSound output count (by omega) run
      exact .step declared block (jVal ▸ tail)
  · rw [ite_eq_right inside] at run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact .done
termination_by count.val - i.val

private theorem domainSound {output count : Usize}
    (h : emit_domain src view s output count names = .ok true) :
    DomainLayout src s view names output 0 count.val 0 names.val.length := by
  unfold emit_domain at h
  obtain ⟨⟨offset, i⟩, run, h⟩ := bindOk h
  change (if i = count then ok (decide (offset = names.len)) else ok false) = .ok true at h
  split at h
  next full =>
    have eq : offset = names.len := by simpa using h
    subst offset i
    exact emitLoopSound src s view names output count (by simp) run
  next => simp at h

end Domains

private theorem emitSound {i : Usize} {node : E} {reported : E'}
    (h : check_emit src art s node a reported i = .ok true) :
    EmitMatches src art s a i node reported := by
  unfold check_emit at h
  obtain ⟨resolved, read, h⟩ := bindOk h
  rcases resolved with _ | ⟨handle, count⟩
  · simp at h
  obtain ⟨⟨actual, names⟩, projected, h⟩ := bindOk h
  obtain ⟨handles, domain⟩ := trueBranch h
  obtain rfl := handleSound handles
  exact ⟨handle, count, names, read, projected, domainSound src s _ names domain⟩

private theorem emittedOutputsSound {nodes : Slice E} {reported : Slice E'}
    (h : check_emitted_outputs src art s nodes a reported = .ok true) :
    Ordered nodes reported (EmitMatches src art s a) := by
  unfold check_emitted_outputs at h
  obtain ⟨lengths, run⟩ := matchingLengths h
  apply orderedScan (scan := check_emitted_outputs_loop src art s nodes a reported)
    (test := fun i node out => check_emit src art s node a out i)
    (fun i => by rw [check_emitted_outputs_loop.eq_1]; simp only [scanStep, row, Std.bind_assoc])
    (fun _ _ _ => emitSound src art s a) lengths (checkedEnd run)

private theorem emitsSound (h : check_emits src art s a = .ok true) :
    ∃ nodes reported, src.emits s = .ok nodes ∧ art.emits a = .ok reported ∧
      EmitsMatch src art s a nodes reported := by
  unfold check_emits at h
  obtain ⟨nodes, sourceRead, h⟩ := bindOk h
  obtain ⟨reported, artifactRead, h⟩ := bindOk h
  refine ⟨nodes, reported, sourceRead, artifactRead, ?_⟩
  cases nodes <;> cases reported <;> simp [EmitsMatch] at h ⊢
  · exact byteEq _ _ h
  · exact emittedOutputsSound src art s a h


private theorem staticTargetSound {fixed : FixedActor} {target : Target}
    (h : static_target fixed target = .ok true) : target = .Static fixed.app fixed.actor := by
  cases target with
  | Dynamic state => simp [static_target] at h
  | Static app actor =>
    obtain ⟨apps, rest⟩ := trueBranch h
    obtain ⟨actors, _⟩ := trueBranch rest
    rw [← byteEq _ _ apps, ← byteEq _ _ actors]

private theorem appendBytes {vec out : alloc.vec.Vec U8} {bytes : Slice U8}
    (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 vec bytes = .ok out) :
    out.val = vec.val ++ bytes.val := by
  unfold alloc.vec.Vec.extend_from_slice at h
  split at h
  · obtain ⟨copy, read, h⟩ := bindOk h
    obtain ⟨_, cloned, vals, _⟩ := specReturn
      (List.clone_spec (clone := core.clone.CloneU8.clone) (l := bytes.val) (fun _ _ => rfl))
    have same : copy.val = bytes.val :=
      (congrArg Subtype.val (Result.ok_injective (read.symm.trans cloned))).trans vals
    obtain rfl := Result.ok_injective h
    simpa [alloc.vec.Vec.from_val] using congrArg (fun xs => vec.val ++ xs) same
  · simp at h

private theorem qualifiedSound {stem delimiter actorName reported : Slice U8}
    (h : qualified stem delimiter actorName reported = .ok true) :
    Qualified stem delimiter.val actorName reported := by
  unfold qualified at h
  obtain ⟨base, converted, h⟩ := bindOk h
  obtain ⟨_, cloned, same⟩ := specReturn
    (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 stem (fun _ _ => rfl))
  have baseVal : base.val = stem.val := by
    rw [Result.ok_injective (converted.symm.trans cloned)]
    exact congrArg Slice.val same.symm
  obtain ⟨prefixBytes, appended, h⟩ := bindOk h
  obtain ⟨bytes, extended, h⟩ := bindOk h
  have allBytes : bytes.val = stem.val ++ delimiter.val ++ actorName.val := by
    rw [appendBytes extended, appendBytes appended, baseVal]
  have same := byteEq _ _ h
  simpa [Qualified, ← same, alloc.vec.Vec.deref, Slice.from_val] using allBytes

private theorem spawnValueSound {value : Value} {actor : Slice U8}
    (h : spawn_value value actor = .ok true) : SpawnValue value actor := by
  cases value with
  | Field field =>
    simpa [SpawnValue, Qualified, SELF, DOT, Array.val_to_slice, Array.make]
      using qualifiedSound h
  | Argument actorName index => exact byteEq _ _ h

private theorem spawnStaticSound {fixed : FixedActor} {reported : SpawnMetadata}
    (h : spawn_static fixed reported.actor reported.state reported.target = .ok true) :
    SpawnTarget (.Static fixed) reported := by
  obtain ⟨states, rest⟩ := falseBranch h
  unfold SpawnTarget
  refine ⟨byteNe states, ?_⟩
  by_cases linked : fixed.linked = true
  · rw [ite_eq_left linked] at rest ⊢
    cases target : reported.target with
    | none => simp [target] at rest
    | some value =>
      rw [target] at rest
      obtain ⟨compared, qualified⟩ := trueBranch rest
      refine ⟨congrArg some (staticTargetSound compared), ?_⟩
      simpa [NAMESPACE, Array.val_to_slice, Array.repeat_val] using qualifiedSound qualified
  · rw [ite_eq_right linked] at rest ⊢
    cases target : reported.target with
    | none =>
      have compared : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 fixed.actor
          reported.actor = .ok true := by
        simpa [target, core.option.Option.is_none] using rest
      exact ⟨rfl, byteEq _ _ compared⟩
    | some value =>
      simp [target, core.option.Option.is_none] at rest

private theorem spawnTargetSound {actor : ForeignActor} {reported : SpawnMetadata}
    (h : spawn_target actor reported = .ok true) : SpawnTarget actor reported := by
  cases actor with
  | Static fixed => exact spawnStaticSound h
  | Local binding opened value =>
    cases opened with
    | some state => simp [spawn_target] at h
    | none =>
      cases value with
      | none => simp [spawn_target] at h
      | some value =>
        obtain ⟨states, rest⟩ := trueBranch h
        cases target : reported.target with
        | none =>
          have compared : spawn_value value.source reported.actor = .ok true := by
            simpa [target, core.option.Option.is_none] using rest
          exact ⟨byteEq _ _ states, target, spawnValueSound compared⟩
        | some value =>
          simp [target, core.option.Option.is_none] at rest

private theorem spawnedSound {node : D} {reported : D'} {group index : Usize}
    (h : check_spawned src art s node a reported group index = .ok true) :
    SpawnedMatches src art s a group index node reported := by
  unfold check_spawned at h
  obtain ⟨resolved, read, h⟩ := bindOk h
  rcases resolved with _ | ⟨handle, actor⟩
  · simp at h
  obtain ⟨metadata, projected, h⟩ := bindOk h
  obtain ⟨target, handles⟩ := trueBranch h
  obtain rfl := handleSound handles
  exact ⟨actor, metadata, read, projected, spawnTargetSound target⟩

private theorem spawnSound {node : P} {reported : P'} {group : Usize}
    (h : check_spawn src art s node a reported group = .ok true) :
    SpawnMatches src art s a group node reported := by
  unfold check_spawn at h
  obtain ⟨expected, sourceRead, h⟩ := bindOk h
  obtain ⟨actual, artifactRead, h⟩ := bindOk h
  obtain ⟨names, h⟩ := falseBranch h
  obtain ⟨covenants, h⟩ := falseBranch h
  obtain ⟨lengths, run⟩ := matchingLengths h
  refine ⟨expected, actual, sourceRead, artifactRead, byteNe names, byteNe covenants, ?_⟩
  apply orderedScan (scan := check_spawn_loop src art s a group expected.outputs actual.outputs)
    (test := fun i node out => check_spawned src art s node a out group i)
    (fun i => by rw [check_spawn_loop.eq_1]; simp only [scanStep, row, Std.bind_assoc])
    (fun _ _ _ => spawnedSound src art s a) lengths (checkedEnd run)


private theorem bindingComparison (left right : Binding) :
    same_binding left right = .ok true ↔ left = right := by
  cases left <;> cases right <;> simp [same_binding]

section OpenInput

variable (inputs : Slice I) (group : Usize) (binding : Binding)

private theorem openAtIff {i : Usize} {node : I} {resolved : Option (Handle × ForeignActor)}
    (indexed : inputs.val[i.val]? = some node)
    (read : src.observed s node group .Input i = .ok resolved) (state : Slice U8) :
    OpenInputAt src s inputs group binding i state ↔
      ∃ handle value, resolved = some (handle, .Local binding (some state) value) := by
  constructor
  · rintro ⟨other, handle, value, atInput, projected⟩
    rw [indexed] at atInput
    obtain rfl := Option.some.inj atInput
    rw [read] at projected
    exact ⟨handle, value, Result.ok_injective projected⟩
  · rintro ⟨handle, value, rfl⟩
    exact ⟨node, handle, value, indexed, read⟩

/-- The suffix starting at the scan cursor supplies its first open input,
or has no input opening this binding. -/
private def OpenInputFrom (i : Usize) (result : Option (Slice U8)) : Prop :=
  match result with
  | none => ∀ j state, i.val ≤ j.val → ¬ OpenInputAt src s inputs group binding j state
  | some state => ∃ j, i.val ≤ j.val ∧ OpenInputAt src s inputs group binding j state ∧
      ∀ k other, i.val ≤ k.val → k.val < j.val → ¬ OpenInputAt src s inputs group binding k other

private theorem openLoopSound {i : Usize} {result : Option (Slice U8)}
    (run : open_input_state_loop src s group inputs binding i = .ok result) :
    OpenInputFrom src s inputs group binding i result := by
  rw [open_input_state_loop.eq_1] at run
  by_cases inside : i < inputs.len
  · rw [ite_eq_left inside] at run
    obtain ⟨node, indexed, run⟩ := bindOk run
    obtain ⟨resolved, projected, run⟩ := bindOk run
    have atInput := openAtIff src s inputs group binding (sliceIndex indexed) projected
    have advance (noneHere : ∀ state, ¬ OpenInputAt src s inputs group binding i state)
        (nextRun : (do
          let next ← i + 1#usize
          open_input_state_loop src s group inputs binding next) = .ok result) :
        OpenInputFrom src s inputs group binding i result := by
      obtain ⟨next, added, nextRun⟩ := bindOk nextRun
      have nextVal := nextValue added
      have hlt : i.val < inputs.val.length := inside
      have rest := openLoopSound nextRun
      have earlier (j : Usize) (state : Slice U8) (lower : i.val ≤ j.val)
          (later : next.val ≤ j.val → ¬ OpenInputAt src s inputs group binding j state) :
          ¬ OpenInputAt src s inputs group binding j state := by
        by_cases here : i.val = j.val
        · rw [← UScalar.eq_of_val_eq here]
          exact noneHere state
        · exact later (by omega)
      cases result with
      | none => exact fun j state lower => earlier j state lower (rest j state)
      | some state =>
        obtain ⟨j, lower, atJ, first⟩ := rest
        exact ⟨j, by omega, atJ, fun k other lower upper =>
          earlier k other lower (fun past => first k other past upper)⟩
    cases resolved with
    | none => exact advance (fun state => by rw [atInput]; simp) run
    | some pair =>
      obtain ⟨handle, actor⟩ := pair
      cases actor with
      | Static fixed => exact advance (fun state => by rw [atInput]; simp) run
      | Local candidate opened value =>
        cases opened with
        | none => exact advance (fun state => by rw [atInput]; simp) run
        | some state =>
          obtain ⟨same, compared, run⟩ := bindOk run
          cases same with
          | false =>
            have different : candidate ≠ binding := by
              intro eq
              have equal := (bindingComparison binding candidate).2 eq.symm
              rw [equal] at compared
              simp at compared
            exact advance (fun other => by rw [atInput]; simp [different]) run
          | true =>
            have finish : Result.ok (some state) = .ok result := run
            obtain rfl := (bindingComparison binding candidate).1 compared
            obtain rfl := Result.ok_injective finish
            exact ⟨i, Nat.le_refl _, (atInput state).2 ⟨handle, value, rfl⟩,
              fun _ _ low high => by omega⟩
  · rw [ite_eq_right inside] at run
    obtain rfl := Result.ok_injective run
    intro j state lower opened
    obtain ⟨node, _, _, present, _⟩ := opened
    have bound := (List.getElem?_eq_some_iff.mp present).1
    have outside : ¬ i.val < inputs.val.length := inside
    omega
termination_by inputs.val.length - i.val

private theorem firstOpenInputSound {result : Option (Slice U8)}
    (h : open_input_state src s group inputs binding = .ok result) :
    FirstOpenInput src s inputs group binding result := by
  have rest := openLoopSound src s inputs group binding h
  cases result with
  | none => exact fun j state => rest j state (by simp)
  | some state =>
    obtain ⟨j, _, opened, first⟩ := rest
    exact ⟨j, opened, fun k other upper => first k other (by simp) upper⟩

end OpenInput

private theorem valueStateSound {value : Option ActorValue} {state : Slice U8}
    (h : (match value with
      | none => ok false
      | some v => do
          let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 v.state state
          if b then ok true else ok false) = .ok true) :
    ValueState value state := by
  cases value with
  | none => simp at h
  | some v =>
    obtain ⟨states, _⟩ := trueBranch h
    exact ⟨v, rfl, byteEq _ _ states⟩

private theorem observeTargetSound {actor : ForeignActor} {inputs : Slice I} {group : Usize}
    {side : Side} {target : Target}
    (h : observe_target src s actor inputs group side target = .ok true) :
    ObserveTarget src s inputs group side actor target := by
  cases actor with
  | Static fixed => exact staticTargetSound h
  | Local binding opened value =>
    cases target with
    | Static app actor => simp [observe_target] at h
    | Dynamic state =>
      cases opened with
      | some explicit => exact byteEq _ _ h
      | none =>
        cases side with
        | Input =>
          apply valueStateSound
          cases value <;> simpa only [observe_target, bind_ok, Bool.false_eq_true, ite_false] using h
        | Output =>
          have result := h
          simp only [observe_target, bind_ok, ite_true] at result
          obtain ⟨found, read, compared⟩ := bindOk result
          have first := firstOpenInputSound src s inputs group binding read
          cases found with
          | none => exact .inr ⟨first, valueStateSound compared⟩
          | some inherited =>
            obtain rfl := byteEq _ _ compared
            exact .inl first


private theorem covenantSound {value : Value} {covenant : Covenant}
    (h : covenant_matches value covenant = .ok true) : CovenantMatches value covenant := by
  cases value <;> cases covenant <;> simp [covenant_matches, CovenantMatches] at h ⊢
  · exact byteEq _ _ h
  · exact h

private theorem observedSound {inputs : Slice I} {group index : Usize} {side : Side}
    {node : I} {reported : I'}
    (h : check_observed src art s a inputs group side index (node, reported) = .ok true) :
    ObservedMatches src art s a inputs group side index node reported := by
  unfold check_observed at h
  obtain ⟨resolved, read, h⟩ := bindOk h
  rcases resolved with _ | ⟨handle, actor⟩
  · simp at h
  obtain ⟨⟨actual, target⟩, projected, h⟩ := bindOk h
  obtain ⟨handles, targets⟩ := trueBranch h
  obtain rfl := handleSound handles
  exact ⟨handle, actor, target, read, projected, observeTargetSound src s targets⟩

private theorem observedSideSound {inputs nodes : Slice I} {reported : Slice I'}
    {group : Usize} {side : Side}
    (h : check_observed_side src art s a inputs nodes reported group side = .ok true) :
    Ordered nodes reported (ObservedMatches src art s a inputs group side) := by
  unfold check_observed_side at h
  obtain ⟨lengths, run⟩ := matchingLengths h
  apply orderedScan (scan := check_observed_side_loop src art s a inputs nodes reported group side)
    (test := fun i node out => check_observed src art s a inputs group side i (node, out))
    (fun i => by rw [check_observed_side_loop.eq_1]; simp only [scanStep, row, Std.bind_assoc])
    (fun _ _ _ => observedSound src art s a) lengths (checkedEnd run)

private theorem observeSound {node : O} {reported : O'} {group : Usize}
    (h : check_observe src art s node a reported group = .ok true) :
    ObserveMatches src art s a group node reported := by
  unfold check_observe at h
  obtain ⟨expected, sourceRead, h⟩ := bindOk h
  obtain ⟨actual, artifactRead, h⟩ := bindOk h
  obtain ⟨resolved, covenantRead, h⟩ := bindOk h
  rcases resolved with _ | ⟨expression, value⟩
  · simp at h
  obtain ⟨⟨reportedExpr, covenant⟩, covenantProjected, h⟩ := bindOk h
  obtain ⟨names, h⟩ := trueBranch h
  obtain ⟨expressions, h⟩ := trueBranch h
  obtain ⟨covenants, h⟩ := trueBranch h
  obtain ⟨inputs, outputs⟩ := trueBranch h
  have sameExpr := byteEq _ _ expressions
  refine ⟨expected, actual, expression, value, covenant, sourceRead, artifactRead,
    byteEq _ _ names, covenantRead, ?_, covenantSound covenants,
    observedSideSound src art s a inputs, observedSideSound src art s a outputs⟩
  simpa only [sameExpr] using covenantProjected

private theorem noMismatchEnd {limit : Usize} {test : Usize → Result Bool}
    {scan : Usize → Result Usize}
    (equation : ∀ i, scan i = scanStep limit test scan i)
    (h : (do let i ← scan 0#usize; if i < limit then ok (some i) else ok none) = .ok none) :
    scan 0#usize = .ok limit := by
  obtain ⟨i, run, h⟩ := bindOk h
  have atMost := (scanInterval equation (start := 0#usize) (by simp) run).1
  have atLeast : ¬ i.val < limit.val := by
    intro inside
    rw [ite_eq_left (show i < limit from inside)] at h
    simp at h
  have eq : i = limit := UScalar.eq_of_val_eq (by omega)
  simpa only [eq] using run

private theorem observesSound {nodes : Slice O} {reported : Slice O'}
    (lengths : nodes.len = reported.len)
    (h : observe_mismatch src art s a nodes reported = .ok none) :
    Ordered nodes reported (ObserveMatches src art s a) := by
  have layout (i : Usize) :
      observe_mismatch_loop src art s a nodes reported i = scanStep nodes.len
        (row nodes reported (fun j node out => check_observe src art s node a out j))
        (observe_mismatch_loop src art s a nodes reported) i := by
    rw [observe_mismatch_loop.eq_1]
    simp only [scanStep, row, Std.bind_assoc]
  exact orderedScan layout (fun _ _ _ => observeSound src art s a) lengths (noMismatchEnd layout h)

private theorem spawnsSound {nodes : Slice P} {reported : Slice P'}
    (lengths : nodes.len = reported.len)
    (h : spawn_mismatch src art s a nodes reported = .ok none) :
    Ordered nodes reported (SpawnMatches src art s a) := by
  have layout (i : Usize) :
      spawn_mismatch_loop src art s a nodes reported i = scanStep nodes.len
        (row nodes reported (fun j node out => check_spawn src art s node a out j))
        (spawn_mismatch_loop src art s a nodes reported) i := by
    rw [spawn_mismatch_loop.eq_1]
    simp only [scanStep, row, Std.bind_assoc]
  exact orderedScan layout (fun _ _ _ => spawnSound src art s a) lengths (noMismatchEnd layout h)

/-- Success of the extracted checker certifies the four ordered metadata
sections, including both sides of each observe and every spawned output. -/
theorem sound (accepted : check.interactions.check src art s a = .ok (.Ok ())) :
    Matches src art s a := by
  unfold check.interactions.check at accepted
  obtain ⟨consumes, checkedConsumes, accepted⟩ := bindOk accepted
  cases consumes with
  | false => simp at accepted
  | true =>
    obtain ⟨emits, checkedEmits, accepted⟩ := bindOk accepted
    cases emits with
    | false => simp at accepted
    | true =>
      obtain ⟨observes, sourceObserves, accepted⟩ := bindOk accepted
      obtain ⟨observeMetadata, artifactObserves, accepted⟩ := bindOk accepted
      dsimp only at accepted
      split at accepted
      next => simp at accepted
      next differentObserves =>
        have sameObserves : observes.len = observeMetadata.len :=
          UScalar.eq_of_val_eq (by simpa using differentObserves)
        obtain ⟨mismatch, observed, accepted⟩ := bindOk accepted
        cases mismatch with
        | some index => simp at accepted
        | none =>
          obtain ⟨spawns, sourceSpawns, accepted⟩ := bindOk accepted
          obtain ⟨spawnMetadata, artifactSpawns, accepted⟩ := bindOk accepted
          split at accepted
          next => simp at accepted
          next differentSpawns =>
            have sameSpawns : spawns.len = spawnMetadata.len :=
              UScalar.eq_of_val_eq (by simpa using differentSpawns)
            obtain ⟨mismatch, spawned, accepted⟩ := bindOk accepted
            cases mismatch with
            | some index => simp at accepted
            | none =>
              exact ⟨consumesSound src art s a checkedConsumes, emitsSound src art s a checkedEmits,
                ⟨observes, observeMetadata, sourceObserves, artifactObserves,
                  observesSound src art s a sameObserves observed⟩,
                ⟨spawns, spawnMetadata, sourceSpawns, artifactSpawns,
                  spawnsSound src art s a sameSpawns spawned⟩⟩

end Readers

/-- Recover the corresponding source node for an artifact position. The length
equality applies even when there are no positions to recover. -/
theorem _root_.InteractionsSpec.Ordered.artifactAt {source : Slice α} {artifact : Slice β}
    {rel : Usize → α → β → Prop} (ordered : InteractionsSpec.Ordered source artifact rel)
    {i : Usize} {reported : β} (present : artifact.val[i.val]? = some reported) :
    ∃ node, source.val[i.val]? = some node ∧ rel i node reported := by
  have inside := (List.getElem?_eq_some_iff.mp present).1
  obtain ⟨node, actual, indexed, atArtifact, matched⟩ := ordered.2 i (by simpa [ordered.1] using inside)
  rw [present] at atArtifact
  obtain rfl := Option.some.inj atArtifact
  exact ⟨node, indexed, matched⟩

private theorem domainMemberBounds
    {src : Source S Actor C E O I P D} {s : S}
    {view : core.convert.AsRef Name (Slice U8)} {names : Slice Name} {output : Usize}
    {first last start stop : Nat}
    (layout : DomainLayout src s view names output first last start stop) : first ≤ last := by
  induction layout <;> omega

/-- Each emitted name position has a source domain member and an actor in that
member's expansion. The member index is bounded by the source emit's count
when the layout comes from `EmitMatches`. -/
theorem emittedActorAt
    {src : Source S Actor C E O I P D} {s : S}
    {view : core.convert.AsRef Name (Slice U8)} {names : Slice Name} {output : Usize}
    {first last start stop position : Nat}
    (layout : DomainLayout src s view names output first last start stop)
    (lower : start ≤ position) (upper : position < stop) :
    ∃ (member : Usize) (domain : Domain Actor) (index : Nat) (actor : Actor), first ≤ member.val ∧ member.val < last ∧
      src.emit_domain s output member = .ok (some domain) ∧
      (Domain.actors domain)[index]? = some actor ∧ ActorAt src s view names position actor := by
  induction layout with
  | done => omega
  | @step i domain next last start stop declared block tail ih =>
    by_cases here : position < next
    · have inside : position - start < (Domain.actors domain).length := by
        have size := block.1
        omega
      have present : (Domain.actors domain)[position - start]? =
          some (Domain.actors domain)[position - start] := List.getElem?_eq_some_iff.mpr ⟨inside, rfl⟩
      have actorAt := block.2 _ _ present
      rw [Nat.add_sub_of_le lower] at actorAt
      have lastBound := domainMemberBounds tail
      exact ⟨i, domain, position - start, _, Nat.le_refl _, by omega, declared, present, actorAt⟩
    · obtain ⟨member, domain, index, actor, after, before, declared, present, matched⟩ :=
        ih (by omega) upper
      exact ⟨member, domain, index, actor, by omega, before, declared, present, matched⟩

end Interactions
