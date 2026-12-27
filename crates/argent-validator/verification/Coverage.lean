import Semantics

/-!
Coverage relates the source, model, and artifact reader results used by the
extracted validator. The delegate agreement includes the common end ordinal.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Validator

namespace Coverage

variable {A Entry Input Output Auth Route S E M Id Err EntryModel T Actor : Type*}
variable (sourceApi : ast.Source A Entry Input Output Auth Route S E)
variable (modelApi : check.Model M Id Err Entry EntryModel)
variable (artifactApi : check.coverage.Artifact T Actor)

private theorem bindOk {m : Result α} {f : α → Result β} {y : β}
    (h : Aeneas.Std.bind m f = .ok y) : ∃ x, m = .ok x ∧ f x = .ok y := by
  cases m <;> simp_all

private theorem specReturn {m : Result α} {p : α → Prop} (h : m ⦃ x => p x ⦄) :
    ∃ x, m = .ok x ∧ p x := by
  cases m <;> simp_all

private theorem addOne {i next : Usize} (h : (i + 1#usize : Result Usize) = .ok next) :
    next.val = i.val + 1 := by
  change UScalar.tryMk .Usize (i.val + (1#usize).val) = .ok next at h
  unfold UScalar.tryMk UScalar.tryMkOpt at h
  split at h
  · simp only [Result.ofOption, Result.ok.injEq] at h
    rw [← h]
    simp
  · simp [Result.ofOption] at h

private theorem byteEqSpec (left right : Slice U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 left right
      ⦃ b => b = true ↔ left = right ⦄ :=
  core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 left right
    (fun _ _ => by simp [spec_ok])

private theorem byteEq {left right : Slice U8}
    (h : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 left right = .ok true) :
    left = right := by
  have spec := byteEqSpec left right
  rw [h, spec_ok] at spec
  exact spec.mp rfl

private theorem appNameEq {left right : Slice U8}
    (h : core.cmp.impls.PartialEqShared.ne
      (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) left right = .ok false) :
    left = right := by
  have spec := core.cmp.PartialEq.ne.trait_default.spec
    (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) left right (byteEqSpec left right)
  change core.cmp.PartialEq.ne.trait_default
    (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) left right = .ok false at h
  rw [h, spec_ok] at spec
  by_contra different
  have impossible : (false : Bool) = true := spec.mpr different
  contradiction

private theorem kindEq {left right : ast.Kind}
    (h : core.cmp.PartialEq.ne.trait_default ast.Kind.Insts.CoreCmpPartialEqKind
      left right = .ok false) : left = right := by
  cases left <;> cases right <;> first
  | rfl
  | simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      ast.Kind.Insts.CoreCmpPartialEqKind.eq, ast.Kind.read_discriminant] at h

-- Each successful recursive step increments the ordinal without overflow.
private theorem delegatesSound (model : M) (id : Id) (artifact : T) (target : Actor)
    (start : Usize)
    (h : check.coverage.delegates_loop modelApi artifactApi model id artifact target start =
      .ok true) : DelegatesMatch modelApi artifactApi model id artifact target start := by
  generalize distanceEq : Usize.max - start.val = distance
  induction distance using Nat.strong_induction_on generalizing start with
  | ind distance ih =>
    rw [check.coverage.delegates_loop.eq_1] at h
    obtain ⟨expected, readExpected, h⟩ := bindOk h
    obtain ⟨actual, readActual, h⟩ := bindOk h
    cases expected with
    | none =>
      cases actual with
      | none =>
        exact ⟨start, le_rfl, readExpected, readActual, fun i lo hi =>
          (not_lt_of_ge lo hi).elim⟩
      | some _ => simp at h
    | some expected =>
      obtain ⟨owner, entryName⟩ := expected
      cases actual with
      | none => simp at h
      | some actual =>
        obtain ⟨reported, entry⟩ := actual
        obtain ⟨sameOwner, comparedOwner, h⟩ := bindOk h
        split at h
        · rename_i yesOwner
          rw [yesOwner] at comparedOwner
          have ownerEq := byteEq comparedOwner
          obtain ⟨sameName, comparedName, h⟩ := bindOk h
          split at h
          · rename_i yesName
            rw [yesName] at comparedName
            have nameEq := byteEq comparedName
            obtain ⟨next, incremented, h⟩ := bindOk h
            have nextVal := addOne incremented
            have bounded : next.val ≤ Usize.max := by scalar_tac
            obtain ⟨stop, lo, modelEnd, artifactEnd, tail⟩ :=
              ih (Usize.max - next.val) (by omega) next h rfl
            refine ⟨stop, ?_, modelEnd, artifactEnd, ?_⟩
            · change start.val ≤ stop.val
              change next.val ≤ stop.val at lo
              omega
            · intro i low high
              by_cases same : i = start
              · subst i
                exact ⟨(owner, entryName), readExpected, by simpa [ownerEq, nameEq] using readActual⟩
              · apply tail i _ high
                change next.val ≤ i.val
                change start.val ≤ i.val at low
                have different : i.val ≠ start.val := fun h => same (UScalar.eq_of_val_eq h)
                omega
          · simp at h
        · simp at h

private theorem mismatchSound (a : A) (entries : Slice Entry) (artifact : T) (target : Actor)
    (i : Usize) (j : Nat) (inBounds : j < entries.val.length) (remaining : i.val ≤ j)
    (h : check.coverage.mismatch_loop sourceApi artifactApi a entries artifact target i =
      .ok none) : EntryMatches sourceApi artifactApi a entries.val[j] artifact target := by
  generalize distanceEq : j - i.val = distance
  induction distance using Nat.strong_induction_on generalizing i with
  | ind distance ih =>
    have hi : i < entries.len := by change i.val < entries.val.length; omega
    rw [check.coverage.mismatch_loop.eq_1, ite_eq_left hi] at h
    obtain ⟨entry, indexed, h⟩ := bindOk h
    obtain ⟨entryName, readName, h⟩ := bindOk h
    obtain ⟨reported, readKind, h⟩ := bindOk h
    cases reported with
    | none => simp at h
    | some reported =>
      obtain ⟨kind, readSourceKind, h⟩ := bindOk h
      obtain ⟨different, compared, h⟩ := bindOk h
      cases different with
      | true => simp at h
      | false =>
        by_cases atEntry : i.val = j
        · obtain ⟨element, read, elemEq⟩ := specReturn (Slice.index_usize_spec entries i hi)
          have entryEq : entry = entries.val[j] := by
            rw [Result.ok_injective (indexed.symm.trans read), elemEq]
            simp only [atEntry]
          subst entry
          rw [kindEq compared] at readKind
          exact ⟨entryName, kind, readName, readSourceKind, readKind⟩
        · obtain ⟨next, incremented, h⟩ := bindOk h
          have nextVal := addOne incremented
          exact ih (j - next.val) (by omega) next (by omega) h rfl

/-- A successful per-actor check establishes coverage at its selected index. -/
theorem actorSound (a : A) (model : M) (artifact : T) (index : Usize)
    (h : check.coverage.actor sourceApi modelApi artifactApi a model artifact index = .ok (.Ok ())) :
    ActorCovered sourceApi modelApi artifactApi a model artifact index := by
  unfold check.coverage.actor at h
  obtain ⟨selected, readActor, h⟩ := bindOk h
  cases selected with
  | none => simp at h
  | some selected =>
    obtain ⟨id, actorName⟩ := selected
    obtain ⟨entries, readEntries, h⟩ := bindOk h
    cases entries with
    | Err _ => simp at h
    | Ok entries =>
      obtain ⟨target, readTarget, h⟩ := bindOk h
      cases target with
      | none => simp at h
      | some target =>
        obtain ⟨count, readCount, h⟩ := bindOk h
        dsimp only at h
        split at h
        · simp at h
        rename_i countsAgree
        have countEq : count = entries.len := UScalar.eq_of_val_eq (by simpa using countsAgree)
        subst count
        obtain ⟨delegates, readDelegates, h⟩ := bindOk h
        cases delegates with
        | false => simp at h
        | true =>
          have agree := delegatesSound modelApi artifactApi model id artifact target 0#usize readDelegates
          obtain ⟨bad, mismatch, h⟩ := bindOk h
          cases bad with
          | none =>
            refine ⟨id, actorName, entries, target, readActor, readEntries, readTarget, readCount, ?_, agree⟩
            intro entry member
            obtain ⟨j, inBounds, rfl⟩ := List.mem_iff_getElem.mp member
            exact mismatchSound sourceApi artifactApi a entries artifact target 0#usize j inBounds
              (by simp) mismatch
          | some _ =>
            obtain ⟨_, _, h⟩ := bindOk h
            obtain ⟨_, _, h⟩ := bindOk h
            simp at h

private theorem checkLoopSound (a : A) (model : M) (artifact : T) (count start index : Usize)
    (low : start.val ≤ index.val) (high : index < count)
    (h : check.coverage.check_loop sourceApi modelApi artifactApi a model artifact count start =
      .ok (.Ok ())) : ActorCovered sourceApi modelApi artifactApi a model artifact index := by
  have highVal : index.val < count.val := high
  generalize distanceEq : index.val - start.val = distance
  induction distance using Nat.strong_induction_on generalizing start with
  | ind distance ih =>
    have more : start < count := by change start.val < count.val; omega
    rw [check.coverage.check_loop.eq_1, ite_eq_left more] at h
    obtain ⟨actorResult, readActor, h⟩ := bindOk h
    cases actorResult with
    | Err _ => simp at h
    | Ok accepted =>
      cases accepted
      by_cases here : start.val = index.val
      · obtain rfl := UScalar.eq_of_val_eq here
        exact actorSound sourceApi modelApi artifactApi a model artifact start readActor
      · obtain ⟨next, incremented, h⟩ := bindOk h
        have nextVal := addOne incremented
        exact ih (index.val - next.val) (by omega) next (by omega) h rfl

/-- A successful coverage check establishes equal app names, lineage flags,
and actor counts, and covers every source actor selected by index. -/
theorem sound (a : A) (model : M) (artifact : T)
    (h : check.coverage.check sourceApi modelApi artifactApi a model artifact = .ok (.Ok ())) :
    ∃ app, modelApi.app model = .ok app ∧ artifactApi.app artifact = .ok app ∧
      ∀ index : Usize, index < app.actor_count →
        ActorCovered sourceApi modelApi artifactApi a model artifact index := by
  unfold check.coverage.check at h
  obtain ⟨expected, readExpected, h⟩ := bindOk h
  obtain ⟨actual, readActual, h⟩ := bindOk h
  obtain ⟨different, compared, h⟩ := bindOk h
  cases different with
  | true => simp at h
  | false =>
    have nameEq := appNameEq compared
    simp only [Bool.false_eq_true, ite_false] at h
    split at h
    · simp at h
    rename_i lineageAgree
    split at h
    · simp at h
    rename_i countAgree
    have lineageEq : actual.open_lineage = expected.open_lineage := by simpa using lineageAgree
    have countEq : actual.actor_count = expected.actor_count := UScalar.eq_of_val_eq (by simpa using countAgree)
    have same : actual = expected := by
      cases actual
      cases expected
      simp_all
    rw [same] at readActual
    refine ⟨expected, readExpected, readActual, ?_⟩
    intro index high
    exact checkLoopSound sourceApi modelApi artifactApi a model artifact expected.actor_count
      0#usize index (by simp) high h

end Coverage
