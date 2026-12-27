import ReaderSpec

open Aeneas Aeneas.Std Aeneas.Std.WP Validator

namespace Gate

/-! ## Proofs

Use `programCoverage` and `actorVerification` as the individual review
claims, or `programVerification` for their composition. The proofs invert
successful results and use the generated loop equations to cover every
position in the adapter's declared range.
-/

private theorem bindAccepted {α β : Type*} {r : Result α} {f : α → Result β} {x : β}
    (accepted : bind r f = .ok x) : ∃ y, r = .ok y ∧ f y = .ok x := by
  cases r using Result.cases with
  | ret y => exact ⟨y, rfl, by simpa only [bind_ok] using accepted⟩
  | vis e k => simp at accepted
  | div => simp at accepted

private theorem guardTrue {ε : Type*} {b : Bool} {bad : ε}
    {rest : Result (core.result.Result Unit ε)}
    (accepted : (if b then rest else .ok (.Err bad)) = .ok (.Ok ())) :
    b = true ∧ rest = .ok (.Ok ()) := by
  cases b <;> simp_all

private theorem guardFalse {ε : Type*} {b : Bool} {bad : ε}
    {rest : Result (core.result.Result Unit ε)}
    (accepted : (if b then .ok (.Err bad) else rest) = .ok (.Ok ())) :
    b = false ∧ rest = .ok (.Ok ()) := by
  cases b <;> simp_all

private theorem postOfOk {α : Type*} {r : Result α} {x : α} {p : α → Prop}
    (h : r = .ok x) (specification : spec r p) : p x := by
  simpa only [h, spec_ok] using specification

private theorem incrementValue {i j : Usize}
    (increment : (i + 1#usize : Result Usize) = .ok j) : j.val = i.val + 1 := by
  have arithmetic := UScalar.add_equiv i (1#usize)
  rw [increment] at arithmetic
  simpa using arithmetic.2.1

/-- A successful scan advances by one at every live position. Induct on the
distance to the position whose coverage is required. -/
private theorem coverRange (stop : Nat) (accepted : Usize → Prop) (covered : Usize → Prop)
    (step : ∀ i : Usize, i.val < stop → accepted i →
      covered i ∧ ∃ next : Usize, next.val = i.val + 1 ∧ accepted next)
    (i k : Usize) (le : i.val ≤ k.val) (lt : k.val < stop) (ok : accepted i) : covered k := by
  generalize distance : k.val - i.val = n
  induction n generalizing i with
  | zero =>
    have eq : i = k := by
      apply UScalar.eq_of_val_eq
      omega
    exact eq ▸ (step i (by omega) ok).1
  | succ n ih =>
    obtain ⟨_, next, advance, rest⟩ := step i (by omega) ok
    exact ih next (by omega) rest (by omega)

private theorem sliceIndex {α : Type*} {s : Slice α} {i : Usize} {x : α}
    (read : Slice.index_usize s i = .ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at read
  change (match s.val[i.val]? with
    | none => Result.fail .arrayOutOfBounds
    | some value => Result.ok value) = .ok x at read
  split at read <;> simp_all

private theorem bytesEqual (left right : Slice U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 left right
      ⦃ b => b = true ↔ left = right ⦄ := by
  apply core.slice.cmp.PartialEqSlice.eq_homo_spec
  intro x y
  simp [spec_ok]

private theorem contractNamesEqual (left right : Slice U8)
    (compared : core.cmp.impls.PartialEqShared.ne
      (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) left right = .ok false) :
    left = right := by
  change (do
    let same ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 left right
    Result.ok (!same)) = .ok false at compared
  obtain ⟨same, read, negated⟩ := bindAccepted compared
  exact (postOfOk read (bytesEqual left right)).mp (by simpa using negated)

section
variable {A F C Entry Input Output Auth Route Stmt Expr : Type*}
variable (reader : ast.Program A F C Entry Input Output Auth Route Stmt Expr)

/-- A successful scan has either remembered the sole match in the scanned
prefix or found none there. The invariant is indexed by position, so a second
occurrence causes rejection even if the function values are equal. -/
private theorem uniqueScan (a : A) (funcs : Slice F) (entryName : Slice U8)
    (position : Usize) (i : Usize) (found : Option Usize)
    (prefixMatches : ∀ j, j < i.val →
      (MatchesAt reader a funcs entryName j ↔ found.map (·.val) = some j))
    (foundBefore : ∀ k ∈ found, (k : Usize).val < i.val ∧ k.val < funcs.val.length)
    (accepted : check.matching.unique_loop reader a entryName funcs found i = .ok (some position)) :
    ∀ j, MatchesAt reader a funcs entryName j ↔ j = position.val := by
  generalize distance : funcs.val.length - i.val = n
  induction n generalizing i found with
  | zero =>
    have done : ¬ i < funcs.len := by
      change ¬ i.val < funcs.val.length
      omega
    rw [check.matching.unique_loop.eq_def, ite_eq_right done] at accepted
    have hf := Result.ok_injective accepted
    subst found
    have hp := foundBefore position (by simp)
    intro j
    by_cases before : j < i.val
    · simpa [eq_comm] using prefixMatches j before
    · constructor
      · rintro ⟨target, atIndex, _, _⟩
        obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp atIndex
        have beforeEnd : funcs.val.length ≤ i.val := by omega
        omega
      · intro h
        exact (before (h.symm ▸ hp.1)).elim
  | succ n ih =>
    have hi : i.val < funcs.val.length := by omega
    rw [check.matching.unique_loop.eq_def, ite_eq_left (show i < funcs.len from hi)] at accepted
    obtain ⟨target, readTarget, accepted⟩ := bindAccepted accepted
    obtain ⟨entrypoint, readEntry, accepted⟩ := bindAccepted accepted
    have atIndex := sliceIndex readTarget
    have matchesHere :
        MatchesAt reader a funcs entryName i.val ↔
          entrypoint = true ∧ reader.func_name a target = .ok entryName := by
      simp [MatchesAt, atIndex, readEntry]
    have continueWith (nextFound : Option Usize)
        (oldMatches : ∀ j, j < i.val → (MatchesAt reader a funcs entryName j ↔
          nextFound.map (·.val) = some j))
        (here : MatchesAt reader a funcs entryName i.val ↔
          nextFound.map (·.val) = some i.val)
        (beforeNext : ∀ k ∈ nextFound, (k : Usize).val ≤ i.val ∧ k.val < funcs.val.length)
        (rest : (do
          let next ← i + 1#usize
          check.matching.unique_loop reader a entryName funcs nextFound next) =
            .ok (some position)) :
        ∀ j, MatchesAt reader a funcs entryName j ↔ j = position.val := by
      obtain ⟨next, increment, rest⟩ := bindAccepted rest
      have advance := incrementValue increment
      apply ih next nextFound ?_ ?_ rest (by omega)
      · intro j hj
        by_cases past : j < i.val
        · exact oldMatches j past
        · have same : j = i.val := by omega
          simpa only [same] using here
      · intro k hk
        obtain ⟨before, live⟩ := beforeNext k hk
        exact ⟨by omega, live⟩
    have skip (noMatch : ¬ MatchesAt reader a funcs entryName i.val)
        (rest : (do
          let next ← i + 1#usize
          check.matching.unique_loop reader a entryName funcs found next) =
            .ok (some position)) :
        ∀ j, MatchesAt reader a funcs entryName j ↔ j = position.val := by
      apply continueWith found prefixMatches ?_ ?_ rest
      · have notHere : found.map (·.val) ≠ some i.val := by
          cases found with
          | none => simp
          | some k =>
            have hk := foundBefore k (by simp)
            simp
            omega
        simp [noMatch, notHere]
      · intro k hk
        obtain ⟨before, live⟩ := foundBefore k hk
        exact ⟨Nat.le_of_lt before, live⟩
    cases entrypoint with
    | false => exact skip (by simp [matchesHere]) accepted
    | true =>
      obtain ⟨targetName, readName, accepted⟩ := bindAccepted accepted
      obtain ⟨same, compared, accepted⟩ := bindAccepted accepted
      have comparison := postOfOk compared (bytesEqual targetName entryName)
      cases same with
      | false =>
        simp only [Bool.false_eq_true, false_iff] at comparison
        exact skip (by simp [matchesHere, readName, comparison]) accepted
      | true =>
        cases found with
        | some old => simp at accepted
        | none =>
          apply continueWith (some i) ?_ ?_ ?_ accepted
          · intro j hj
            have distinct : i.val ≠ j := by omega
            simpa [distinct] using prefixMatches j hj
          · simp [matchesHere, readName, comparison.mp rfl]
          · intro k hk
            have same : k = i := by simpa using hk.symm
            subst k
            exact ⟨Nat.le_refl _, hi⟩

/-- A reported match identifies the only entrypoint carrying this name. -/
theorem uniqueMatch (a : A) (sil : C) (entryName : Slice U8) (position : Usize)
    (accepted : check.matching.unique reader a sil entryName = .ok (some position)) :
    ∃ funcs target, reader.funcs a sil = .ok funcs ∧
      UniqueTarget reader a funcs entryName position target := by
  unfold check.matching.unique at accepted
  obtain ⟨funcs, read, scan⟩ := bindAccepted accepted
  have unique := uniqueScan reader a funcs entryName position 0#usize none
    (by simp) (by simp) scan
  obtain ⟨target, atIndex, _, _⟩ := (unique position.val).mpr rfl
  exact ⟨funcs, target, read, atIndex, unique⟩

/-- The count loop reads each function in the remaining suffix and adds one
exactly when the reader identifies an entrypoint. -/
private theorem countScan (a : A) (funcs : Slice F) (i total count : Usize)
    (flags : F → Bool)
    (reads : ∀ f b, reader.entrypoint a f = .ok b → flags f = b)
    (accepted : check.matching.count_loop reader a funcs total i = .ok count) :
    (∀ f ∈ funcs.val.drop i.val, reader.entrypoint a f = .ok (flags f)) ∧
      total.val + (funcs.val.drop i.val).countP flags = count.val := by
  generalize distance : funcs.val.length - i.val = n
  induction n generalizing i total with
  | zero =>
    have done : funcs.val.length ≤ i.val := by omega
    rw [check.matching.count_loop.eq_def, ite_eq_right (show ¬ i < funcs.len from by
      change ¬ i.val < funcs.val.length
      omega)] at accepted
    simp [List.drop_eq_nil_of_le done, Result.ok_injective accepted]
  | succ n ih =>
    have hi : i.val < funcs.val.length := by omega
    rw [check.matching.count_loop.eq_def, ite_eq_left (show i < funcs.len from hi)] at accepted
    obtain ⟨f, readFunction, h⟩ := bindAccepted accepted
    obtain ⟨entrypoint, readEntrypoint, h⟩ := bindAccepted h
    obtain ⟨nextTotal, update, h⟩ := bindAccepted h
    obtain ⟨next, increment, h⟩ := bindAccepted h
    have advanced := incrementValue increment
    have flag := reads f entrypoint readEntrypoint
    have added : nextTotal.val = total.val + (if flags f then 1 else 0) := by
      cases entrypoint
      · simp [flag, Result.ok_injective update]
      · simpa [flag] using incrementValue update
    obtain ⟨suffixReads, suffixCount⟩ := ih next nextTotal h (by omega)
    have atIndex : funcs.val[i.val] = f := by
      simpa [List.getElem?_eq_getElem hi] using sliceIndex readFunction
    rw [List.drop_eq_getElem_cons hi, atIndex, ← advanced, List.countP_cons]
    refine ⟨?_, by omega⟩
    intro target inSuffix
    rcases List.mem_cons.mp inSuffix with rfl | later
    · simpa only [flag] using readEntrypoint
    · exact suffixReads target later

/-- A successful count equals the number of target entrypoints. Its result
includes the reader's flags for all function positions in the contract. -/
theorem countEntrypoints (a : A) (sil : C) (count : Usize)
    (accepted : check.matching.count reader a sil = .ok count) :
    EntrypointCount reader a sil count.val := by
  unfold check.matching.count at accepted
  obtain ⟨funcs, funcsRead, scan⟩ := bindAccepted accepted
  let flags (f : F) : Bool := match (reader.entrypoint a f).match with
    | .ok b => b
    | _ => false
  have reads (f : F) (b : Bool) (h : reader.entrypoint a f = .ok b) : flags f = b := by
    simp [flags, h]
  have summary := countScan reader a funcs 0#usize 0#usize count flags reads scan
  exact ⟨funcs, flags, funcsRead, by simpa using summary⟩

end

section
variable {A Segment F C Entry Input Output Auth Route Stmt Expr M Id Err Resolved Binding Compiled :
  Type*}
variable (syntaxApi : check.successor.Syntax A Segment F C Entry Input Output Auth Route Stmt Expr)
  (dispatch : check.bus.Dispatch M Auth Id Err Entry Resolved)
  (bounds : ast.Bounds Resolved) (routes : check.successor.ResolvedRoutes Resolved Route Id Binding)
  (contracts : check.Contracts Compiled C Id Err)

/-- Every declared actor in the selected application was found and its
retained contract passed the actor checker. The program-wide role check
also returned success. -/
theorem programCoverage (a : A) (model : M) (compiled : Compiled)
    (accepted : check.program syntaxApi dispatch bounds routes contracts a model compiled =
      .ok (.Ok ())) :
    check.roles.check syntaxApi.astProgramInst.SourceInst dispatch.ModelInst a model =
      .ok (.Ok ()) ∧
    ∃ app, dispatch.ModelInst.app model = .ok app ∧
      CoversActors syntaxApi dispatch bounds routes contracts a model compiled app := by
  unfold check.program at accepted
  obtain ⟨roleResult, roles, rest⟩ := bindAccepted accepted
  cases roleResult with
  | Err issue => simp at rest
  | Ok success =>
    cases success
    obtain ⟨app, appRead, loop⟩ := bindAccepted rest
    refine ⟨roles, app, appRead, ?_⟩
    intro k hk
    apply coverRange app.actor_count.val
      (fun i => check.program_loop syntaxApi dispatch bounds routes contracts a model compiled
        app.actor_count i = .ok (.Ok ())) _ ?_ 0#usize k (by simp) hk loop
    intro i hi h
    rw [check.program_loop.eq_1, ite_eq_left (show i < app.actor_count from hi)] at h
    obtain ⟨selection, actorRead, h⟩ := bindAccepted h
    cases selection with
    | none => simp at h
    | some pair =>
      obtain ⟨id, label⟩ := pair
      obtain ⟨contractResult, contractRead, h⟩ := bindAccepted h
      cases contractResult with
      | Err e => simp at h
      | Ok sil =>
        obtain ⟨actorResult, actorCheck, h⟩ := bindAccepted h
        cases actorResult with
        | Err e => simp at h
        | Ok success =>
          cases success
          obtain ⟨next, increment, h⟩ := bindAccepted h
          exact ⟨⟨id, label, sil, actorRead, contractRead, actorCheck⟩,
            next, incrementValue increment, h⟩

/-- Actor acceptance establishes the contract name and entrypoint count
and covers all positions in the source entry slice returned for that actor. -/
theorem actorCoverage (a : A) (model : M) (id : Id) (sil : C)
    (accepted : check.actor syntaxApi dispatch bounds routes a model id sil = .ok (.Ok ())) :
    ∃ entries, dispatch.ModelInst.entries model id = .ok (.Ok entries) ∧
      ActorHeaderMatches syntaxApi dispatch a model id sil entries ∧
      CoversEntries syntaxApi dispatch bounds routes a model id sil entries := by
  unfold check.actor at accepted
  obtain ⟨entryResult, entriesRead, rest⟩ := bindAccepted accepted
  cases entryResult with
  | Err e => simp at rest
  | Ok entries =>
    obtain ⟨display, displayRead, rest⟩ := bindAccepted rest
    cases display with
    | none => simp at rest
    | some display =>
      obtain ⟨contractName, contractRead, rest⟩ := bindAccepted rest
      obtain ⟨different, compared, rest⟩ := bindAccepted rest
      obtain ⟨equalNames, rest⟩ := guardFalse rest
      have nameEq := contractNamesEqual display contractName (equalNames ▸ compared)
      obtain ⟨count, countRead, rest⟩ := bindAccepted rest
      obtain ⟨sameCount, rest⟩ := guardFalse rest
      have countEq : entries.len = count := by simpa using sameCount
      refine ⟨entries, entriesRead, ⟨⟨display, displayRead, nameEq.symm ▸ contractRead⟩, ?_⟩, ?_⟩
      · rw [show entries.val.length = count.val from congrArg UScalar.val countEq]
        exact countEntrypoints syntaxApi.astProgramInst a sil count countRead
      intro k hk
      apply coverRange entries.val.length
        (fun i => check.actor_loop syntaxApi dispatch bounds routes a model id sil entries i =
          .ok (.Ok ())) _ ?_ 0#usize k (by simp) hk rest
      intro i hi h
      rw [check.actor_loop.eq_1, ite_eq_left (show i < entries.len from hi)] at h
      obtain ⟨result, entryCheck, h⟩ := bindAccepted h
      cases result with
      | Err e => simp at h
      | Ok success =>
        cases success
        obtain ⟨next, increment, h⟩ := bindAccepted h
        exact ⟨entryCheck, next, incrementValue increment, h⟩

/-- The accepted entry has one matching target position, a resolved entry
and authored body, and successful results from all eight checks. -/
theorem entryVerification (a : A) (model : M) (id : Id) (sil : C)
    (entries : Slice Entry) (index : Usize)
    (accepted : check.check_entry syntaxApi dispatch bounds routes a model id entries index sil =
      .ok (.Ok ())) :
    EntryVerified syntaxApi dispatch bounds routes a model id sil entries index := by
  unfold check.check_entry at accepted
  obtain ⟨source, sourceRead, h⟩ := bindAccepted accepted
  obtain ⟨entryName, nameRead, h⟩ := bindAccepted h
  obtain ⟨matchResult, matchRead, h⟩ := bindAccepted h
  cases matchResult with
  | none => simp at h
  | some position =>
    obtain ⟨funcs, funcsRead, h⟩ := bindAccepted h
    obtain ⟨target, targetRead, h⟩ := bindAccepted h
    obtain ⟨matchingFuncs, matchingTarget, matchingRead, unique, onlyMatch⟩ :=
      uniqueMatch syntaxApi.astProgramInst a sil entryName position matchRead
    have sameFuncs := Result.ok_injective (funcsRead.symm.trans matchingRead)
    subst matchingFuncs
    have sameTarget := Option.some.inj ((sliceIndex targetRead).symm.trans unique)
    subst matchingTarget
    obtain ⟨resolvedResult, resolvedRead, h⟩ := bindAccepted h
    cases resolvedResult with
    | Err e => simp at h
    | Ok resolved =>
      obtain ⟨⟨owner, slot⟩, idRead, h⟩ := bindAccepted h
      obtain ⟨differentOwner, ownerCompared, h⟩ := bindAccepted h
      obtain ⟨sameOwner, h⟩ := guardFalse h
      obtain ⟨sameSlot, h⟩ := guardFalse h
      have slotEq : slot = index := by simpa using sameSlot
      obtain ⟨authoredResult, authoredRead, h⟩ := bindAccepted h
      cases authoredResult with
      | none => simp at h
      | some authored =>
        obtain ⟨bus, busRead, h⟩ := bindAccepted h
        obtain ⟨busPass, h⟩ := guardTrue h
        obtain ⟨successor, successorRead, h⟩ := bindAccepted h
        obtain ⟨supported, h⟩ := guardFalse h
        have successorPass : successor = some () := by
          cases successor with
          | none => simp [core.option.Option.is_none] at supported
          | some value => cases value; rfl
        obtain ⟨hasBus, hasBusRead, h⟩ := bindAccepted h
        obtain ⟨expression, expressionRead, h⟩ := bindAccepted h
        obtain ⟨expressionPass, h⟩ := guardTrue h
        obtain ⟨peers, peersRead, h⟩ := bindAccepted h
        obtain ⟨peersPass, h⟩ := guardTrue h
        obtain ⟨firstDelegate, delegateRead, h⟩ := bindAccepted h
        obtain ⟨groups, groupsRead, h⟩ := bindAccepted h
        obtain ⟨groupsPass, h⟩ := guardTrue h
        obtain ⟨delegate, delegateCheck, h⟩ := bindAccepted h
        obtain ⟨delegatePass, h⟩ := guardTrue h
        obtain ⟨outputs, outputsRead, h⟩ := bindAccepted h
        obtain ⟨outputsPass, h⟩ := guardTrue h
        obtain ⟨body, bodyRead, h⟩ := bindAccepted h
        obtain ⟨rule5, rule5Read, h⟩ := bindAccepted h
        have rule5Pass := (guardTrue h).1
        refine ⟨source, entryName, funcs, position, target, resolved, owner, authored,
          sliceIndex sourceRead, nameRead, funcsRead, ⟨unique, onlyMatch⟩, resolvedRead,
          slotEq ▸ idRead, sameOwner ▸ ownerCompared, authoredRead, ?_⟩
        exact {
          bus := busPass ▸ busRead
          successor := successorPass ▸ successorRead
          expression := ⟨hasBus, hasBusRead, expressionPass ▸ expressionRead⟩
          peers := peersPass ▸ peersRead
          groups := ⟨firstDelegate, delegateRead, groupsPass ▸ groupsRead⟩
          delegate := delegatePass ▸ delegateCheck
          outputs := outputsPass ▸ outputsRead
          rule5 := ⟨body, bodyRead, rule5Pass ▸ rule5Read⟩
        }

/-- Every source entry of an accepted actor has a unique target entrypoint
and passes all of the entry checks. -/
theorem actorVerification (a : A) (model : M) (id : Id) (sil : C)
    (accepted : check.actor syntaxApi dispatch bounds routes a model id sil = .ok (.Ok ())) :
    ∃ entries, dispatch.ModelInst.entries model id = .ok (.Ok entries) ∧
      ActorHeaderMatches syntaxApi dispatch a model id sil entries ∧
      ∀ i : Usize, i.val < entries.val.length →
        EntryVerified syntaxApi dispatch bounds routes a model id sil entries i := by
  obtain ⟨entries, read, header, covered⟩ := actorCoverage syntaxApi dispatch bounds routes a model id
    sil accepted
  exact ⟨entries, read, header, fun i hi =>
    entryVerification syntaxApi dispatch bounds routes a model id sil entries i (covered i hi)⟩

/-- The program passed the role check. Each declared actor has an accepted
retained contract, and each source entry has a unique target that passed
all eight checks. -/
theorem programVerification (a : A) (model : M) (compiled : Compiled)
    (accepted : check.program syntaxApi dispatch bounds routes contracts a model compiled =
      .ok (.Ok ())) :
    check.roles.check syntaxApi.astProgramInst.SourceInst dispatch.ModelInst a model =
      .ok (.Ok ()) ∧
    ∃ app, dispatch.ModelInst.app model = .ok app ∧
      ∀ i : Usize, i.val < app.actor_count.val →
        ∃ id label sil entries,
          dispatch.ModelInst.actor model i = .ok (some (id, label)) ∧
          contracts.contract compiled id = .ok (.Ok sil) ∧
          check.actor syntaxApi dispatch bounds routes a model id sil = .ok (.Ok ()) ∧
          dispatch.ModelInst.entries model id = .ok (.Ok entries) ∧
          ActorHeaderMatches syntaxApi dispatch a model id sil entries ∧
          ∀ j : Usize, j.val < entries.val.length →
            EntryVerified syntaxApi dispatch bounds routes a model id sil entries j := by
  obtain ⟨roles, app, readApp, actors⟩ :=
    programCoverage syntaxApi dispatch bounds routes contracts a model compiled accepted
  refine ⟨roles, app, readApp, ?_⟩
  intro i hi
  obtain ⟨id, label, sil, readActor, readContract, actorAccepted⟩ := actors i hi
  obtain ⟨entries, readEntries, header, verified⟩ :=
    actorVerification syntaxApi dispatch bounds routes a model id sil actorAccepted
  exact ⟨id, label, sil, entries, readActor, readContract, actorAccepted, readEntries, header, verified⟩

end

end Gate
