import AccessSpec
import ReaderProof

open Aeneas Aeneas.Std Validator ReaderProof AccessSpec
open Validator.check.access
open Validator.check.terms (Tree Kind)
open Validator.check.access.range (covenant_slot input_slot offset checked_index check_dispatch_input)

namespace Access

variable {A T S E : Type} {a : A} {tree : Tree A T S E}
variable {api : check.access.Syntax A T S E}

/- Invert one successful reader operation, preserving the exact value read. -/
local macro "readStep " h:ident " as " value:rcasesPat ", " eq:ident : tactic =>
  `(tactic| (obtain ⟨$value, $eq, next⟩ := bindOk $h; clear $h:ident; rename' next => $h:ident; try dsimp only at $h:ident))

local macro "readSome " h:ident " as " value:ident ", " eq:ident : tactic =>
  `(tactic| (
    readStep $h as result, $eq
    cases result
    case none => simp at $h:ident
    case' some $value:ident => try dsimp only at $h:ident))

local macro "readTrue " h:ident " as " eq:ident : tactic =>
  `(tactic| (
    readStep $h as flag, $eq
    cases flag
    case false => simp at $h:ident
    case' true => try simp only [↓reduceIte] at $h:ident))

private theorem acceptedIf {p : Prop} [Decidable p] {next : Result (Option α)} {x : α}
    (h : (if p then next else .ok none) = .ok (some x)) : p ∧ next = .ok (some x) := by
  by_cases hp : p <;> simp_all

private theorem trueIf {p : Prop} [Decidable p] {next : Result Bool}
    (h : (if p then next else .ok false) = .ok true) : p ∧ next = .ok true := by
  by_cases hp : p <;> simp_all

private theorem getSome {s : Slice α} {i : Usize} {x : α}
    (h : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) s i = .ok (some x)) :
    s.val[i.val]? = some x := by
  simpa [core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
    core.slice.index.Usize.get] using h

private theorem addUnsigned {i n j : Usize} (h : (i + n : Result Usize) = .ok j) :
    j.val = i.val + n.val := by
  change UScalar.add i n = _ at h
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at h
  split at h
  · have eq := Result.ok_injective h
    subst j
    simp
  · simp [Result.ofOption] at h

private theorem addSigned {i n j : I64} (h : (i + n : Result I64) = .ok j) :
    j.val = i.val + n.val := by
  change IScalar.add i n = _ at h
  unfold IScalar.add IScalar.tryMk IScalar.tryMkOpt at h
  split at h
  · have eq := Result.ok_injective h
    subst j
    simp
  · simp [Result.ofOption] at h

private theorem positionalSound {e child : E} {i : Usize}
    (h : positional tree a e i = .ok (some child)) : Child tree a e i child := by
  unfold positional at h
  readStep h as answer, read
  rcases answer with _ | ⟨label, actual⟩
  · simp at h
  simp only [core.slice.Slice.is_empty, bind_ok, decide_eq_true_eq] at h
  obtain ⟨empty, matched⟩ := acceptedIf h
  have eq : actual = child := Option.some.inj (Result.ok_injective matched)
  subst actual
  exact ⟨label, read, by simpa using empty⟩

private theorem callSound {e : E} {label : Slice U8} {arity : Usize}
    (h : call tree a e label arity = .ok true) : Named tree a e .Call arity (bytes label) := by
  unfold call at h
  readStep h as head, read
  have kind : head.kind = .Call := by
    cases hk : head.kind <;> simp_all [bind_ok]
  simp only [kind, bind_ok, ↓reduceIte] at h
  obtain ⟨ha, same⟩ := trueIf h
  exact ⟨head, read, kind, ha, congrArg bytes (byteEq _ _ same)⟩

private theorem identSound {e : E} {label : Slice U8}
    (h : ident tree a e label = .ok true) : Named tree a e .Ident 0#usize (bytes label) := by
  unfold ident at h
  readStep h as head, read
  have kind : head.kind = .Ident := by
    cases hk : head.kind <;> simp_all [bind_ok]
  simp only [kind, bind_ok, ↓reduceIte] at h
  obtain ⟨arity, same⟩ := trueIf h
  exact ⟨head, read, kind, arity, congrArg bytes (byteEq _ _ same)⟩

private theorem childIdentSound {parent : E} {i : Usize} {label : Slice U8}
    (h : child_ident tree a parent i label = .ok true) :
    ∃ e, Child tree a parent i e ∧ Named tree a e .Ident 0#usize (bytes label) := by
  unfold child_ident at h
  readStep h as answer, read
  cases answer with
  | none => simp at h
  | some child => exact ⟨child, positionalSound read, identSound h⟩

private theorem indexedSound {e handle index : E}
    (h : indexed tree a e = .ok (some (handle, index))) :
    Shape tree a e .Index 2#usize ∧ Child tree a e 0#usize handle ∧
      Child tree a e 1#usize index := by
  unfold indexed at h
  readStep h as head, read
  have kind : head.kind = .Index := by
    cases hk : head.kind <;> simp_all [bind_ok]
  simp only [kind, bind_ok, ↓reduceIte, decide_eq_true_eq] at h
  obtain ⟨arity, h⟩ := acceptedIf h
  readStep h as first, readFirst
  cases first with
  | none => simp at h
  | some first =>
    readStep h as second, readSecond
    cases second with
    | none => simp at h
    | some second =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective h))
      exact ⟨⟨head, read, kind, arity⟩, positionalSound readFirst, positionalSound readSecond⟩

private theorem intSound {e : E} {n : I64}
    (h : check.access.range.int tree a e n = .ok true) : Literal tree a e n.val := by
  unfold check.access.range.int at h
  readStep h as head, read
  have kind : head.kind = .Int := by
    cases hk : head.kind <;> simp_all [bind_ok]
  simp only [kind, bind_ok, ↓reduceIte] at h
  obtain ⟨arity, same⟩ := trueIf h
  exact ⟨head, read, kind, arity, congrArg IScalar.val (of_decide_eq_true (Result.ok_injective same))⟩

/- A successful table read is at the first matching source span, even if the
   table contains multiple rows for that span. -/
private theorem siteLoopSound {rows : Slice ((Usize × Usize) × α)}
    {i last : Usize} {site found : Usize × Usize} {id : α}
    (run : site_lookup_loop rows site i = .ok last)
    (selected : rows.val[last.val]? = some (found, id)) :
    found = site ∧ i.val ≤ last.val ∧
      ∀ j, i.val ≤ j → j < last.val → (rows.val[j]?).map Prod.fst ≠ some site := by
  rw [site_lookup_loop.eq_1] at run
  by_cases inside : i < rows.len
  · simp only [ite_eq_left inside] at run
    readStep run as ⟨⟨start, stop⟩, value⟩, read
    have row := sliceIndex read
    obtain ⟨lo, hi⟩ := site
    change (if start = lo then
      if stop = hi then .ok i else (do
        let next ← i + 1#usize
        site_lookup_loop rows (lo, hi) next)
      else (do
        let next ← i + 1#usize
        site_lookup_loop rows (lo, hi) next)) = .ok last at run
    by_cases same : (start, stop) = (lo, hi)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      simp only [↓reduceIte, Result.ok.injEq] at run
      subst last
      rw [row] at selected
      exact ⟨congrArg Prod.fst (Option.some.inj selected).symm, le_rfl,
        fun _ lower upper => (Nat.not_lt_of_ge lower upper).elim⟩
    · have advance : (do
          let next ← i + 1#usize
          site_lookup_loop rows (lo, hi) next) = .ok last := by
        by_cases starts : start = lo
        · have stops : stop ≠ hi := fun eq => same (Prod.ext starts eq)
          rw [ite_eq_left starts, ite_eq_right stops] at run
          exact run
        · rw [ite_eq_right starts] at run
          exact run
      obtain ⟨next, added, rest⟩ := bindOk advance
      have nextVal : next.val = i.val + 1 := by simpa using addUnsigned added
      obtain ⟨sameSite, within, first⟩ := siteLoopSound rest selected
      refine ⟨sameSite, by omega, ?_⟩
      intro j lower upper
      by_cases hj : j = i.val
      · subst j
        simpa only [row, Option.map_some, ne_eq, Option.some.injEq] using same
      · exact first j (by omega) upper
  · simp only [ite_eq_right inside, Result.ok.injEq] at run
    subst last
    have bound := List.getElem?_eq_some_iff.mp selected |>.1
    exact (inside (by simpa [Slice.len, Slice.length, UScalar.lt_equiv] using bound)).elim
termination_by rows.val.length - i.val
decreasing_by
  have bound : i.val < rows.val.length := by
    simpa [Slice.len, Slice.length, UScalar.lt_equiv] using inside
  omega

private theorem siteLookupSound {rows : Slice ((Usize × Usize) × α)}
    {site : Usize × Usize} {id : α}
    (h : site_lookup rows site = .ok (some id)) :
    ∃ row : Nat, rows.val[row]? = some (site, id) ∧
      ∀ j < row, (rows.val[j]?).map Prod.fst ≠ some site := by
  unfold site_lookup at h
  readStep h as last, run
  readStep h as answer, read
  rcases answer with _ | ⟨found, value⟩
  · simp at h
  have eq : value = id := Option.some.inj (Result.ok_injective h)
  subst value
  have selected := getSome read
  obtain ⟨rfl, _, first⟩ := siteLoopSound run selected
  exact ⟨last.val, selected, fun j upper => first j (Nat.zero_le _) upper⟩

private theorem inputSound {env : Environment} {e : E} {decl : Input}
    (h : input api a env e = .ok (some decl)) : Resolves api a env e decl := by
  unfold input at h
  readStep h as head, read
  readStep h as allowed, allowedBy
  obtain ⟨rfl, h⟩ := acceptedIf h
  have kind : head.kind = .Ident ∨ head.kind = .Field := by
    cases hk : head.kind <;> simp_all
  readStep h as site, span
  readStep h as answer, lookup
  cases answer with
  | none => simp at h
  | some id =>
    obtain ⟨row, selected, first⟩ := siteLookupSound lookup
    exact ⟨⟨head, read, kind⟩, site, row, id, span,
      by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using selected,
      by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using first,
      by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using getSome h⟩

/-- The first-match rule identifies a single declaration even for a resolution
table containing duplicate source spans. -/
theorem resolves_unique {env : Environment} {handle : E} {lhs rhs : Input}
    (left : Resolves api a env handle lhs) (right : Resolves api a env handle rhs) :
    lhs = rhs := by
  obtain ⟨_, site, leftRow, leftId, leftSite, leftEntry, leftFirst, leftDecl⟩ := left
  obtain ⟨_, rightSite, rightRow, rightId, readSite, rightEntry, rightFirst, rightDecl⟩ := right
  have sameSite := Result.ok_injective (leftSite.symm.trans readSite)
  subst rightSite
  rcases lt_trichotomy leftRow rightRow with before | same | after
  · exact (rightFirst _ before (by simp [leftEntry])).elim
  · subst rightRow
    have sameId : leftId = rightId := congrArg Prod.snd (Option.some.inj (leftEntry.symm.trans rightEntry))
    subst rightId
    exact Option.some.inj (leftDecl.symm.trans rightDecl)
  · exact (leftFirst _ after (by simp [rightEntry])).elim

/-- The caller can use a statically safe index at any runtime count admitted
by the range declaration. -/
theorem guaranteed_in_range {r : Range} {source : E} {n count : Int}
    (safe : Guaranteed tree a r source n) (minimum : r.minimum.val ≤ count) :
    0 ≤ n ∧ n < count := by
  obtain ⟨_, _, _, _, nonnegative, belowMinimum⟩ := safe
  exact ⟨nonnegative, lt_of_lt_of_le belowMinimum minimum⟩

private theorem offsetSound {ordinal relative : E} {start : I64}
    (h : offset tree a ordinal start = .ok (some relative)) :
    Offset tree a ordinal relative start.val := by
  unfold offset at h
  by_cases zero : start = 0#i64
  · have eq := Option.some.inj (Result.ok_injective (by simpa only [zero, ↓reduceIte] using h))
    simpa [zero, Offset] using eq
  · simp only [ite_eq_right zero] at h
    readStep h as head, read
    have kind : head.kind = .Add := by
      cases hk : head.kind <;> simp_all [bind_ok]
    simp only [kind, bind_ok, ↓reduceIte, decide_eq_true_eq] at h
    obtain ⟨arity, h⟩ := acceptedIf h
    readSome h as base, readBase
    readStep h as matchesBase, checked
    obtain ⟨rfl, readRelative⟩ := acceptedIf h
    have nonzero : start.val ≠ 0 := fun eq => zero (IScalar.eq_of_val_eq (by simpa using eq))
    exact (ite_eq_right nonzero).mpr
      ⟨base, ⟨head, read, kind, arity⟩, positionalSound readBase,
        intSound checked, positionalSound readRelative⟩

private theorem covenantSlotSound {target relative : E} {op covenant : Slice U8} {start : I64}
    (h : covenant_slot tree a target op covenant start = .ok (some relative)) :
    ∃ binding ordinal, Named tree a target .Call 2#usize (bytes op) ∧
      Child tree a target 0#usize binding ∧ Named tree a binding .Ident 0#usize (bytes covenant) ∧
      Child tree a target 1#usize ordinal ∧ Offset tree a ordinal relative start.val := by
  unfold covenant_slot at h
  readStep h as isCall, checkedCall
  obtain ⟨rfl, h⟩ := acceptedIf h
  readStep h as hasBinding, checkedBinding
  obtain ⟨rfl, h⟩ := acceptedIf h
  readSome h as ordinal, readOrdinal
  obtain ⟨binding, child, named⟩ := childIdentSound checkedBinding
  exact ⟨binding, ordinal, callSound checkedCall, child, named,
    positionalSound readOrdinal, offsetSound h⟩

private theorem checkedIndexSound {r : Range} {source relative : E} {hit : Matched E}
    (h : checked_index tree a r source relative = .ok (some hit)) :
    CheckedIndex tree a r source relative hit ∧ hit.child_pairs.val = [] ∧
      hit.digest_helper = none := by
  unfold checked_index at h
  readStep h as head, sourceHead
  readStep h as isInt, readKind
  readStep h as ⟨actualRange, guaranteed⟩, guard
  have rangeEq : actualRange = r := by
    cases isInt <;> simp_all
    split at guard <;> simp_all
  subst actualRange
  simp only [Matched.new, bind_ok] at h
  cases guaranteed with
  | true =>
    readStep h as same, checkedLiteral
    obtain ⟨rfl, h⟩ := acceptedIf h
    have safe : head.kind = .Int ∧ 0 ≤ head.number.val ∧ head.number.val < r.minimum.val := by
      cases isInt
      · simp at guard
      · have kind : head.kind = .Int := by
          cases hk : head.kind <;> simp_all
        simp only [↓reduceIte] at guard
        split at guard
        · rename_i nonnegative
          have upper : head.number < r.minimum := by simpa using guard
          exact ⟨kind, by simpa [IScalar.le_equiv] using nonnegative,
            (IScalar.lt_equiv _ _).mp upper⟩
        · simp at guard
    have eq := Option.some.inj (Result.ok_injective h)
    subst hit
    exact ⟨Or.inl ⟨head.number.val, ⟨head, sourceHead, safe.1, rfl, safe.2⟩,
      intSound checkedLiteral, rfl, rfl⟩, rfl, rfl⟩
  | false =>
    readStep h as isCall, checkedCall
    obtain ⟨rfl, h⟩ := acceptedIf h
    readStep h as hasCount, checkedCount
    obtain ⟨rfl, h⟩ := acceptedIf h
    readSome h as retained, readRetained
    have eq := Option.some.inj (Result.ok_injective h)
    subst hit
    obtain ⟨count, countChild, countName⟩ := childIdentSound checkedCount
    have notGuaranteed : ¬ ∃ n, Guaranteed tree a r source n := by
      rintro ⟨n, evaluated, read, kind, number, lower, upper⟩
      have eq := Result.ok_injective (read.symm.trans sourceHead)
      subst evaluated
      subst n
      simp only [kind, Result.ok.injEq] at readKind
      subst isInt
      have nonnegative : 0#i64 ≤ head.number :=
        (IScalar.le_equiv _ _).mpr (by simpa using lower)
      have belowMin : head.number < r.minimum := (IScalar.lt_equiv _ _).mpr upper
      simp [nonnegative, belowMin] at guard
    have helperName : bytes check.access.range.CHECKED = spelling "gen__checked_range_index" := by
      rw [check.access.range.CHECKED]
      rfl
    exact ⟨Or.inr ⟨retained, count, notGuaranteed, helperName ▸ callSound checkedCall,
      positionalSound readRetained, countChild,
      by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val, Named, bytes] using countName,
      rfl, rfl⟩, rfl, rfl⟩

private theorem inputSlotSound {range : InputRange} {index target : E} {hit : Matched E}
    (h : input_slot tree a range index target = .ok (some hit)) :
    RangedSlot tree a range index target hit := by
  unfold input_slot at h
  readStep h as start, readStart
  have actualStart : start.val = firstSlot range := by
    by_cases current : range.current = true
    · simpa [firstSlot, current] using addSigned
        (n := 1#i64) (by simpa only [current, ↓reduceIte] using readStart)
    · have eq : range.position.start = start :=
        Result.ok_injective (by simpa only [ite_eq_right current] using readStart)
      simp [firstSlot, current, eq]
  simp only [lift, bind_ok] at h
  readSome h as relative, readRelative
  obtain ⟨covenant, ordinal, operation, binding, named, child, shifted⟩ :=
    covenantSlotSound readRelative
  rw [actualStart] at shifted
  exact ⟨covenant, ordinal, relative, by exact operation, binding,
    by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val, Named, bytes] using named, child, shifted,
    checkedIndexSound h⟩

private theorem dispatchCases {env : Environment} {source target : E} {hit : Matched E}
    (accepted : check_dispatch_input api a env source target = .ok (.Ok (some hit))) :
    (hit.pair = none ∧ ∃ decl, Resolves api a env source decl) ∨
      RangedDispatch api a env source target hit := by
  unfold check_dispatch_input at accepted
  readStep accepted as shape, readShape
  rcases shape with _ | ⟨handle, index⟩
  · readStep accepted as resolved, readInput
    cases resolved with
    | none => simp at accepted
    | some decl =>
      cases hr : decl.range with
      | some range => simp [hr, core.option.Option.is_none] at accepted
      | none =>
        simp only [hr, core.option.Option.is_none] at accepted
        readTrue accepted as checked
        simp [Matched.new] at accepted
        subst hit
        exact Or.inl ⟨rfl, decl, inputSound readInput⟩
  · change (do
      let resolved ← input api a env handle
      match resolved with
      | none => .ok (core.result.Result.Ok none)
      | some decl =>
        match decl.range with
        | none => .ok (core.result.Result.Ok none)
        | some range => do
          let answer ← input_slot api.termsTreeInst a range index target
          check.access.checked answer .Index) = .ok (.Ok (some hit)) at accepted
    readStep accepted as resolved, readInput
    cases resolved with
    | none => simp at accepted
    | some decl =>
      cases hr : decl.range with
      | none => simp [hr] at accepted
      | some range =>
        simp only [hr] at accepted
        readStep accepted as answer, checkedSlot
        have eq : answer = some hit := by cases answer <;> simp_all [check.access.checked]
        subst answer
        obtain ⟨indexedShape, handleChild, indexChild⟩ := indexedSound readShape
        exact Or.inr ⟨handle, index, decl, range, indexedShape, handleChild, indexChild,
          inputSound readInput, hr, inputSlotSound checkedSlot⟩

/-- Successful dispatch access on an indexed source preserves its resolved
input declaration, its covenant binding, and its checked relative index. -/
theorem sound {env : Environment} {source target : E} {hit : Matched E}
    (accepted : check_dispatch_input api a env source target = .ok (.Ok (some hit)))
    (indexedSource : Shape api.termsTreeInst a source .Index 2#usize) :
    RangedDispatch api a env source target hit := by
  rcases dispatchCases accepted with ⟨_, decl, resolved⟩ | ranged
  · obtain ⟨head, read, kind⟩ := resolved.1
    obtain ⟨indexHead, indexRead, indexKind, _⟩ := indexedSource
    have eq := Result.ok_injective (read.symm.trans indexRead)
    subst indexHead
    rcases kind with kind | kind <;> simp [kind] at indexKind
  · exact ranged

/-- The nonempty comparison obligation also identifies the ranged case. -/
theorem sound_of_pair {env : Environment} {source target : E} {hit : Matched E}
    (accepted : check_dispatch_input api a env source target = .ok (.Ok (some hit)))
    (obligation : hit.pair ≠ none) : RangedDispatch api a env source target hit := by
  rcases dispatchCases accepted with ⟨noPair, _⟩ | ranged
  · exact (obligation noPair).elim
  · exact ranged

end Access
