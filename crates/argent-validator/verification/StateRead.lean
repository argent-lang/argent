import StateReadSpec
import ReaderProof

open Aeneas Aeneas.Std Aeneas.Std.WP Validator ReaderProof StateReadSpec
open Validator.check.access
open Validator.check.terms (Kind Tree)

namespace StateRead

variable {A T S E : Type} {a : A} {tree : Tree A T S E}
variable {api : check.access.Syntax A T S E}

/- Invert a reader operation without losing the node or binding it returned. -/
local macro "readStep " h:ident " as " value:rcasesPat ", " eq:ident : tactic =>
  `(tactic| (obtain ⟨$value, $eq, next⟩ := bindOk $h; clear $h:ident; rename' next => $h:ident; try dsimp only at $h:ident))

local macro "readSome " h:ident " as " value:rcasesPat ", " eq:ident : tactic =>
  `(tactic| (readStep $h as answer, $eq; rcases answer with _ | $value <;> (try dsimp only at $h:ident) <;> try (solve | simp at $h:ident)))

private theorem acceptedIf {p : Prop} [Decidable p] {no yes : Result α} {x : α}
    (rejected : no ≠ .ok x) (h : (if p then yes else no) = .ok x) :
    p ∧ yes = .ok x := by
  by_cases hp : p <;> simp_all

local macro "takeBranch " h:ident " as " positive:rcasesPat : tactic =>
  `(tactic| (obtain ⟨$positive, next⟩  := acceptedIf (by simp) $h; clear $h:ident; rename' next => $h:ident))

private theorem sameName {left right : Slice U8} (h : same_name left right = .ok true) :
    left = right := byteEq _ _ h

private theorem differentNameFalse {left right : Slice U8}
    (h : core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)
      left right = .ok false) : left = right := by
  unfold core.cmp.impls.PartialEqShared.ne at h
  change (do
      let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 left right
      Result.ok (!b)) = .ok false at h
  readStep h as b, eq
  cases b
  · simp at h
  · exact byteEq _ _ eq

private theorem getSome {s : Slice α} {i : Usize} {x : α}
    (h : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) s i = .ok (some x)) :
    s.val[i.val]? = some x := by
  simpa [core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
    core.slice.index.Usize.get] using h

private theorem getNone {s : Slice α} {i : Usize}
    (h : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) s i = .ok none) :
    s.val[i.val]? = none := by
  simpa [core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
    core.slice.index.Usize.get] using h

private theorem vecIndex {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok x) :
    v.val[i.val]? = some x := by
  exact sliceIndex h

private theorem nextVal {i j : Usize} (h : (i + 1#usize : Result Usize) = .ok j) :
    j.val = i.val + 1 := by
  change UScalar.add i 1#usize = _ at h
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at h
  split at h
  · cases Result.ok_injective h
    simp
  · simp [Result.ofOption] at h

private theorem lenVal (v : alloc.vec.Vec α) : v.len.val = v.val.length := rfl

private theorem scanSound {loop : Usize → Result Usize} {valid : Usize → Prop}
    {limit start : Usize}
    (advance : ∀ i, i.val < limit.val → loop i = .ok limit →
      ∃ next, next.val = i.val + 1 ∧ valid i ∧ loop next = .ok limit)
    (run : loop start = .ok limit) :
    ∀ i, start.val ≤ i.val → i.val < limit.val → valid i := by
  intro i lower upper
  have inside : start.val < limit.val := by omega
  obtain ⟨next, step, accepted, rest⟩ := advance start inside run
  by_cases atStart : i = start
  · simpa [atStart] using accepted
  have different : i.val ≠ start.val := fun eq => atStart (UScalar.eq_of_val_eq eq)
  exact scanSound advance rest i (by omega) upper
termination_by limit.val - start.val

private theorem positionalSound {e child : E} {i : Usize}
    (h : positional tree a e i = .ok (some child)) : Positional tree a e i child := by
  unfold positional at h
  readSome h as ⟨label, actual⟩, read
  simp only [core.slice.Slice.is_empty, bind_ok, decide_eq_true_eq] at h
  takeBranch h as empty
  cases Option.some.inj (Result.ok_injective h)
  exact ⟨label, read, by simpa using empty⟩

private theorem identSound {e : E} {label : Slice U8}
    (h : ident tree a e label = .ok true) : Named tree a e .Ident 0#usize label := by
  unfold ident at h
  readStep h as head, read
  have kind : head.kind = .Ident := by
    cases hk : head.kind <;> first | rfl | simp [hk, bind_ok] at h
  simp only [kind, bind_ok, ↓reduceIte] at h
  takeBranch h as arity
  exact ⟨head, read, kind, arity, sameName h⟩

private theorem childIdentSound {parent : E} {i : Usize} {label : Slice U8}
    (h : child_ident tree a parent i label = .ok true) :
    ∃ e, Positional tree a parent i e ∧ Named tree a e .Ident 0#usize label := by
  unfold child_ident at h
  readSome h as child, read
  exact ⟨child, positionalSound read, identSound h⟩

private theorem indexedSound {e handle index : E}
    (h : indexed tree a e = .ok (some (handle, index))) :
    Shape tree a e .Index 2#usize ∧ Positional tree a e 0#usize handle ∧
      Positional tree a e 1#usize index := by
  unfold indexed at h
  readStep h as head, read
  have kind : head.kind = .Index := by
    cases hk : head.kind <;> first | rfl | simp [hk, bind_ok] at h
  simp only [kind, bind_ok, ↓reduceIte, decide_eq_true_eq] at h
  takeBranch h as arity
  readSome h as first, readFirst
  readSome h as second, readSecond
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective h))
  exact ⟨⟨head, read, kind, arity⟩, positionalSound readFirst, positionalSound readSecond⟩

/- A lookup skips precisely the nonmatching prefix of its table. -/
private theorem siteLoopSound {rows : Slice ((Usize × Usize) × α)}
    {i last : Usize} {site : Usize × Usize}
    (run : site_lookup_loop rows site i = .ok last) :
    i.val ≤ last.val ∧
      (∀ j, i.val ≤ j → j < last.val → (rows.val[j]?).map Prod.fst ≠ some site) ∧
      (∀ j < rows.val.length, last.val ≤ j →
        ∃ value, rows.val[last.val]? = some (site, value)) := by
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
      exact ⟨le_rfl, fun _ lower upper => (Nat.not_lt_of_ge lower upper).elim,
        fun _ _ _ => ⟨value, row⟩⟩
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
      have step := nextVal added
      obtain ⟨within, first, found⟩ := siteLoopSound rest
      refine ⟨by omega, ?_, found⟩
      intro j lower upper
      by_cases hj : j = i.val
      · subst j
        simpa only [row, Option.map_some, ne_eq, Option.some.injEq] using same
      · exact first j (by omega) upper
  · simp only [ite_eq_right inside, Result.ok.injEq] at run
    subst last
    have outside : rows.val.length ≤ i.val := by
      simpa [Slice.len, Slice.length, UScalar.lt_equiv] using inside
    exact ⟨le_rfl, fun _ lower upper => (Nat.not_lt_of_ge lower upper).elim,
      fun _ upper lower => (by omega)⟩
termination_by rows.val.length - i.val
decreasing_by
  have bound : i.val < rows.val.length := by
    simpa [Slice.len, Slice.length, UScalar.lt_equiv] using inside
  omega

private def LookupAnswer (rows : List (K × V)) (key : K) : Option V → Prop
  | some value => FirstRow rows key value
  | none => ∀ row ∈ rows, row.1 ≠ key

private theorem siteLookupSound {rows : Slice ((Usize × Usize) × α)}
    {site : Usize × Usize} {answer : Option α}
    (h : site_lookup rows site = .ok answer) : LookupAnswer rows.val site answer := by
  unfold site_lookup at h
  readStep h as last, run
  readStep h as found, read
  obtain ⟨_, skipped, present⟩ := siteLoopSound run
  rcases found with _ | ⟨key, value⟩
  · cases Result.ok_injective h
    intro row member
    obtain ⟨j, item⟩ := List.mem_iff_getElem?.mp member
    have bound := (List.getElem?_eq_some_iff.mp item).1
    have outside : j < last.val := by
      by_contra! ge
      obtain ⟨_, atLast⟩ := present j bound ge
      rw [getNone read] at atLast
      contradiction
    simpa [item] using skipped j (by simp) outside
  · cases Result.ok_injective h
    have selected := getSome read
    have bound := (List.getElem?_eq_some_iff.mp selected).1
    obtain ⟨actual, present⟩ := present last.val bound le_rfl
    have eq := Option.some.inj (selected.symm.trans present)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact ⟨last.val, selected, fun j upper => skipped j (by simp) upper⟩

private theorem inputSound {env : Environment} {e : E} {decl : Input}
    (h : input api a env e = .ok (some decl)) : Resolves api a env e decl := by
  unfold input at h
  readStep h as head, read
  readStep h as allowed, allowedBy
  takeBranch h as rfl
  have kind : head.kind = .Ident ∨ head.kind = .Field := by
    cases hk : head.kind <;> simp_all
  readStep h as site, span
  readSome h as id, lookup
  exact ⟨⟨head, read, kind⟩, site, id, span, by
    simpa [LookupAnswer, alloc.vec.Vec.deref, alloc.vec.Vec.val] using siteLookupSound lookup,
    by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using getSome h⟩

private theorem projectionScan {target : E}
    {components : alloc.vec.Vec (alloc.vec.Vec U8 × alloc.vec.Vec U8)}
    (run : state.projection_loop tree a target components 0#usize = .ok components.len) :
    ∀ i : Usize, i.val < components.val.length →
      ∃ spelling binding value, components.val[i.val]? = some (spelling, binding) ∧
        tree.child a target i = .ok (some (spelling.deref, value)) ∧
        Named tree a value .Ident 0#usize binding.deref := by
  intro i inside
  apply scanSound (loop := state.projection_loop tree a target components) (start := 0#usize)
    ?_ run i (by simp) (by simpa [lenVal] using inside)
  intro j inside h
  have stop : j ≠ components.len := fun eq => by rw [eq] at inside; omega
  rw [state.projection_loop.eq_1] at h
  simp only [ite_eq_left ((UScalar.lt_equiv _ _).mpr inside)] at h
  readStep h as ⟨spelling, binding⟩, readComponent
  readStep h as child, readChild
  rcases child with _ | ⟨label, value⟩
  · simp [stop] at h
  readStep h as same, readName
  obtain ⟨rfl, h⟩ := acceptedIf (by simp [stop]) h
  readStep h as same, readIdent
  obtain ⟨rfl, h⟩ := acceptedIf (by simp [stop]) h
  readStep h as next, added
  exact ⟨next, nextVal added, ⟨spelling, binding, value, vecIndex readComponent,
    by simpa only [sameName readName] using readChild, identSound readIdent⟩, h⟩

theorem projection_sound {env : Environment} {input : Input} {field : InputField} {target : E}
    (h : state.projection tree a env input field target = .ok true) :
    Projection tree a env input field target := by
  unfold state.projection at h
  unfold Projection
  cases access : field.access with
  | Unavailable => simp [access] at h
  | Physical spelling =>
    simp only [access] at h ⊢
    cases origin : input.origin with
    | Active =>
      simp only [origin] at h ⊢
      exact identSound h
    | External index binding reads direct =>
      simp only [origin] at h ⊢
      readStep h as head, readHead
      takeBranch h as rfl
      have kind : head.kind = .Field := by
        cases hk : head.kind <;> first | rfl | simp [hk, bind_ok] at h
      simp only [kind, bind_ok, ↓reduceIte] at h
      readStep h as same, readName
      takeBranch h as rfl
      takeBranch h as arity
      exact ⟨rfl, ⟨head, readHead, kind, arity, sameName readName⟩, childIdentSound h⟩
  | Opened id components =>
    simp only [access] at h ⊢
    readSome h as decl, readState
    readStep h as head, readHead
    have kind : head.kind = .Struct := by
      cases hk : head.kind <;> first | rfl | simp [hk, bind_ok] at h
    simp only [kind, bind_ok, ↓reduceIte] at h
    readStep h as same, readName
    takeBranch h as rfl
    by_cases arity : head.arity = components.len
    · simp only [bne_iff_ne, arity, ne_eq, not_true_eq_false, ↓reduceIte] at h
      readStep h as last, run
      have eq : last = components.len := of_decide_eq_true (Result.ok_injective h)
      subst last
      exact ⟨decl, by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using getSome readState,
        ⟨head, readHead, kind, arity, sameName readName⟩, projectionScan run⟩
    · simp [arity] at h

/- Charon emits copies of this field scan for different input origins. All
   copies satisfy the same one-step equation and share the same invariant. -/
private theorem completeScan {env : Environment} {input : Input} {target : E}
    {loop : Usize → Result Usize}
    (unroll : ∀ i, loop i =
      if i < input.fields.len then do
        let field ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice InputField) input.fields i
        let child ← tree.child a target i
        match child with
        | none => .ok i
        | some pair =>
          let (label, value) := pair
          let spelling := field.name.deref
          let same ← same_name label spelling
          if same then
            let projected ← state.projection tree a env input field value
            if projected then
              let next ← i + 1#usize
              loop next
            else .ok i
          else .ok i
      else .ok i)
    (run : loop 0#usize = .ok input.fields.len) :
    ∀ i : Usize, i.val < input.fields.val.length →
      ∃ field value, input.fields.val[i.val]? = some field ∧
        tree.child a target i = .ok (some (field.name.deref, value)) ∧
        Projection tree a env input field value := by
  intro i inside
  apply scanSound (loop := loop) (start := 0#usize)
    ?_ run i (by simp) (by simpa [lenVal] using inside)
  intro j inside h
  have stop : j ≠ input.fields.len := fun eq => by rw [eq] at inside; omega
  rw [unroll j, ite_eq_left ((UScalar.lt_equiv _ _).mpr inside)] at h
  readStep h as field, readField
  readStep h as child, readChild
  rcases child with _ | ⟨label, value⟩
  · simp [stop] at h
  readStep h as same, readName
  obtain ⟨rfl, h⟩ := acceptedIf (by simp [stop]) h
  readStep h as projected, readProjection
  obtain ⟨rfl, h⟩ := acceptedIf (by simp [stop]) h
  readStep h as next, added
  exact ⟨next, nextVal added, ⟨field, value, vecIndex readField,
    by simpa only [sameName readName] using readChild, projection_sound readProjection⟩, h⟩

local macro "completeFields " h:ident " for " input:ident " by " origin:ident " with " loopEq:ident : tactic =>
  `(tactic| (
    readSome $h as decl, readState
    readStep $h as head, readHead
    have kind : head.kind = .Struct := by cases hk : head.kind <;> first | rfl | simp [hk, bind_ok] at $h:ident
    simp only [kind, bind_ok, ↓reduceIte] at $h:ident
    readStep $h as same, readName
    takeBranch $h as yes
    by_cases arity : head.arity = ($input).fields.len
    · simp only [bne_iff_ne, arity, ne_eq, not_true_eq_false, ↓reduceIte] at $h:ident
      readStep $h as last, run
      have eq : last = ($input).fields.len := of_decide_eq_true (Result.ok_injective $h)
      subst last
      refine Materialized.fields (by intro _ _; simp [($origin)])
        (by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using getSome readState)
        ⟨head, readHead, kind, arity, sameName (yes ▸ readName)⟩ ?_
      apply completeScan (run := run)
      intro i
      rw [← ($origin), ($loopEq)]
      rfl
    · simp [arity] at $h:ident))

private theorem completeSound {env : Environment} {input : Input} {target : E}
    (h : state.complete tree a env input target = .ok true) :
    Materialized tree a env input target := by
  unfold state.complete at h
  cases origin : input.origin with
  | Active =>
    simp only [origin] at h
    completeFields h for input by origin with state.complete_loop0.eq_1
  | External index binding reads direct =>
    cases reads <;> cases direct <;> simp only [origin, Bool.false_eq_true, ↓reduceIte] at h
    · completeFields h for input by origin with state.complete_loop2.eq_1
    · completeFields h for input by origin with state.complete_loop2.eq_1
    · completeFields h for input by origin with state.complete_loop1.eq_1
    · exact Materialized.binding origin (identSound h)

private theorem callSound {e : E} {label : Slice U8} {arity : Usize}
    (h : call tree a e label arity = .ok true) : Named tree a e .Call arity label := by
  unfold call at h
  readStep h as head, read
  have kind : head.kind = .Call := by
    cases hk : head.kind <;> first | rfl | simp [hk, bind_ok] at h
  simp only [kind, bind_ok, ↓reduceIte] at h
  takeBranch h as ha
  exact ⟨head, read, kind, ha, sameName h⟩

private theorem intSound {e : E} {n : I64}
    (h : range.int tree a e n = .ok true) : Literal tree a e n.val := by
  unfold range.int at h
  readStep h as head, read
  have kind : head.kind = .Int := by
    cases hk : head.kind <;> first | rfl | simp [hk, bind_ok] at h
  simp only [kind, bind_ok, ↓reduceIte] at h
  takeBranch h as arity
  exact ⟨head, read, kind, arity, congrArg IScalar.val (of_decide_eq_true (Result.ok_injective h))⟩

private theorem checkedIndexSound {r : Range} {source relative : E} {hit : Matched E}
    (h : range.checked_index tree a r source relative = .ok (some hit)) :
    CheckedIndex tree a r source relative hit ∧ hit.child_pairs.val = [] ∧
      hit.digest_helper = none := by
  unfold range.checked_index at h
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
    takeBranch h as rfl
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
    exact ⟨.literal ⟨head, sourceHead, safe.1, rfl, safe.2⟩
      (intSound checkedLiteral) rfl rfl, rfl, rfl⟩
  | false =>
    readStep h as isCall, checkedCall
    takeBranch h as rfl
    readStep h as hasCount, checkedCount
    takeBranch h as rfl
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
    have helperName : range.CHECKED.val.map UScalar.val = checkedName := by
      rw [range.CHECKED]
      rfl
    exact ⟨.guarded notGuaranteed (callSound checkedCall) helperName
      (positionalSound readRetained) countChild countName rfl rfl, rfl, rfl⟩

private theorem cacheIndexSound {target relative : E} {label : Slice U8}
    (h : range.cache_index tree a target label = .ok (some relative)) :
    ∃ cache, Shape tree a target .Index 2#usize ∧ Positional tree a target 0#usize cache ∧
      Named tree a cache .Ident 0#usize label ∧ Positional tree a target 1#usize relative := by
  unfold range.cache_index at h
  readStep h as head, readHead
  have kind : head.kind = .Index := by
    cases hk : head.kind <;> first | rfl | simp [hk, bind_ok] at h
  simp only [kind, bind_ok, ↓reduceIte, decide_eq_true_eq] at h
  takeBranch h as arity
  readStep h as bound, readBinding
  takeBranch h as rfl
  obtain ⟨cache, readCache, binding⟩ := childIdentSound readBinding
  exact ⟨cache, ⟨head, readHead, kind, arity⟩, readCache, binding, positionalSound h⟩

private theorem completeRangeScan {fields : alloc.vec.Vec InputField}
    (run : range.complete_loop fields 0#usize = .ok fields.len) :
    ∀ i : Usize, i.val < fields.val.length →
      ∃ field, fields.val[i.val]? = some field ∧ field.access ≠ .Unavailable := by
  intro i inside
  apply scanSound (loop := range.complete_loop fields) (start := 0#usize)
    ?_ run i (by simp) (by simpa [lenVal] using inside)
  intro j inside h
  have stop : j ≠ fields.len := fun eq => by rw [eq] at inside; omega
  rw [range.complete_loop.eq_1, ite_eq_left ((UScalar.lt_equiv _ _).mpr inside)] at h
  readStep h as field, readField
  have available : field.access ≠ .Unavailable := by
    intro unavailable
    simp [unavailable, stop] at h
  have advance : (do
      let next ← j + 1#usize
      range.complete_loop fields next) = .ok fields.len := by
    cases access : field.access <;> simp only [access, bind_ok, Bool.false_eq_true, ↓reduceIte] at h <;> first | exact h | exact (available access).elim
  obtain ⟨next, added, rest⟩ := bindOk advance
  exact ⟨next, nextVal added, ⟨field, vecIndex readField, available⟩, rest⟩

private theorem completeRangeSound {input : Input}
    (h : range.complete input = .ok true) : CompleteRange input := by
  unfold range.complete at h
  takeBranch h as authored
  readStep h as external, readOrigin
  takeBranch h as rfl
  have origin : ∃ index binding direct, input.origin = .External index binding true direct := by
    cases ho : input.origin with
    | Active => simp [ho] at readOrigin
    | External index binding reads direct =>
      cases reads
      · simp [ho] at readOrigin
      · exact ⟨index, binding, direct, rfl⟩
  readStep h as last, run
  have eq : last = input.fields.len := of_decide_eq_true (Result.ok_injective h)
  subst last
  exact ⟨authored, origin, completeRangeScan run⟩

private theorem rangedStateSound {input : Input} {r : InputRange} {index target : E} {hit : Matched E}
    (h : range.state_item tree a input r index target = .ok (some hit)) :
    CompleteRange input ∧
      ∃ cache relative, Shape tree a target .Index 2#usize ∧
        Positional tree a target 0#usize cache ∧
        Named tree a cache .Ident 0#usize r.authored_cache.deref ∧
        Positional tree a target 1#usize relative ∧
        CheckedIndex tree a r.position index relative hit ∧
        hit.child_pairs.val = [] ∧ hit.digest_helper = none := by
  unfold range.state_item at h
  readStep h as complete, readComplete
  takeBranch h as rfl
  readSome h as relative, readIndex
  obtain ⟨cache, shape, child, binding, readRelative⟩ := cacheIndexSound readIndex
  exact ⟨completeRangeSound readComplete, cache, relative, shape, child, binding,
    readRelative, checkedIndexSound h⟩

private def singletonCheck (api : check.access.Syntax A T S E) (a : A)
    (env : Environment) (handle target : E) : Result (Option (Matched E)) := do
  let answer ← input api a env handle
  match answer with
  | none => Result.ok none
  | some decl =>
    if decl.authored then
      if core.option.Option.is_some decl.range then Result.ok none else
        let complete ← state.complete api.termsTreeInst a env decl target
        if complete then
          let m ← Matched.new E
          Result.ok (some m)
        else Result.ok none
    else Result.ok none

private theorem singletonStateSound {env : Environment} {handle target : E} {hit : Matched E}
    (h : singletonCheck api a env handle target = .ok (some hit)) :
    ∃ decl, Resolves api a env handle decl ∧ decl.authored = true ∧ decl.range = none ∧
      Materialized api.termsTreeInst a env decl target ∧ Atom hit := by
  unfold singletonCheck at h
  readSome h as decl, readDecl
  takeBranch h as authored
  have noRange : decl.range = none := by
    cases hr : decl.range
    · rfl
    · simp [hr, core.option.Option.is_some] at h
  simp [noRange, core.option.Option.is_some] at h
  readStep h as complete, readComplete
  takeBranch h as rfl
  readStep h as m, new
  have eq := Option.some.inj (Result.ok_injective h)
  subst hit
  have mEq := Result.ok_injective (by simpa only [Matched.new] using new)
  subst m
  exact ⟨decl, inputSound readDecl, authored, noRange, completeSound readComplete,
    ⟨⟨rfl, rfl, rfl⟩, rfl⟩⟩

/-- Success identifies the full authored state value and its precise source
    handle. The range case also exposes the index obligation to the caller. -/
theorem state_sound {env : Environment} {source target : E} {hit : Matched E}
    (h : state.state api a env source target = .ok (some hit)) :
    StateRead api a env source target hit := by
  unfold state.state at h
  readStep h as head, readHead
  have arity : head.arity = 1#usize := by
    by_contra! other
    simp [other] at h
  simp only [bne_iff_ne, arity, ne_eq, not_true_eq_false, ↓reduceIte] at h
  readSome h as handle, readHandle
  readStep h as indexedHandle, readIndexed
  have singleton (matched : singletonCheck api a env handle target = .ok (some hit)) : StateRead api a env source target hit := by
    obtain ⟨_, resolved, authored, scalar, fields, atom⟩ := singletonStateSound matched
    exact .singleton readHead arity (positionalSound readHandle) resolved authored scalar fields atom
  rcases indexedHandle with _ | ⟨array, index⟩
  · exact singleton h
  readStep h as declaration, readInput
  cases declaration with
  | none => exact singleton h
  | some decl =>
    dsimp only at h
    cases hr : decl.range with
    | none =>
      rw [hr] at h
      exact singleton h
    | some r =>
      have ran : range.state_item api.termsTreeInst a decl r index target = .ok (some hit) := by
        simpa only [hr] using h
      obtain ⟨shape, arrayChild, indexChild⟩ := indexedSound readIndexed
      obtain ⟨available, _, _, cacheShape, cacheChild, cacheName, relative, checked, pairs, digest⟩ :=
        rangedStateSound ran
      exact .ranged readHead arity (positionalSound readHandle) shape arrayChild indexChild
        (inputSound readInput) hr available cacheShape cacheChild cacheName relative checked pairs digest

private theorem dimensionSound {env : Environment} {site i : Usize} {source target : E}
    (h : state.dimension api a env site source target i = .ok true) :
    ∃ left right, api.array_dimension a source i = .ok (some left) ∧
      api.array_dimension a target i = .ok (some right) ∧ DimensionsAgree env site i left right := by
  unfold state.dimension at h
  readStep h as sourceDim, readSource
  readStep h as targetDim, readTarget
  rcases sourceDim with _ | left
  · simp at h
  rcases targetDim with _ | right
  · simp at h
  refine ⟨left, right, readSource, readTarget, ?_⟩
  cases left <;> cases right <;> (try (solve | simp at h | trivial))
  · simpa [DimensionsAgree] using h
  · readStep h as binding, lookup
    cases binding with
    | none =>
      exact Or.inr ⟨by simpa [LookupAnswer, alloc.vec.Vec.deref, alloc.vec.Vec.val]
        using siteLookupSound lookup, (byteEq _ _ h).symm⟩
    | some spelling =>
      exact Or.inl ⟨spelling, by
        simpa [LookupAnswer, alloc.vec.Vec.deref, alloc.vec.Vec.val] using siteLookupSound lookup,
        sameName h⟩

private theorem arrayTypeSound {env : Environment} {label : Slice U8} {source target : E}
    (h : state.array_type api a env label source target = .ok true) :
    ArrayType api a env label source target := by
  unfold state.array_type at h
  readSome h as ⟨sourceName, rank⟩, readSource
  readSome h as ⟨targetName, targetRank⟩, readTarget
  readSome h as site, readSite
  readStep h as different, readName
  have namesEqual : different = false := by cases different <;> simp_all
  subst different
  have same : targetName = label := (differentNameFalse readName).symm
  subst targetName
  have sameRank : rank = targetRank := by
    by_contra! different
    simp [different] at h
  subst targetRank
  simp only [Bool.false_eq_true, bne_iff_ne, ne_eq, not_true_eq_false, ↓reduceIte] at h
  readStep h as last, run
  have eq : last = rank := of_decide_eq_true (Result.ok_injective h)
  subst last
  refine ⟨sourceName, rank, site, readSource, readTarget, readSite, ?_⟩
  intro i inside
  apply scanSound (loop := state.array_type_loop api a env source target rank site)
    (start := 0#usize) ?_ run i (by simp) inside
  intro j inside h
  have stop : j ≠ rank := fun eq => by rw [eq] at inside; omega
  rw [state.array_type_loop.eq_1, ite_eq_left ((UScalar.lt_equiv _ _).mpr inside)] at h
  readStep h as matchDim, readDim
  obtain ⟨rfl, h⟩ := acceptedIf (by simp [stop]) h
  readStep h as next, added
  exact ⟨next, nextVal added, dimensionSound readDim, h⟩

private theorem byteNe {left right : Slice U8}
    (h : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 left right = .ok false) :
    left ≠ right := by
  have spec := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 left right
    (fun _ _ => by simp [spec_ok])
  rw [h] at spec
  exact fun eq => Bool.noConfusion (((spec_ok _).mp spec).mpr eq)

private def FieldAnswer (tree : Tree A T S E) (a : A) (source : E)
    (label : Slice U8) (start arity : Usize) : Option Usize → Prop
  | some i => SourceField tree a source label start arity i
  | none => ¬ ∃ i, SourceField tree a source label start arity i

private theorem sourceFieldSound {source : E} {label : Slice U8} {start arity : Usize}
    {answer : Option Usize}
    (inside : start.val ≤ arity.val)
    (h : state.source_field_from tree a source label start arity = .ok answer) :
    FieldAnswer tree a source label start arity answer := by
  rw [state.source_field_from.eq_1] at h
  by_cases alreadyDone : start = arity
  · simp only [alreadyDone, ↓reduceIte, Result.ok.injEq] at h
    subst answer
    rintro ⟨i, lower, upper, _⟩
    subst start
    omega
  simp only [ite_eq_right alreadyDone] at h
  have lt : start.val < arity.val := by
    have different : start.val ≠ arity.val := fun eq => alreadyDone (UScalar.eq_of_val_eq eq)
    omega
  readStep h as child, read
  rcases child with _ | ⟨spelling, value⟩
  · simp only [Result.ok.injEq] at h
    subst answer
    rintro ⟨i, lower, upper, here, prior⟩
    by_cases eq : i = start
    · subst i
      obtain ⟨_, here⟩ := here
      simp [read] at here
    · have different : i.val ≠ start.val := fun same => eq (UScalar.eq_of_val_eq same)
      obtain ⟨_, _, earlier, _⟩ := prior start le_rfl (by omega)
      simp [read] at earlier
  readStep h as same, compared
  cases same with
  | true =>
    simp only [↓reduceIte, Result.ok.injEq] at h
    subst answer
    exact ⟨le_rfl, lt, ⟨value, by simpa only [byteEq _ _ compared] using read⟩,
      fun _ lower upper => (Nat.not_lt_of_ge lower upper).elim⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    readStep h as next, added
    have step := nextVal added
    have diff := byteNe compared
    have later := sourceFieldSound (by omega) h
    cases answer with
    | none =>
      rintro ⟨i, lower, upper, ⟨atI, found⟩, prior⟩
      by_cases eq : i = start
      · subst i
        have nodes := Option.some.inj (Result.ok_injective (read.symm.trans found))
        exact diff (congrArg Prod.fst nodes)
      · have different : i.val ≠ start.val := fun same => eq (UScalar.eq_of_val_eq same)
        exact later ⟨i, by omega, upper, ⟨atI, found⟩,
          fun j low high => prior j (by omega) high⟩
    | some i =>
      obtain ⟨lower, upper, here, prior⟩ := later
      refine ⟨by omega, upper, here, ?_⟩
      intro j low high
      by_cases eq : j = start
      · subst j
        exact ⟨spelling, value, read, diff⟩
      · have different : j.val ≠ start.val := fun same => eq (UScalar.eq_of_val_eq same)
        exact prior j (by omega) high
termination_by arity.val - start.val

private theorem componentSound {source : E} {i : Usize}
    (h : state.named_component tree a source i = .ok true) :
    ExplicitComponent tree a source i := by
  unfold state.named_component at h
  readSome h as ⟨label, value⟩, readChild
  readStep h as head, readHead
  refine ⟨label, value, head, readChild, readHead, ?_⟩
  intro isStruct
  simp [isStruct, core.slice.Slice.is_empty] at h
  simpa using h

private theorem constructorFieldSound {source target : E} {field : StateField} {i j : Usize}
    (h : state.constructor_field tree a source target field i j = .ok true) :
    field.slot ≠ .Virtual ∧
      (∀ id, field.slot = .Expanded id → ExplicitComponent tree a source i) ∧
      ∃ value, tree.child a target j = .ok (some (field.name.deref, value)) := by
  unfold state.constructor_field at h
  readStep h as allowed, readSlot
  takeBranch h as rfl
  readSome h as ⟨label, value⟩, readChild
  refine ⟨?_, ?_, value, by simpa only [sameName h] using readChild⟩
  · intro virtual
    simp [virtual] at readSlot
  · intro id expanded
    rw [expanded] at readSlot
    exact componentSound readSlot

private theorem samePositionalSound {source target : E} {i : Usize}
    (h : state.same_positional_child tree a source target i = .ok true) :
    ∃ left right, Positional tree a source i left ∧ Positional tree a target i right := by
  unfold state.same_positional_child at h
  readSome h as left, readSource
  readSome h as right, readTarget
  exact ⟨left, right, positionalSound readSource, positionalSound readTarget⟩

private theorem pushedVal {acc after : alloc.vec.Vec α} {value : α}
    (h : alloc.vec.Vec.push acc value = .ok after) :
    after.val = acc.val ++ [value] := by
  rw [alloc.vec.Vec.push] at h
  split at h
  · cases Result.ok_injective h
    simp [alloc.vec.Vec.from, alloc.vec.Vec.val]
  · simp at h

private abbrev Pairs := alloc.vec.Vec (Usize × Usize)

private def positionStep (tree : Tree A T S E) (a : A) (source target : E) (arity : Usize)
    (loop : Pairs → Usize → Result (Pairs × Usize)) (acc : Pairs) (i : Usize) :
    Result (Pairs × Usize) :=
  if i < arity then do
    let matched ← state.same_positional_child tree a source target i
    if matched then
      let pushed ← alloc.vec.Vec.push acc (i, i)
      let next ← i + 1#usize
      loop pushed next
    else .ok (acc, i)
  else .ok (acc, i)

/- The accumulator is preserved as a prefix. The suffix certifies every
   child pair added by this traversal, in target order. -/
private theorem positionsLoopSound {source target : E} {arity i : Usize}
    {loop : Pairs → Usize → Result (Pairs × Usize)} {acc out : Pairs}
    (unroll : ∀ acc i, loop acc i = positionStep tree a source target arity loop acc i)
    (h : loop acc i = .ok (out, arity)) :
    ∃ suffix, out.val = acc.val ++ suffix ∧ Positions tree a source target i.val arity.val suffix := by
  rw [unroll, positionStep] at h
  by_cases inside : i < arity
  · rw [ite_eq_left inside] at h
    have notDone : i ≠ arity := ne_of_lt inside
    readStep h as matched, read
    obtain ⟨rfl, h⟩ := acceptedIf (by simp [notDone]) h
    readStep h as pushed, push
    readStep h as next, added
    have step := nextVal added
    have bound := (UScalar.lt_equiv _ _).mp inside
    obtain ⟨suffix, contents, pairs⟩ := positionsLoopSound unroll h
    obtain ⟨left, right, sourceChild, targetChild⟩ := samePositionalSound read
    rw [step] at pairs
    exact ⟨(i, i) :: suffix, by simpa [pushedVal push, List.append_assoc] using contents,
      .next bound sourceChild targetChild pairs⟩
  · rw [ite_eq_right inside] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨[], by simp, .done⟩
termination_by arity.val - i.val

private def fieldStep (tree : Tree A T S E) (a : A) (source target : E) (arity : Usize)
    (fields : alloc.vec.Vec StateField) (loop : Pairs → Usize → Usize → Result (Pairs × Usize × Usize))
    (acc : Pairs) (i n : Usize) : Result (Pairs × Usize × Usize) :=
  if i < fields.len then do
    let field ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice StateField) fields i
    let label := field.name.deref
    let sourceIndex ← state.source_field_from tree a source label 0#usize arity
    match sourceIndex with
    | none =>
      let next ← i + 1#usize
      loop acc next n
    | some j =>
      let matched ← state.constructor_field tree a source target field j n
      if matched then
        let pushed ← alloc.vec.Vec.push acc (j, n)
        let nextN ← n + 1#usize
        let nextI ← i + 1#usize
        loop pushed nextI nextN
      else .ok (acc, i, n)
  else .ok (acc, i, n)

private theorem fieldsLoopSound {source target : E} {arity i n : Usize}
    {fields : alloc.vec.Vec StateField}
    {loop : Pairs → Usize → Usize → Result (Pairs × Usize × Usize)} {acc out : Pairs}
    (unroll : ∀ acc i n, loop acc i n = fieldStep tree a source target arity fields loop acc i n)
    (h : loop acc i n = .ok (out, fields.len, arity)) :
    ∃ suffix, out.val = acc.val ++ suffix ∧
      Fields tree a source target arity (fields.val.drop i.val) n.val suffix := by
  rw [unroll, fieldStep] at h
  by_cases inside : i < fields.len
  · rw [ite_eq_left inside] at h
    have notDone : i ≠ fields.len := ne_of_lt inside
    have bound : i.val < fields.val.length := by simpa [lenVal, UScalar.lt_equiv] using inside
    readStep h as field, readField
    have atI : fields.val[i.val] = field := Option.some.inj
      ((List.getElem?_eq_getElem bound).symm.trans (vecIndex readField))
    rw [List.drop_eq_getElem_cons bound, atI]
    readStep h as found, searched
    have selection := sourceFieldSound (by simp) searched
    cases found with
    | none =>
      readStep h as next, added
      have step := nextVal added
      obtain ⟨suffix, contents, pairs⟩ := fieldsLoopSound unroll h
      rw [step] at pairs
      exact ⟨suffix, contents, .omitted selection pairs⟩
    | some j =>
      readStep h as matched, read
      obtain ⟨rfl, h⟩ := acceptedIf (by simp [notDone]) h
      readStep h as pushed, push
      readStep h as nextN, addedN
      readStep h as nextI, addedI
      have stepN := nextVal addedN
      have stepI := nextVal addedI
      obtain ⟨suffix, contents, pairs⟩ := fieldsLoopSound unroll h
      rw [stepN, stepI] at pairs
      obtain ⟨physical, explicit, value, named⟩ := constructorFieldSound read
      exact ⟨(j, n) :: suffix, by simpa [pushedVal push, List.append_assoc] using contents,
        .supplied selection physical explicit named pairs⟩
  · rw [ite_eq_right inside] at h
    obtain ⟨rfl, eq⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    rw [List.drop_eq_nil_of_le (by rw [lenVal])]
    exact ⟨[], by simp, .done⟩
termination_by fields.val.length - i.val
decreasing_by all_goals omega

private def emptyMatch (E : Type) : Matched E :=
  ⟨none, alloc.vec.Vec.new _, false, none⟩

private theorem positionsFinish {source target : E} {arity : Usize} {hit : Matched E}
    {loop : Pairs → Usize → Result (Pairs × Usize)}
    (unroll : ∀ acc i, loop acc i = positionStep tree a source target arity loop acc i)
    (h : (do
      let (v, last) ← loop (alloc.vec.Vec.new _) 0#usize
      if last != arity then Result.ok none else
        Result.ok (some { emptyMatch E with child_pairs := v })) = .ok (some hit)) :
    Positions tree a source target 0 arity.val hit.child_pairs.val ∧ NoHelpers hit := by
  readStep h as ⟨v, last⟩, run
  have done : last = arity := by
    by_contra! other
    simp [other] at h
  subst last
  have eq : { emptyMatch E with child_pairs := v } = hit := by
    simpa using h
  subst hit
  obtain ⟨suffix, contents, pairs⟩ := positionsLoopSound unroll run
  change Positions tree a source target 0 arity.val v.val ∧ NoHelpers _
  have same : v.val = suffix := by simpa using contents
  exact ⟨same.symm ▸ pairs, ⟨rfl, rfl, rfl⟩⟩

private theorem fieldsFinish {source target : E} {arity : Usize} {hit : Matched E}
    {fields : alloc.vec.Vec StateField}
    {loop : Pairs → Usize → Usize → Result (Pairs × Usize × Usize)}
    (unroll : ∀ acc i n, loop acc i n = fieldStep tree a source target arity fields loop acc i n)
    (h : (do
      let (v, last, count) ← loop (alloc.vec.Vec.new _) 0#usize 0#usize
      if last != fields.len then Result.ok none else
        if count != arity then Result.ok none else
          Result.ok (some { emptyMatch E with child_pairs := v })) = .ok (some hit)) :
    Fields tree a source target arity fields.val 0 hit.child_pairs.val ∧ NoHelpers hit := by
  readStep h as ⟨v, last, count⟩, run
  have done : last = fields.len := by
    by_contra! other
    simp [other] at h
  subst last
  have size : count = arity := by
    by_contra! other
    simp [other] at h
  subst count
  have eq : { emptyMatch E with child_pairs := v } = hit := by simpa using h
  subst hit
  obtain ⟨suffix, contents, pairs⟩ := fieldsLoopSound unroll run
  change Fields tree a source target arity fields.val 0 v.val ∧ NoHelpers _
  have same : v.val = suffix := by simpa using contents
  exact ⟨same.symm ▸ pairs, ⟨rfl, rfl, rfl⟩⟩

set_option maxHeartbeats 800000 in
/-- Constructor success fixes the nominal retained type and the exact
    ordered pairs that the term matcher must compare recursively. -/
theorem constructor_sound {env : Environment} {id : Usize} {source target : E} {hit : Matched E}
    (h : state.constructor api a env id source target = .ok (some hit)) :
    Constructor api a env id source target hit := by
  unfold state.constructor at h
  readSome h as decl, readDecl
  readStep h as lhs, readSource
  readStep h as rhs, readTarget
  have arity : lhs.arity = rhs.arity := by
    by_contra! different
    simp [different] at h
  have good : ¬ ((lhs.arity != rhs.arity) = true) := by simp [arity]
  rw [ite_eq_right good] at h
  have nominal : env.states.val[id.val]? = some decl := by
    simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using getSome readDecl
  by_cases isArray : lhs.kind = .Array
  · simp only [isArray, bind_ok] at h
    readStep h as array, typeCheck
    takeBranch h as rfl
    simp only [Matched.new, bind_ok] at h
    have targetKind : rhs.kind = .Array := by
      cases hk : rhs.kind <;> first | rfl | simp [hk] at h
    simp only [targetKind] at h
    obtain ⟨pairs, helpers⟩ := positionsFinish (tree := api.termsTreeInst) (a := a)
      (source := source) (target := target) (arity := lhs.arity)
        (loop := fun acc i => state.constructor_loop0 api a source target lhs.arity acc i)
      (by intro acc i; rw [state.constructor_loop0.eq_1, positionStep]) h
    exact .array nominal ⟨lhs, readSource, isArray, rfl⟩ ⟨rhs, readTarget, targetKind, arity.symm⟩
      (arrayTypeSound typeCheck) pairs helpers
  · have supported : lhs.kind = .New ∨ lhs.kind = .Struct := by
      cases hk : lhs.kind <;> (try solve | exact Or.inl rfl | exact Or.inr rfl | exact (isArray hk).elim)
      all_goals
        simp only [hk, bind_ok] at h
        readStep h as same, readName
        cases same <;> simp [Matched.new] at h
    rcases supported with sourceKind | sourceKind
    · simp only [sourceKind, bind_ok] at h
      readStep h as same, readName
      takeBranch h as rfl
      simp only [Matched.new, bind_ok] at h
      have targetKind : rhs.kind = .New := by
        cases hk : rhs.kind <;> first | rfl | simp [hk] at h
      simp only [targetKind] at h
      obtain ⟨pairs, helpers⟩ := positionsFinish (tree := api.termsTreeInst) (a := a)
        (source := source) (target := target) (arity := lhs.arity)
        (loop := fun acc i => state.constructor_loop4 api a source target lhs.arity acc i)
        (by intro acc i; rw [state.constructor_loop4.eq_1, positionStep]) h
      exact .positional nominal ⟨lhs, readSource, sourceKind, rfl⟩
        ⟨rhs, readTarget, targetKind, arity.symm, sameName readName⟩ pairs helpers
    · simp only [sourceKind, bind_ok] at h
      readStep h as same, readName
      takeBranch h as rfl
      simp only [Matched.new, bind_ok] at h
      have targetKind : rhs.kind = .Struct := by
        cases hk : rhs.kind <;> first | rfl | simp [hk] at h
      simp only [targetKind] at h
      obtain ⟨pairs, helpers⟩ := fieldsFinish (tree := api.termsTreeInst) (a := a)
        (source := source) (target := target) (arity := lhs.arity) (fields := decl.fields)
        (loop := fun acc i n => state.constructor_loop5 api a source target decl.fields lhs.arity acc i n)
        (by intro acc i n; rw [state.constructor_loop5.eq_1, fieldStep]; rfl) h
      exact .named nominal ⟨lhs, readSource, sourceKind, rfl⟩
        ⟨rhs, readTarget, targetKind, arity.symm, sameName readName⟩ pairs helpers

private theorem boundTypeFirst {env : Environment} {site i last found id : Usize}
    {rows : alloc.vec.Vec (Usize × Usize)}
    (h : state.bound_type_loop env site i = .ok (rows, last))
    (selected : rows.val[last.val]? = some (found, id)) :
    rows = env.type_sites ∧ found = site ∧ ∀ j : Nat, i.val ≤ j → j < last.val →
      rows.val[j]?.map Prod.fst ≠ some site := by
  rw [state.bound_type_loop.eq_1] at h
  by_cases inside : i < env.type_sites.len
  · rw [ite_eq_left inside] at h
    readStep h as ⟨location, value⟩, read
    have row := vecIndex read
    change (if location = site then .ok (env.type_sites, i) else do
      let next ← i + 1#usize
      state.bound_type_loop env site next) = .ok (rows, last) at h
    by_cases atSite : location = site
    · rw [ite_eq_left atSite] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have same := Option.some.inj (selected.symm.trans row)
      exact ⟨rfl, (congrArg Prod.fst same).trans atSite,
        fun _ lo hi => (Nat.not_lt_of_ge lo hi).elim⟩
    · rw [ite_eq_right atSite] at h
      readStep h as next, added
      have step := nextVal added
      obtain ⟨rfl, eq, rest⟩ := boundTypeFirst h selected
      refine ⟨rfl, eq, ?_⟩
      intro j lower upper
      by_cases current : j = i.val
      · simpa [current, row] using atSite
      · exact rest j (by omega) upper
  · rw [ite_eq_right inside] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have bound := (List.getElem?_eq_some_iff.mp selected).1
    exact (inside (by simpa [lenVal, UScalar.lt_equiv] using bound)).elim
termination_by env.type_sites.val.length - i.val
decreasing_by
  have bound : i.val < env.type_sites.val.length := by simpa [lenVal, UScalar.lt_equiv] using inside
  omega

/-- The nominal constructor uses the first declaration ID resolved for the
    actual source node. -/
theorem bound_type_sound {env : Environment} {source : E} {id : Usize}
    (h : state.bound_type api a env source = .ok (some id)) :
    StateTypeAt api a env source id := by
  unfold state.bound_type at h
  readSome h as site, readSite
  readStep h as ⟨rows, last⟩, run
  readSome h as ⟨found, value⟩, read
  have same := Option.some.inj (Result.ok_injective h)
  subst value
  have selected : rows.val[last.val]? = some (found, id) := by
    simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using getSome read
  obtain ⟨sameRows, located, first⟩ := boundTypeFirst run selected
  subst rows
  subst found
  exact ⟨site, readSite, last.val, selected, fun j upper => first j (by simp) upper⟩

theorem resolved_constructor_sound {env : Environment} {id : Usize} {source target : E} {hit : Matched E}
    (resolved : state.bound_type api a env source = .ok (some id))
    (checked : state.constructor api a env id source target = .ok (some hit)) :
    StateTypeAt api a env source id ∧ Constructor api a env id source target hit :=
  ⟨bound_type_sound resolved, constructor_sound checked⟩

theorem sound (api : check.access.Syntax A T S E) (a : A) : Sound api a where
  state _ _ _ _ h := state_sound h
  constructor _ _ _ _ _ h := constructor_sound h

end StateRead
