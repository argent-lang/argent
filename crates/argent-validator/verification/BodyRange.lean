import ReaderProof

open Aeneas Aeneas.Std Validator ReaderProof

namespace BodyRange

theorem addValue {i j next : Usize} (h : i + j = Result.ok next) :
    next.val = i.val + j.val := by
  have spec := UScalar.add_equiv i j
  rw [h] at spec
  exact spec.2.1

private theorem subValue {i j rest : Usize} (h : i - j = Result.ok rest) :
    j.val + rest.val = i.val := by
  have spec := UScalar.sub_equiv i j
  rw [h] at spec
  have := spec.2.1
  omega

private theorem passGuard {α : Type*} {p : Prop} [Decidable p]
    {more : Result (Option α)} {out : α}
    (h : (if p then more else .ok none) = .ok (some out)) : p ∧ more = .ok (some out) := by
  split at h
  · exact ⟨by assumption, h⟩
  · cases Result.ok_injective h

private theorem passUnless {α : Type*} {p : Prop} [Decidable p]
    {more : Result (Option α)} {out : α}
    (h : (if p then .ok none else more) = .ok (some out)) : ¬p ∧ more = .ok (some out) := by
  split at h
  · cases Result.ok_injective h
  · exact ⟨by assumption, h⟩

open Lean Meta Elab Tactic in
local elab "normalizeResult" h:ident : tactic => withMainContext do
  let localProof ← getFVarId h
  let type ← localProof.getType
  let some (ty, lhs, rhs) := type.eq? | throwError "expected a result equality"
  let reduced ← withReducible (whnf lhs)
  if reduced == lhs then throwError "result is already normalized"
  liftMetaTactic1 fun goal => goal.replaceLocalDeclDefEq localProof (mkApp3 type.getAppFn ty reduced rhs)

open Lean Meta Elab Tactic in
local elab "peelRead" h:ident : tactic => do
  let pair ← withMainContext do
    let type ← (← getFVarId h).getType
    let some (_, lhs, _) := type.eq? | throwError "expected a result equality"
    unless lhs.isAppOfArity ``Aeneas.Std.bind 4 || lhs.getAppFn.isConstOf ``Bind.bind do
      throwError "expected a monadic read"
    let ⟨_, args⟩ := lhs.withApp fun fn args => (fn, args)
    return args[0]!.isAppOf ``Prod
  if pair then
    evalTactic (← `(tactic| obtain ⟨⟨_, _⟩, _, $h⟩ := bindOk $h))
  else
    evalTactic (← `(tactic| obtain ⟨_, _, $h⟩ := bindOk $h))

-- Peel the straight-line reads and guards of a successful cursor check.
set_option hygiene false in
local macro "peelReads" : tactic =>
  `(tactic| repeat' first
    | normalizeResult h
    | (solve | have impossible := Result.ok_injective h; cases impossible)
    | peelRead h
    | (split at h))

section Transition
open check.transition

variable {T Ty S E : Type*} {api : Syntax T Ty S E} {reader : T}

private theorem scriptNext {stmt : S} {start : Usize} {location : Location}
    {fixed : Option (Slice U8)} {matched : Matched E}
    (h : script_check api reader stmt start location fixed = .ok (some matched)) :
    matched.next.val = start.val + 1 := by
  unfold script_check at h
  peelReads
  rename_i added
  obtain rfl := Option.some.inj (Result.ok_injective h)
  simpa using addValue added

private theorem sourceStateNext {route : Route} {facts : Materialized} {target : Slice S}
    {start : Usize} {array : Option E} {matched : Matched E}
    (h : source_state api reader route facts target start array = .ok (some matched)) :
    start.val ≤ matched.next.val := by
  unfold source_state at h
  peelReads
  all_goals
    first
    | (obtain rfl := Option.some.inj (Result.ok_injective h); exact Nat.le_refl _)
    | (rename_i added
       obtain rfl := Option.some.inj (Result.ok_injective h)
       have nextVal := addValue added
       simp at nextVal ⊢
       omega)

private theorem invocationRange {route : Route} {facts : Materialized} {target : Slice S}
    {start : Usize} {wrapped : Bool} {source : Option E} {matched : Matched E}
    (h : invocation api reader route facts target start wrapped source = .ok (some matched)) :
    start.val < matched.next.val ∧ matched.next.val ≤ target.val.length := by
  unfold invocation at h
  by_cases live : start < target.len
  · have liveVal : start.val < target.val.length := live
    rw [ite_eq_right (not_le_of_gt live)] at h
    peelReads
    all_goals
      rename_i added
      obtain rfl := Option.some.inj (Result.ok_injective h)
      have nextVal := addValue added
      dsimp only at nextVal ⊢
      simp at nextVal
      omega
  · rw [ite_eq_left (le_of_not_gt live)] at h
    simp at h

set_option maxHeartbeats 3000000 in
private theorem selectorNext {selector : Selector} {target : Slice S} {start next : Usize}
    (h : selector_check api reader selector target start = .ok (some next)) :
    next.val = start.val + 4 := by
  unfold selector_check at h
  obtain ⟨_, h⟩ := passUnless h
  obtain ⟨_, _, h⟩ := bindOk h
  obtain ⟨_, h⟩ := passUnless h
  obtain ⟨_, _, h⟩ := bindOk h
  obtain ⟨stmt, readStmt, h⟩ := bindOk h
  cases stmt <;> try (solve | cases Result.ok_injective h)
  rename_i init
  cases init <;> try (solve | cases Result.ok_injective h)
  obtain ⟨kind, _, h⟩ := bindOk h
  cases kind <;> try (solve | cases Result.ok_injective h)
  obtain ⟨_, _, h⟩ := bindOk h
  obtain ⟨_, h⟩ := passGuard h
  obtain ⟨_, _, h⟩ := bindOk h
  obtain ⟨_, h⟩ := passGuard h
  obtain ⟨_, _, h⟩ := bindOk h
  obtain ⟨_, _, h⟩ := bindOk h
  obtain ⟨_, _, h⟩ := bindOk h
  obtain ⟨_, h⟩ := passGuard h
  obtain ⟨_, _, h⟩ := bindOk h
  obtain ⟨_, _, h⟩ := bindOk h
  obtain ⟨_, _, h⟩ := bindOk h
  obtain ⟨_, h⟩ := passGuard h
  obtain ⟨_, _, h⟩ := bindOk h
  obtain ⟨_, _, h⟩ := bindOk h
  obtain ⟨stmt, readStmt, h⟩ := bindOk h
  cases stmt <;> try (solve | cases Result.ok_injective h)
  rename_i init
  cases init <;> try (solve | cases Result.ok_injective h)
  obtain ⟨_, _, h⟩ := bindOk h
  obtain ⟨kind, _, h⟩ := bindOk h
  cases kind <;> try (solve | cases Result.ok_injective h)
  obtain ⟨_, _, h⟩ := bindOk h
  obtain ⟨_, h⟩ := passGuard h
  peelReads
  rename_i added
  obtain rfl := Option.some.inj (Result.ok_injective h)
  -- The enclosing successful return identifies the result of the increment.
  simpa using addValue added

private theorem finishRange {route : Route} {facts : Materialized} {target : Slice S}
    {prior matched : Matched E} {wrapped visible : Bool}
    (h : finish api reader route facts target prior wrapped visible = .ok (some matched)) :
    prior.next.val < matched.next.val ∧ matched.next.val ≤ target.val.length := by
  unfold finish at h
  split at h
  · exact invocationRange h
  · split at h
    · exact invocationRange h
    · obtain ⟨after, checked, h⟩ := bindOk h
      cases after with
      | none => simp at h
      | some after =>
        have extended := selectorNext checked
        have ⟨advanced, bound⟩ := invocationRange h
        exact ⟨by omega, bound⟩


private theorem finishWrappedRange {route : Route} {facts : Materialized} {target : Slice S}
    {start cursor : Usize} {source : Option E} {visible : Bool} {matched : Matched E}
    (added : start + 1#usize = Result.ok cursor)
    (h : finish api reader route facts target ⟨cursor, source⟩ true visible = .ok (some matched)) :
    start.val < matched.next.val ∧ matched.next.val ≤ target.val.length := by
  have next : cursor.val = start.val + 1 := by simpa using addValue added
  have ⟨advance, bound⟩ := finishRange h
  change cursor.val < matched.next.val at advance
  exact ⟨by omega, bound⟩

set_option maxHeartbeats 3000000 in
private theorem materializedRange {route : Route} {facts : Materialized} {target : Slice S}
    {start : Usize} {array : Option E} {visible : Bool} {matched : Matched E}
    (h : materialized api reader route facts target start array visible = .ok (some matched)) :
    start.val < matched.next.val ∧ matched.next.val ≤ target.val.length := by
  unfold materialized at h
  obtain ⟨⟨state, absent⟩, _, h⟩ := bindOk h
  change (if absent = true then _ else _) = _ at h
  by_cases isAbsent : absent = true <;>
    first
    | (rw [ite_eq_left isAbsent] at h; obtain ⟨_, h⟩ := passUnless h)
    | rw [ite_eq_right isAbsent] at h
  all_goals
    obtain ⟨prior, readState, h⟩ := bindOk h
    cases prior with
    | none => cases Result.ok_injective h
    | some prior =>
      have moved := sourceStateNext readState
      -- Identity layouts proceed directly to the invocation; wrapped
      -- layouts advance once for the retained storage declaration.
      repeat' first
        | normalizeResult h
        | (solve
            | have ⟨advance, bound⟩ := finishRange h
              exact ⟨Nat.lt_of_le_of_lt moved advance, bound⟩
            | have ⟨advance, bound⟩ := finishWrappedRange (start := prior.next) (by assumption) h
              exact ⟨Nat.lt_of_le_of_lt moved advance, bound⟩
            | have impossible := Result.ok_injective h
              cases impossible)
        | peelRead h
        | (split at h)

private theorem scalarRange {route : Route} {target : Slice S} {start : Usize}
    {array : Option E} {visible : Bool} {matched : Matched E}
    (h : scalar api reader route target start array visible = .ok (some matched)) :
    start.val < matched.next.val ∧ matched.next.val ≤ target.val.length := by
  unfold scalar at h
  obtain ⟨live, h⟩ := passUnless h
  have liveVal : start.val < target.val.length := lt_of_not_ge live
  have checkedScript {stmt location fixed}
      (checked : script_check api reader stmt start location fixed = .ok (some matched)) :
      start.val < matched.next.val ∧ matched.next.val ≤ target.val.length := by
    have next := scriptNext checked
    omega
  cases output : route.output <;> rw [output] at h
  next =>
    obtain ⟨_, _, h⟩ := bindOk h
    exact checkedScript h
  next actor =>
    obtain ⟨⟨location, ranged⟩, _, h⟩ := bindOk h
    obtain ⟨⟨state, absent⟩, _, h⟩ := bindOk h
    obtain ⟨script, _, h⟩ := bindOk h
    cases script with
    | none =>
      cases fixed : actor.materialized <;> rw [fixed] at h
      · cases Result.ok_injective h
      · exact materializedRange h
    | some script =>
      cases script with
      | ActiveInput =>
        obtain ⟨_, _, h⟩ := bindOk h
        exact checkedScript h
      | Fixed =>
        cases fixed : actor.fixed
        · simp [fixed] at h
        · simp only [fixed] at h
          obtain ⟨_, _, h⟩ := bindOk h
          exact checkedScript h
  next facts => exact materializedRange h

private theorem rangeCountNext {range : Range} {state : State} {target : Slice S}
    {start next : Usize} {source : Option E}
    (h : range_count api reader range state target start = .ok (some (next, source))) :
    next.val = start.val ∨ next.val = start.val + 1 := by
  unfold range_count at h
  obtain ⟨absent, _, h⟩ := bindOk h
  by_cases empty : absent = true
  · rw [ite_eq_left empty] at h
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective h))
    exact .inl rfl
  · rw [ite_eq_right empty] at h
    obtain ⟨_, h⟩ := passUnless h
    peelReads
    all_goals
      rename_i added
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective h))
      exact .inr (by simpa using addValue added)

/-- A single transition consumes a nonempty contiguous span. In the
ranged case the loop's position and its fully checked body are exposed. -/
theorem transitionRange {route : Route} {target : Slice S} {start : Usize}
    {visible : Bool} {matched : Matched E}
    (h : check.transition.check api reader route target start visible = .ok (some matched)) :
    start.val < matched.next.val ∧ matched.next.val ≤ target.val.length ∧
    (∀ range, route.location = .Range range →
      ∃ (loopAt : Usize) (node : S) (ident : Slice U8) (lower upper maximum : E)
        (body : Slice S) (item : Matched E),
        (loopAt.val = start.val ∨ loopAt.val = start.val + 1) ∧
        target.val[loopAt.val]? = some node ∧
        api.termsTreeInst.astSilInst.stmt reader node =
          .ok (.For ident lower upper maximum body) ∧
        scalar api reader route body 0#usize matched.source visible = .ok (some item) ∧
        item.next = body.len ∧ matched.next.val = loopAt.val + 1) := by
  unfold check.transition.check at h
  cases whereAt : route.location with
  | Single ident =>
    rw [whereAt] at h
    exact ⟨(scalarRange h).1, (scalarRange h).2, by simp⟩
  | Range range =>
    rw [whereAt] at h
    obtain ⟨count, checkedCount, h⟩ := bindOk h
    cases count with
    | none => cases Result.ok_injective h
    | some count =>
      obtain ⟨loopAt, source⟩ := count
      have countNext := rangeCountNext checkedCount
      obtain ⟨live, h⟩ := passUnless h
      have liveVal : loopAt.val < target.val.length := lt_of_not_ge live
      obtain ⟨node, readNode, h⟩ := bindOk h
      obtain ⟨stmt, readStmt, h⟩ := bindOk h
      cases stmt <;> try (solve | cases Result.ok_injective h)
      rename_i ident lower upper maximum body
      obtain ⟨_, _, h⟩ := bindOk h
      obtain ⟨_, h⟩ := passGuard h
      obtain ⟨_, _, h⟩ := bindOk h
      obtain ⟨_, h⟩ := passGuard h
      obtain ⟨_, _, h⟩ := bindOk h
      obtain ⟨_, h⟩ := passGuard h
      obtain ⟨_, _, h⟩ := bindOk h
      obtain ⟨_, h⟩ := passGuard h
      obtain ⟨item, checkedItem, h⟩ := bindOk h
      cases item with
      | none => cases Result.ok_injective h
      | some item =>
        obtain ⟨complete, h⟩ := passGuard h
        obtain ⟨next, added, h⟩ := bindOk h
        obtain rfl := Option.some.inj (Result.ok_injective h)
        have nextVal : next.val = loopAt.val + 1 := by simpa using addValue added
        refine ⟨?_, ?_, ?_⟩
        · change start.val < next.val
          rcases countNext with eq | eq <;> omega
        · change next.val ≤ target.val.length
          omega
        · intro _ _
          exact ⟨loopAt, node, ident, lower, upper, maximum, body, item,
            countNext, sliceIndex readNode, readStmt, checkedItem, complete, nextVal⟩

end Transition

set_option maxHeartbeats 3000000 in
/-- The bind check accounts for four adjacent retained statements. -/
theorem bindingRange {B S E : Type*} {api : check.bind.Syntax B S E} {reader : B}
    {source : S} {target : Slice S} {start : Usize} {checked : check.bind.Checked E}
    (h : check.bind.check api reader source target start = .ok (some checked)) :
    checked.next.val = start.val + 4 ∧ checked.next.val ≤ target.val.length := by
  unfold check.bind.check at h
  obtain ⟨_, _, h⟩ := bindOk h
  obtain ⟨_, h⟩ := passGuard h
  obtain ⟨_, h⟩ := passUnless h
  obtain ⟨room, subtracted, h⟩ := bindOk h
  obtain ⟨enough, h⟩ := passUnless h
  have four : 4 ≤ room.val := le_of_not_gt enough
  have remaining : start.val + room.val = target.val.length := subValue subtracted
  peelReads
  case' h_2 =>
    rename_i constructorPair readConstructor
    obtain ⟨constructor, operands⟩ := constructorPair
    obtain ⟨_, _, h⟩ := bindOk h
    obtain ⟨_, _, h⟩ := bindOk h
    obtain ⟨_, h⟩ := passUnless h
    obtain ⟨_, h⟩ := passUnless h
    obtain ⟨_, _, h⟩ := bindOk h
    obtain ⟨_, _, h⟩ := bindOk h
    obtain ⟨_, _, h⟩ := bindOk h
  all_goals
    have finish {next : Usize} (added : start + 4#usize = Result.ok next)
        (same : next = checked.next) : checked.next.val = start.val + 4 ∧
          checked.next.val ≤ target.val.length := by
      have exactNext : next.val = start.val + 4 := by simpa using addValue added
      rw [same] at exactNext
      exact ⟨exactNext, by omega⟩
    have nextOfReturn := congrArg check.bind.Checked.next (Option.some.inj (Result.ok_injective h))
    exact finish (by assumption) nextOfReturn

end BodyRange
