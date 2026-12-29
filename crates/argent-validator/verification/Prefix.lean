import PrefixSpec
import Incoming
import ReaderProof

open Aeneas Aeneas.Std Validator ReaderProof

namespace Prefix

private theorem addValue (x y z : Usize) (added : (x + y : Result Usize) = .ok z) :
    z.val = x.val + y.val := by
  change UScalar.add x y = .ok z at added
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at added
  split at added
  · simp only [Result.ofOption, Result.ok.injEq] at added
    rw [← added]
    rfl
  · simp [Result.ofOption] at added

private theorem afterSelector (selector stop : Usize)
    (accepted : (do
      let next ← selector + 1#usize
      Result.ok (some next)) = .ok (some stop)) :
    stop.val = selector.val + 1 := by
  obtain ⟨next, added, returned⟩ := bindOk accepted
  have same : next = stop := by simpa using returned
  rw [← same]
  exact addValue selector 1#usize next added

/-- A successful leader check leaves the cursor at the selector if there is
one. Only the guarded case advances the cursor across leader statements. -/
private theorem leaderPosition {A Stmt Expr : Type*} (sil : ast.Sil A Stmt Expr)
    (a : A) (body : Slice Stmt) (start stop : Usize) (policy : check.leader.Prelude)
    (accepted : check.leader.check sil a body start policy = .ok (some stop)) :
    match policy with
    | .NoSelector | .Selector => stop = start
    | .GuardedSelector => stop.val = start.val + 2 := by
  cases policy <;> dsimp only
  case NoSelector =>
    simp only [check.leader.check] at accepted
    split at accepted
    · obtain ⟨guard, _, accepted⟩ := bindOk accepted
      cases guard <;> simp_all
    · simp at accepted
  case Selector =>
    simp only [check.leader.check] at accepted
    obtain ⟨selector, _, accepted⟩ := bindOk accepted
    cases selector
    · simp at accepted
    · obtain ⟨guard, _, accepted⟩ := bindOk accepted
      cases guard <;> simp_all
  case GuardedSelector =>
    simp only [check.leader.check] at accepted
    split at accepted
    · simp at accepted
    · obtain ⟨remaining, _, accepted⟩ := bindOk accepted
      split at accepted
      · simp at accepted
      · obtain ⟨binding, _, accepted⟩ := bindOk accepted
        obtain ⟨_ | _, _, accepted⟩ := bindOk accepted <;> simp at accepted
        obtain ⟨guardAt, _, accepted⟩ := bindOk accepted
        obtain ⟨guard, _, accepted⟩ := bindOk accepted
        obtain ⟨_ | _, _, accepted⟩ := bindOk accepted <;> simp at accepted
        obtain ⟨selectorAt, added, accepted⟩ := bindOk accepted
        obtain ⟨_ | _, _, accepted⟩ := bindOk accepted <;> simp at accepted
        obtain ⟨_ | _, _, accepted⟩ := bindOk accepted <;> simp at accepted
        have same : selectorAt = stop := by simpa using accepted
        subst stop
        exact addValue start 2#usize selectorAt added

section

variable {A C O S M F Contract Entry Input Output Auth Route Stmt Expr
    Spawn SpawnOutput SpawnF SpawnContract SpawnInput SpawnDeclaredOutput
    SpawnAuth SpawnRoute Id Err Resolved : Type*}
variable (prelude : check.prelude.Syntax A F Contract Entry Input Output Auth Route Stmt Expr)
  (foreignOutputs : check.leader.ForeignOutputs A Entry)
  (current : check.current.Syntax C Stmt Expr)
  (observe : check.observe.Syntax O Stmt Expr)
  (spawn : check.spawn.Syntax S Spawn SpawnOutput SpawnF SpawnContract Entry SpawnInput
    SpawnDeclaredOutput SpawnAuth SpawnRoute Stmt Expr)
  (dispatch : check.bus.Dispatch M Auth Id Err Entry Resolved)
  (bounds : ast.Bounds Resolved) (spawnBounds : check.spawn.Bounds Resolved)

/-- The exact position returned by dispatch follows from the source's bus
flag and leader policy. The leader check uses the same retained body, at
the position immediately after the optional frame. -/
theorem dispatchSound (program : ast.Program A F Contract Entry Input Output Auth Route Stmt Expr)
    (dispatch : check.bus.Dispatch M Auth Id Err Entry Resolved) (a : A) (model : M) (entry : Resolved) (authored : Slice Auth)
    (target : F) (policy : check.leader.Prelude) (stop : Usize)
    (accepted : check.bus.prefix program dispatch a model entry authored target
      policy = .ok (some stop)) :
    ∃ body hasBus, program.body a target = .ok body ∧
      dispatch.ModelInst.has_bus model = .ok hasBus ∧
      DispatchPositions hasBus policy stop ∧
      LeaderChecked program.SourceInst.SilInst a body hasBus policy := by
  unfold check.bus.prefix at accepted
  obtain ⟨body, bodyRead, accepted⟩ := bindOk accepted
  obtain ⟨hasBus, readBus, accepted⟩ := bindOk accepted
  refine ⟨body, hasBus, bodyRead, readBus, ?_⟩
  cases hasBus <;> simp at accepted
  case false =>
    cases policy
    case NoSelector =>
      simp at accepted
      have same := leaderPosition _ _ _ _ _ .NoSelector accepted
      refine ⟨same.symm ▸ DispatchPositions.noBus, ?_⟩
      simpa [LeaderChecked, same] using accepted
    all_goals simp at accepted
  case true =>
    obtain ⟨_ | serve, _, accepted⟩ := bindOk accepted <;> simp at accepted
    cases serve
    case none =>
      cases policy
      case NoSelector =>
        obtain ⟨base, _, accepted⟩ := bindOk accepted
        obtain ⟨_ | parameter, _, accepted⟩ := bindOk accepted <;> simp at accepted
        have same := leaderPosition _ _ _ _ _ .NoSelector accepted
        refine ⟨same.symm ▸ DispatchPositions.frame, ?_⟩
        simpa [LeaderChecked, same] using accepted
      all_goals simp at accepted
    case some position =>
      cases policy
      case NoSelector => simp at accepted
      all_goals
        obtain ⟨_ | method, _, accepted⟩ := bindOk accepted <;> simp at accepted
        obtain ⟨ids, _, accepted⟩ := bindOk accepted
        obtain ⟨_ | ordinal, _, accepted⟩ := bindOk accepted <;> simp at accepted
        obtain ⟨base, _, accepted⟩ := bindOk accepted
        obtain ⟨_ | parameter, _, accepted⟩ := bindOk accepted <;> simp at accepted
        obtain ⟨_ | selector, leader, accepted⟩ := bindOk accepted <;> simp at accepted
        obtain ⟨stmt, _, accepted⟩ := bindOk accepted
        obtain ⟨_ | _, _, accepted⟩ := bindOk accepted <;> simp at accepted
      case Selector =>
        have same := leaderPosition _ _ _ _ _ .Selector leader
        rw [same] at accepted
        have endEq : stop = 2#usize := UScalar.eq_of_val_eq (afterSelector _ _ accepted)
        refine ⟨endEq.symm ▸ DispatchPositions.selector, ?_⟩
        simpa [LeaderChecked, same] using leader
      case GuardedSelector =>
        have cursor := leaderPosition _ _ _ _ _ .GuardedSelector leader
        have same : selector = 3#usize := by
          apply UScalar.eq_of_val_eq
          exact cursor
        rw [same] at accepted
        have endEq : stop = 4#usize := UScalar.eq_of_val_eq (afterSelector _ _ accepted)
        refine ⟨endEq.symm ▸ DispatchPositions.guardedSelector, ?_⟩
        simpa [LeaderChecked, same] using leader

/-- Invert the observation wrapper and retain the prefix-preservation check
when there are observation groups. -/
private theorem observationsSound (o : O) (groups : Slice check.observe.Group)
    (body : Slice Stmt) (start stop : Usize) (singleton : Bool)
    (accepted : check.prefix.observations observe o groups body start singleton =
      .ok (some stop)) :
    (groups.val ≠ [] →
      check.observe.preserves_prefix observe o groups body start = .ok true) ∧
    check.observe.check observe o groups body start singleton = .ok (some stop) := by
  unfold check.prefix.observations at accepted
  by_cases empty : groups.val = []
  · simp [core.slice.Slice.is_empty, empty] at accepted
    exact ⟨by simp [empty], accepted⟩
  · simp [core.slice.Slice.is_empty, empty] at accepted
    obtain ⟨_ | _, preserved, accepted⟩ := bindOk accepted <;> simp at accepted
    exact ⟨fun _ => preserved, accepted⟩

/-- Invert a successful top-level prefix check. Every section hands its
returned position to the next check, up to the start of authored code. -/
theorem sound (a : A) (c : C) (o : O) (s : S) (model : M) (entry : Resolved)
    (target : F) (contract : Contract) (plan : check.prefix.Plan) (authoredStart : Usize)
    (accepted : check.prefix.check prelude foreignOutputs current observe spawn dispatch bounds
      spawnBounds a c o s model entry target contract plan = .ok (.Ok authoredStart)) :
    Accepted prelude foreignOutputs current observe spawn dispatch bounds spawnBounds
      a c o s model entry target contract plan authoredStart := by
  unfold check.prefix.check at accepted
  obtain ⟨⟨owner, index⟩, idRead, accepted⟩ := bindOk accepted
  obtain ⟨entries | _, entriesRead, accepted⟩ := bindOk accepted <;> simp at accepted
  obtain ⟨_ | source, sourceRead, accepted⟩ := bindOk accepted <;> simp at accepted
  obtain ⟨_ | authored, authoredRead, accepted⟩ := bindOk accepted <;> simp at accepted
  obtain ⟨fields | _, fieldsRead, accepted⟩ := bindOk accepted <;> simp at accepted
  obtain ⟨firstDelegate, delegateRead, accepted⟩ := bindOk accepted
  obtain ⟨_ | policy, policyOk, accepted⟩ := bindOk accepted <;> simp at accepted
  obtain ⟨_ | afterDispatch, dispatchOk, accepted⟩ := bindOk accepted <;> simp at accepted
  obtain ⟨_ | afterTemplates, templatesOk, accepted⟩ := bindOk accepted <;> simp at accepted
  obtain ⟨body, bodyRead, accepted⟩ := bindOk accepted
  obtain ⟨_ | afterLocals, localsOk, accepted⟩ := bindOk accepted <;> simp at accepted
  obtain ⟨_ | aliasesEnd, aliasesOk, accepted⟩ := bindOk accepted <;> simp at accepted
  by_cases same : aliasesEnd.val = afterLocals.val
  · simp [same] at accepted
    rw [UScalar.eq_of_val_eq same] at aliasesOk
    obtain ⟨_ | afterInputs, inputsOk, accepted⟩ := bindOk accepted <;> simp at accepted
    obtain ⟨app, appRead, accepted⟩ := bindOk accepted
    obtain ⟨_ | afterObservations, observed, accepted⟩ := bindOk accepted <;> simp at accepted
    obtain ⟨_ | afterExpansions, expanded, accepted⟩ := bindOk accepted <;> simp at accepted
    obtain ⟨_ | afterOutputs, outputsOk, accepted⟩ := bindOk accepted <;> simp at accepted
    obtain ⟨_ | afterSpawn, spawned, accepted⟩ := bindOk accepted <;> simp at accepted
    obtain ⟨passed, kept, accepted⟩ := bindOk accepted
    cases passed <;> try solve | simp at accepted
    have same : afterSpawn = authoredStart := by simpa using accepted
    subst afterSpawn
    obtain ⟨dispatchBody, hasBus, dispatchBodyRead, busRead, dispatchPositions, leaderChecked⟩ :=
      dispatchSound prelude.astProgramInst dispatch a model entry authored target policy
        afterDispatch dispatchOk
    have sameBody := Result.ok_injective (dispatchBodyRead.symm.trans bodyRead)
    rw [sameBody] at leaderChecked
    obtain ⟨preserved, observed⟩ := observationsSound observe o _ _ _ _ _ observed
    have indexed : entries.val[index.val]? = some source := by
      simpa [core.slice.Slice.get, core.slice.index.Usize.get] using sourceRead
    exact ⟨source, authored, policy, body, app,
      ⟨afterDispatch, afterTemplates, afterLocals, afterInputs, afterObservations,
        afterExpansions, afterOutputs⟩, hasBus,
      ⟨owner, index, entries, fields, firstDelegate, idRead, entriesRead, indexed, authoredRead,
        fieldsRead, delegateRead, policyOk⟩,
      bodyRead, appRead, busRead, dispatchPositions, leaderChecked,
      ⟨dispatchOk, templatesOk, localsOk, aliasesOk, inputsOk, preserved, observed, expanded,
        outputsOk, spawned, Incoming.sound kept⟩⟩
  · simp [same] at accepted

end

end Prefix
