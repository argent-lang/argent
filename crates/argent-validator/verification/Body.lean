import Preservation
import BodySpec
import ReaderProof
import BodyRange

open Aeneas Aeneas.Std Aeneas.Std.WP Validator
open ReaderProof BodySpec
open BodyRange (addValue)

namespace Body

private theorem rejected {State : Type*} {before after : State}
    (h : Result.ok (false, before) = .ok (true, after)) : False :=
  Bool.noConfusion (Prod.mk.inj (Result.ok_injective h)).1

variable {A V T B C Q M F VF TypeId Ty Field Contract Entry Input Output Auth Route
  CodecContract CodecEntry CodecInput CodecOutput CodecAuth CodecRoute
  S E Authored SourceRoute Key : Type}
variable {functionsApi : check.functions.Syntax A F Contract Entry Input Output Auth Route S E}
  {values : check.values.Values V VF TypeId S E}
  {transitions : check.transition.Syntax T Ty S E}
  {bindings : check.bind.Syntax B S E}
  {codec : check.codec.Syntax C Field F CodecContract CodecEntry CodecInput CodecOutput
    CodecAuth CodecRoute S E}
  {namesApi : check.values.Names M Key} {sourceApi : check.body.Source Q S E Authored SourceRoute}
  {readers : check.body.Readers A V T B C Q} {names : M} {key : Key}

local notation "authoredLoop" => check.body.Readers.authored_block_loop transitions bindings
  codec functionsApi values sourceApi namesApi readers names key
local notation "authoredBlock" => check.body.Readers.authored_block transitions bindings
  codec functionsApi values sourceApi namesApi readers names key
local notation "authoredWalk" => AuthoredWalk functionsApi values transitions bindings codec
  namesApi sourceApi readers names key
local notation "authoredCoverage" => AuthoredCoverage functionsApi values transitions bindings codec
  namesApi sourceApi readers names key

private theorem authoredLoopSound
    {source : Slice Authored} {target : Slice S} {entrypoint : Option F}
    {scope finalScope : Scope} {selectors finalSelectors : Selectors}
    {i cursor finalCursor : Usize}
    (h : authoredLoop scope selectors source target entrypoint i cursor =
      .ok (finalScope, finalSelectors, source.len, finalCursor)) :
    authoredWalk source target entrypoint i (scope, selectors) cursor
      source.len (finalScope, finalSelectors) finalCursor := by
  rw [check.body.Readers.authored_block_loop.eq_def] at h
  by_cases live : i < source.len
  · rw [ite_eq_left live] at h
    obtain ⟨node, read, h⟩ := bindOk h
    obtain ⟨⟨next, nextScope, nextSelectors⟩, checked, h⟩ := bindOk h
    cases next with
    | none =>
      cases Result.ok_injective h
      exact (lt_irrefl _ live).elim
    | some next =>
      obtain ⟨j, increment, rest⟩ := bindOk h
      have jVal : j.val = i.val + 1 := by simpa using addValue increment
      exact .visit (sliceIndex read) jVal (nextState := (nextScope, nextSelectors)) checked (authoredLoopSound rest)
  · rw [ite_eq_right live] at h
    cases Result.ok_injective h
    exact .done _ _ _
termination_by source.val.length - i.val
decreasing_by
  change i.val < source.val.length at live
  omega

/-- A successful block check visits every authored position in order and
finishes at the exact end of its retained slice. -/
theorem authoredBlockSound
    {source : Slice Authored} {target : Slice S} {entrypoint : Option F}
    {scope finalScope : Scope} {selectors finalSelectors : Selectors}
    (h : authoredBlock scope selectors source target entrypoint =
      .ok (true, finalScope, finalSelectors)) :
    authoredCoverage source target entrypoint (scope, selectors) (finalScope, finalSelectors) := by
  rw [check.body.Readers.authored_block.eq_def] at h
  obtain ⟨⟨scope', selectors', i, cursor⟩, ran, h⟩ := bindOk h
  change (if i = source.len then .ok (decide (cursor = target.len), scope', selectors')
    else .ok (false, scope', selectors')) = Result.ok (true, finalScope, finalSelectors) at h
  by_cases complete : i = source.len
  · rw [ite_eq_left complete] at h
    have ⟨atEnd, states⟩ := Prod.mk.inj (Result.ok_injective h)
    have cursorEq : cursor = target.len := of_decide_eq_true atEnd
    cases states
    subst i cursor
    exact authoredLoopSound ran
  · rw [ite_eq_right complete] at h
    cases Result.ok_injective h

local notation "silLoop" => check.body.Readers.sil_sequence_loop transitions bindings codec
  functionsApi values sourceApi namesApi readers names key
local notation "silSequence" => check.body.Readers.sil_sequence transitions bindings codec
  functionsApi values sourceApi namesApi readers names key
local notation "silWalk" => SilWalk functionsApi values transitions bindings codec
  namesApi sourceApi readers names key
local notation "silCoverage" => SilCoverage functionsApi values transitions bindings codec
  namesApi sourceApi readers names key

private theorem silLoopSound
    {source target : Slice S} {scope finalScope : Scope} {i cursor finalCursor : Usize}
    (h : silLoop scope source target i cursor = .ok (finalScope, source.len, finalCursor)) :
    silWalk source target i scope cursor source.len finalScope finalCursor := by
  rw [check.body.Readers.sil_sequence_loop.eq_def] at h
  by_cases live : i < source.len
  · rw [ite_eq_left live] at h
    obtain ⟨node, read, h⟩ := bindOk h
    obtain ⟨⟨next, nextScope⟩, checked, h⟩ := bindOk h
    cases next with
    | none =>
      cases Result.ok_injective h
      exact (lt_irrefl _ live).elim
    | some next =>
      obtain ⟨j, increment, rest⟩ := bindOk h
      have jVal : j.val = i.val + 1 := by simpa using addValue increment
      exact .visit (sliceIndex read) jVal checked (silLoopSound rest)
  · rw [ite_eq_right live] at h
    cases Result.ok_injective h
    exact .done _ _ _
termination_by source.val.length - i.val
decreasing_by
  change i.val < source.val.length at live
  omega

/-- A successful Sil sequence covers its two slices exactly. -/
theorem silSequenceSound
    {source target : Slice S} {scope finalScope : Scope}
    (h : silSequence scope source target = .ok (true, finalScope)) :
    silCoverage source target scope finalScope := by
  rw [check.body.Readers.sil_sequence.eq_def] at h
  obtain ⟨⟨scope', i, cursor⟩, ran, h⟩ := bindOk h
  change (if i = source.len then .ok (decide (cursor = target.len), scope')
    else .ok (false, scope')) = Result.ok (true, finalScope) at h
  by_cases complete : i = source.len
  · rw [ite_eq_left complete] at h
    obtain ⟨atEnd, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have cursorEq : cursor = target.len := of_decide_eq_true atEnd
    subst i cursor
    exact silLoopSound ran
  · rw [ite_eq_right complete] at h
    cases Result.ok_injective h

local notation "routesLoop" => check.body.Readers.routes_loop transitions bindings codec
  functionsApi values sourceApi namesApi readers names key
local notation "routeWalk" => RouteWalk functionsApi values transitions bindings codec
  namesApi sourceApi readers names key
local notation "routeCoverage" => RouteCoverage functionsApi values transitions bindings codec
  namesApi sourceApi readers names key

private theorem routesLoopSound
    {scope : Scope} {source : Slice SourceRoute} {target : Slice S}
    {selectors finalSelectors : Selectors} {i cursor finalCursor : Usize}
    (h : routesLoop scope selectors source target cursor i = .ok (some finalCursor, finalSelectors))
    (bound : i ≤ source.len) :
    routeWalk scope source target i selectors cursor source.len finalSelectors finalCursor := by
  rw [check.body.Readers.routes_loop.eq_def] at h
  by_cases live : i < source.len
  · rw [ite_eq_left live] at h
    obtain ⟨node, read, h⟩ := bindOk h
    obtain ⟨⟨next, nextSelectors⟩, checked, h⟩ := bindOk h
    cases next with
    | none => cases Result.ok_injective h
    | some next =>
      obtain ⟨j, increment, rest⟩ := bindOk h
      have jVal : j.val = i.val + 1 := by simpa using addValue increment
      have liveVal : i.val < source.val.length := live
      have jBound : j ≤ source.len := show j.val ≤ source.val.length by omega
      exact .visit (sliceIndex read) jVal checked (routesLoopSound rest jBound)
  · rw [ite_eq_right live] at h
    have finish : i = source.len := le_antisymm bound (le_of_not_gt live)
    cases Result.ok_injective h
    subst i
    exact .done _ _ _
termination_by source.val.length - i.val
decreasing_by omega

/-- The route list consumes the segment between the incoming cursor and the
returned cursor, with one invocation per authored route in order. -/
theorem routesSound
    {scope : Scope} {source : Slice SourceRoute} {target : Slice S}
    {selectors finalSelectors : Selectors} {cursor next : Usize}
    (h : check.body.Readers.routes transitions bindings codec functionsApi values sourceApi namesApi
      readers names key scope selectors source target cursor = .ok (some next, finalSelectors)) :
    routeCoverage scope source target selectors cursor finalSelectors next :=
  routesLoopSound h (show (0#usize).val ≤ source.val.length by simp)


local notation "scopedAuthored" => ScopedAuthored functionsApi values transitions bindings codec
  namesApi sourceApi readers names key
local notation "scopedSil" => ScopedSil functionsApi values transitions bindings codec
  namesApi sourceApi readers names key
local notation "scopedBlock" => check.body.Readers.scoped_block transitions bindings codec
  functionsApi values sourceApi namesApi readers names key
local notation "authoredIf" => check.body.Readers.authored_if transitions bindings codec
  functionsApi values sourceApi namesApi readers names key
local notation "elseBranch" => check.body.Readers.else_branch transitions bindings codec
  functionsApi values sourceApi namesApi readers names key

theorem scopedBlockSound
    {source : Slice Authored} {target : Slice S}
    {scope finalScope : Scope} {selectors finalSelectors : Selectors}
    (h : scopedBlock scope selectors source target = .ok (true, finalScope, finalSelectors)) :
    scopedAuthored source target (scope, selectors) (finalScope, finalSelectors) := by
  rw [check.body.Readers.scoped_block.eq_def] at h
  obtain ⟨⟨valid, innerScope, innerSelectors⟩, checked, restored⟩ := bindOk h
  obtain ⟨rfl, states⟩ := Prod.mk.inj (Result.ok_injective restored)
  exact ⟨(innerScope, innerSelectors), authoredBlockSound checked, states.symm⟩

theorem silBlockSound {source target : Slice S} {scope finalScope : Scope}
    (h : check.body.Readers.sil_block transitions bindings codec functionsApi values sourceApi
      namesApi readers names key scope source target = .ok (true, finalScope)) :
    scopedSil source target scope finalScope := by
  rw [check.body.Readers.sil_block.eq_def] at h
  obtain ⟨⟨valid, inner⟩, checked, restored⟩ := bindOk h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective restored)
  exact ⟨inner, silSequenceSound checked, rfl⟩

theorem elseBranchSound
    {source : Authored} {target : Slice S}
    {scope finalScope : Scope} {selectors finalSelectors : Selectors}
    (h : elseBranch scope selectors source target = .ok (true, finalScope, finalSelectors)) :
    ElseCoverage functionsApi values transitions bindings codec namesApi sourceApi readers names key
      source target (scope, selectors) (finalScope, finalSelectors) := by
  rw [check.body.Readers.else_branch.eq_def] at h
  obtain ⟨view, readView, h⟩ := bindOk h
  cases view <;> try (exact (rejected h).elim)
  next body => exact .inl ⟨body, readView, scopedBlockSound h⟩
  next condition yes no =>
    by_cases single : target.len = 1#usize
    · simp only [single, ite_true] at h
      obtain ⟨retained, readTarget, h⟩ := bindOk h
      have one : target.val.length = 1 := by
        simpa using congrArg UScalar.val single
      have atZero := sliceIndex readTarget
      have exactNodes : target.val = [retained] := by
        cases nodes : target.val with
        | nil => simp [nodes] at one
        | cons first tail =>
          have : tail = [] := List.length_eq_zero_iff.mp (by simpa [nodes] using one)
          subst tail
          have : first = retained := by simpa [nodes] using atZero
          simp [this]
      exact .inr ⟨condition, yes, no, retained, readView, exactNodes, h⟩
    · simp only [single, ite_false] at h
      exact (rejected h).elim

/-- Successful authored conditionals cover both retained arms. An else-if
uses the same theorem on the sole statement in the retained else arm. -/
theorem authoredIfSound
    {condition : E} {yes : Authored} {no : Option Authored} {target : S}
    {scope finalScope : Scope} {selectors finalSelectors : Selectors}
    (h : authoredIf scope selectors condition yes no target =
      .ok (true, finalScope, finalSelectors)) :
    IfCoverage functionsApi values transitions bindings codec namesApi sourceApi readers names key
      condition yes no target (scope, selectors) (finalScope, finalSelectors) := by
  rw [check.body.Readers.authored_if.eq_def] at h
  obtain ⟨command, readCommand, h⟩ := bindOk h
  cases command <;> try (exact (rejected h).elim)
  rename_i retainedYes retainedNo
  obtain ⟨view, readView, h⟩ := bindOk h
  cases view <;> try (exact (rejected h).elim)
  rename_i authoredYes
  obtain ⟨operand, readOperand, h⟩ := bindOk h
  cases operand <;> try (exact (rejected h).elim)
  rename_i test
  obtain ⟨same, checkedTerm, h⟩ := bindOk h
  cases same
  case false =>
    rw [ite_eq_right Bool.false_ne_true] at h
    exact (rejected h).elim
  rw [ite_eq_left (show true = true from rfl)] at h
  obtain ⟨⟨thenOk, thenScope, thenSelectors⟩, thenChecked, h⟩ := bindOk h
  cases thenOk
  case false => exact (rejected h).elim
  refine ⟨retainedYes, retainedNo, authoredYes, test, (thenScope, thenSelectors),
    readCommand, readView, readOperand, checkedTerm, scopedBlockSound thenChecked, ?_⟩
  cases no <;> cases retainedNo <;> try (exact (rejected h).elim)
  · have states := (Prod.mk.inj (Result.ok_injective h)).2
    exact states.symm
  · exact elseBranchSound h


private theorem advanced {State : Type*} {valid : Bool} {cursor next : Usize} {state after : State}
    (h : (if valid then do
      let j ← cursor + 1#usize
      Result.ok (some j, state)
      else Result.ok (none, state)) = .ok (some next, after)) :
    valid = true ∧ next.val = cursor.val + 1 ∧ after = state := by
  cases valid with
  | false =>
    have impossible := (Prod.mk.inj (Result.ok_injective h)).1
    cases impossible
  | true =>
    obtain ⟨j, added, rest⟩ := bindOk h
    obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective rest)
    cases Option.some.inj same
    exact ⟨rfl, by simpa using addValue added, rfl⟩

private theorem rejectedStep {State : Type*} {state after : State} {next : Usize}
    (h : Result.ok ((none : Option Usize), state) = .ok (some next, after)) : False := by
  cases (Prod.mk.inj (Result.ok_injective h)).1

local notation "serveCheck" => check.body.Readers.serve transitions bindings codec
  functionsApi values sourceApi namesApi readers names key

theorem serveSound {entrypoint : F} {position : Usize} {node : Authored}
    {source : Slice S} {answer : E} {target : S} {scope finalScope : Scope}
    (h : serveCheck scope node position source answer target entrypoint = .ok (true, finalScope)) :
    ServeCoverage functionsApi values transitions bindings codec namesApi sourceApi readers names key
      entrypoint position node source answer target scope finalScope := by
  unfold check.body.Readers.serve at h
  obtain ⟨method, readMethod, h⟩ := bindOk h
  cases method <;> try (exact (rejected h).elim)
  rename_i method
  obtain ⟨parameter, readParameter, h⟩ := bindOk h
  cases parameter <;> try (exact (rejected h).elim)
  rename_i parameter
  obtain ⟨bus, kind⟩ := parameter
  cases kind <;> try (exact (rejected h).elim)
  obtain ⟨site, readSite, h⟩ := bindOk h
  obtain ⟨⟨retMethod, sameSite⟩, comparedSite, h⟩ := bindOk h
  cases sameSite
  case false => exact (rejected h).elim
  have ⟨methodEq, siteEq⟩ : retMethod = method ∧ site = some method.site := by
    cases site with
    | none => cases Result.ok_injective comparedSite
    | some site =>
      obtain ⟨left, right⟩ := site
      obtain ⟨valid, compared, returned⟩ := bindOk comparedSite
      obtain ⟨methodEq, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
      change (if left = method.site.1 then
          if right = method.site.2 then .ok true else .ok false
        else .ok false) = Result.ok true at compared
      by_cases leftEq : left = method.site.1
      · rw [ite_eq_left leftEq] at compared
        by_cases rightEq : right = method.site.2
        · exact ⟨methodEq.symm, by rw [leftEq, rightEq]⟩
        · rw [ite_eq_right rightEq] at compared
          cases Result.ok_injective compared
      · rw [ite_eq_right leftEq] at compared
        cases Result.ok_injective compared
  rw [methodEq] at h
  rw [siteEq] at readSite
  obtain ⟨retained, checkedCodec, h⟩ := bindOk h
  cases retained <;> try (exact (rejected h).elim)
  rename_i retained
  obtain ⟨width, widthRead, h⟩ := bindOk h
  have widthEq : width = (match method.method.result with | .FixedBytes n => some n | _ => none) := by
    cases shape : method.method.result <;> rw [shape] at widthRead <;>
      exact (Result.ok_injective widthRead).symm
  subst width
  obtain ⟨⟨validPrefix, inner⟩, checkedPrefix, h⟩ := bindOk h
  cases validPrefix
  case false => exact (rejected h).elim
  obtain ⟨validAnswer, checkedAnswer, h⟩ := bindOk h
  obtain ⟨rfl, restored⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨method, bus, retained, inner, readMethod, readParameter, readSite, checkedCodec,
    silSequenceSound checkedPrefix, checkedAnswer, restored.symm⟩

/-- The next cursor and state reflect the actual kind of authored statement
read at this position. Nested coverage can be recovered from these cases
at every step of an authored walk. -/
theorem authoredStepSound
    {target : Slice S} {entrypoint : Option F} {node : Authored} {position cursor next : Usize}
    {before after : BodyState}
    (h : AuthoredStep functionsApi values transitions bindings codec namesApi sourceApi
      readers names key target entrypoint node position before cursor after next) :
    ∃ view, sourceApi.authored readers.source node = .ok view ∧
      AuthoredCase functionsApi values transitions bindings codec namesApi sourceApi readers names key
        target entrypoint node position before cursor after next view := by
  obtain ⟨scope, selectors⟩ := before
  obtain ⟨finalScope, finalSelectors⟩ := after
  unfold AuthoredStep at h
  rw [check.body.Readers.authored_at.eq_def] at h
  obtain ⟨view, readView, h⟩ := bindOk h
  refine ⟨view, readView, ?_⟩
  cases view with
  | Sil stmt =>
    obtain ⟨⟨returned, inner⟩, checked, h⟩ := bindOk h
    obtain ⟨rfl, same⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact ⟨rfl, checked⟩
  | Block body =>
    by_cases past : cursor ≥ target.len
    · simp only [past, ite_true] at h
      exact (rejectedStep h).elim
    · simp only [past, ite_false] at h
      obtain ⟨stmt, readStmt, h⟩ := bindOk h
      obtain ⟨command, readCommand, h⟩ := bindOk h
      cases command <;> try (exact (rejectedStep h).elim)
      rename_i actual
      obtain ⟨⟨valid, innerScope, innerSelectors⟩, checked, h⟩ := bindOk h
      obtain ⟨validEq, advanced, states⟩ := advanced h
      rw [validEq] at checked
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj states
      exact ⟨stmt, actual, sliceIndex readStmt, advanced, readCommand, scopedBlockSound checked⟩
  | If condition yes no =>
    by_cases past : cursor ≥ target.len
    · simp only [past, ite_true] at h
      exact (rejectedStep h).elim
    · simp only [past, ite_false] at h
      obtain ⟨stmt, readStmt, h⟩ := bindOk h
      obtain ⟨⟨valid, innerScope, innerSelectors⟩, checked, h⟩ := bindOk h
      obtain ⟨validEq, advanced, states⟩ := advanced h
      rw [validEq] at checked
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj states
      exact ⟨stmt, sliceIndex readStmt, advanced, authoredIfSound checked⟩
  | Become routes | ForeignBecome routes =>
    obtain ⟨⟨returned, innerSelectors⟩, checked, h⟩ := bindOk h
    obtain ⟨rfl, same⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact ⟨rfl, routesSound checked⟩
  | Serve authoredPrefix answer =>
    by_cases past : cursor ≥ target.len
    · simp only [past, ite_true] at h
      exact (rejectedStep h).elim
    · simp only [past, ite_false] at h
      cases entrypoint with
      | none => exact (rejectedStep h).elim
      | some entry =>
        obtain ⟨stmt, readStmt, h⟩ := bindOk h
        obtain ⟨⟨valid, innerScope⟩, checked, h⟩ := bindOk h
        obtain ⟨validEq, advanced, states⟩ := advanced h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj states
        rw [validEq] at checked
        exact ⟨entry, stmt, rfl, sliceIndex readStmt, advanced, rfl, serveSound checked⟩
  | Unchecked output =>
    obtain ⟨handle, readHandle, h⟩ := bindOk h
    cases handle <;> try (exact (rejectedStep h).elim)
    obtain ⟨same, equalBytes, h⟩ := bindOk h
    cases same
    case false => exact (rejectedStep h).elim
    have outputEq := byteEq _ _ equalBytes
    obtain ⟨cursorEq, states⟩ := Prod.mk.inj (Result.ok_injective h)
    rw [← outputEq] at readHandle
    exact ⟨readHandle, states.symm, (Option.some.inj cursorEq).symm⟩


private theorem stepGuard {α State : Type*} {p : Prop} [Decidable p]
    {more : Result (Option α × State)} {before after : State} {out : α}
    (h : (if p then more else .ok (none, before)) = .ok (some out, after)) :
    p ∧ more = .ok (some out, after) := by
  split at h
  · exact ⟨by assumption, h⟩
  · cases (Prod.mk.inj (Result.ok_injective h)).1

private theorem stepUnless {α State : Type*} {p : Prop} [Decidable p]
    {more : Result (Option α × State)} {before after : State} {out : α}
    (h : (if p then .ok (none, before) else more) = .ok (some out, after)) :
    ¬p ∧ more = .ok (some out, after) := by
  split at h
  · cases (Prod.mk.inj (Result.ok_injective h)).1
  · exact ⟨by assumption, h⟩

/-- The Sil control case checks its head, then covers the entire nested
block, loop body, or pair of branches. -/
theorem silChildrenSound {source target : S} {scope finalScope : Scope}
    (h : check.body.Readers.sil_children transitions bindings codec functionsApi values sourceApi
      namesApi readers names key scope source target = .ok (true, finalScope)) :
    SilChildrenCoverage functionsApi values transitions bindings codec namesApi sourceApi readers
      names key source target scope finalScope := by
  rw [check.body.Readers.sil_children.eq_def] at h
  obtain ⟨left, readLeft, h⟩ := bindOk h
  obtain ⟨right, readRight, h⟩ := bindOk h
  refine ⟨left, right, readLeft, readRight, ?_⟩
  cases left with
  | Block leftBody =>
    cases right with
    | Block rightBody => exact silBlockSound h
    | _ => exact (rejected h).elim
  | For leftBody =>
    cases right with
    | For rightBody => exact silBlockSound h
    | _ => exact (rejected h).elim
  | If leftBody leftElse =>
    cases right with
    | If rightBody rightElse =>
      obtain ⟨⟨valid, middle⟩, yes, h⟩ := bindOk h
      cases valid
      case false => exact (rejected h).elim
      refine ⟨middle, silBlockSound yes, ?_⟩
      cases leftElse <;> cases rightElse <;> try (exact (rejected h).elim)
      · exact (Prod.mk.inj (Result.ok_injective h)).2.symm
      · exact silBlockSound h
    | _ => exact (rejected h).elim
  | _ => exact (rejected h).elim

theorem silControlSound {source target : S} {scope finalScope : Scope}
    (h : check.body.Readers.sil_control transitions bindings codec functionsApi values sourceApi
      namesApi readers names key scope source target = .ok (true, finalScope)) :
    SilControlCoverage functionsApi values transitions bindings codec namesApi sourceApi readers
      names key source target scope finalScope := by
  rw [check.body.Readers.sil_control.eq_def] at h
  obtain ⟨⟨validHead, headScope⟩, checkedHead, h⟩ := bindOk h
  cases validHead
  case false => exact (rejected h).elim
  obtain ⟨⟨validChildren, inner⟩, checkedChildren, h⟩ := bindOk h
  obtain ⟨rfl, restored⟩ := Prod.mk.inj (Result.ok_injective h)
  have checked := Preservation.sound functionsApi values namesApi readers.syntax readers.values
    names key
  exact ⟨headScope, inner, checkedHead, checked.head checkedHead, silChildrenSound checkedChildren,
    restored.symm⟩

private theorem getSliceNode {target : Slice S} {cursor : Usize} {node : S}
    (h : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice S) target cursor =
      .ok (some node)) : target.val[cursor.val]? = some node :=
  Result.ok_injective h

private theorem noneOfNotSome {α : Type*} {m : Option α}
    (absent : ¬core.option.Option.is_some m = true) : m = none := by
  cases m with
  | none => rfl
  | some _ => exact (absent rfl).elim

/-- Successful bind expansion uses the returned guard plan, checks its
operands in the incoming scope, and returns the checked binder state. -/
theorem bindingAtSound {node : S} {target : Slice S} {scope finalScope : Scope}
    {cursor next : Usize}
    (h : check.body.Readers.binding_at transitions bindings codec functionsApi values sourceApi
      namesApi readers names key scope node target cursor = .ok (some next, finalScope)) :
    BindingCoverage functionsApi values transitions bindings codec namesApi sourceApi readers names key
      target node scope cursor finalScope next := by
  unfold check.body.Readers.binding_at at h
  obtain ⟨checked, plan, h⟩ := bindOk h
  cases checked <;> try (exact (rejectedStep h).elim)
  rename_i checked
  obtain ⟨leftModifier, readLeftModifier, h⟩ := bindOk h
  obtain ⟨noLeft, h⟩ := stepUnless h
  have leftAbsent : leftModifier = none := noneOfNotSome noLeft
  rw [leftAbsent] at readLeftModifier
  obtain ⟨retained, readRetained, h⟩ := bindOk h
  obtain ⟨rightModifier, readRightModifier, h⟩ := bindOk h
  obtain ⟨noRight, h⟩ := stepUnless h
  have rightAbsent : rightModifier = none := noneOfNotSome noRight
  rw [rightAbsent] at readRightModifier
  obtain ⟨_, indexTerm, h⟩ := bindOk h
  obtain ⟨sameIndex, h⟩ := stepGuard h
  rw [sameIndex] at indexTerm
  let hashAccepted : Prop :=
    match checked.hash with
    | none => True
    | some (source, actual) =>
      check.body.Readers.term transitions bindings codec functionsApi values sourceApi namesApi
        readers names key scope source actual = .ok true
  cases hash : checked.hash <;> rw [hash] at h
  case' none =>
    have verifiedHash : hashAccepted := by simp [hashAccepted, hash]
  case' some operands =>
    obtain ⟨left, right⟩ := operands
    obtain ⟨_, compared, h⟩ := bindOk h
    obtain ⟨sameHash, h⟩ := stepGuard h
    have verifiedHash : hashAccepted := by
      simp only [hashAccepted, hash]
      exact sameHash ▸ compared
  all_goals
    obtain ⟨leftBinder, readLeft, h⟩ := bindOk h
    cases leftBinder <;> try (exact (rejectedStep h).elim)
    rename_i left
    obtain ⟨rightBinder, readRight, h⟩ := bindOk h
    cases rightBinder <;> try (exact (rejectedStep h).elim)
    rename_i right
    obtain ⟨binding, readBinding, h⟩ := bindOk h
    obtain ⟨⟨valid, updated⟩, installed, h⟩ := bindOk h
    cases valid <;> try (exact (rejectedStep h).elim)
    obtain ⟨sameCursor, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨checked, retained, left, right, binding, plan, (Option.some.inj sameCursor).symm,
      sliceIndex readRetained, readLeftModifier, readRightModifier, indexTerm, ?_,
      readLeft, readRight, readBinding, installed⟩
    exact verifiedHash

/-- Success for a single route uses the source reader's facts and the
retained state operand returned by the transition matcher. -/
theorem routeStepSound
    {scope : Scope} {target : Slice S} {node : SourceRoute} {position cursor next : Usize}
    {before after : Selectors}
    (h : RouteStep functionsApi values transitions bindings codec namesApi sourceApi
      readers names key scope target node position before cursor after next) :
    RouteChecked functionsApi values transitions bindings codec namesApi sourceApi readers names key
      scope target node before cursor after next := by
  unfold RouteStep check.body.Readers.route_at at h
  obtain ⟨route, readRoute, h⟩ := bindOk h
  cases route <;> try (exact (rejectedStep h).elim)
  rename_i plan
  obtain ⟨⟨selector, visible⟩, readVisible, h⟩ := bindOk h
  have observed : selector = plan.selector ∧ (match plan.selector with
      | none => visible = false
      | some id => check.body.Selectors.contains before id = .ok visible) := by
    cases choice : plan.selector with
    | none =>
      rw [choice] at readVisible
      have both := Prod.mk.inj (Result.ok_injective readVisible)
      exact ⟨both.1.symm, both.2.symm⟩
    | some id =>
      rw [choice] at readVisible
      obtain ⟨flag, readFlag, same⟩ := bindOk readVisible
      obtain ⟨sameSelector, rfl⟩ := Prod.mk.inj (Result.ok_injective same)
      exact ⟨sameSelector.symm, readFlag⟩
  obtain ⟨selectorEq, visibility⟩ := observed
  subst selector
  obtain ⟨matched, checked, h⟩ := bindOk h
  cases matched <;> try (exact (rejectedStep h).elim)
  rename_i matched
  have finish
      (operands : match matched.source with
        | none => True
        | some actual => ∃ state, plan.state = some state ∧
          check.body.Readers.term transitions bindings codec functionsApi values sourceApi namesApi
            readers names key scope state actual = .ok true)
      (returned : (match plan.selector with
        | none => Result.ok (some matched.next, before)
        | some id => if visible then Result.ok (some matched.next, before) else do
          let updated ← check.body.Selectors.insert before id
          Result.ok (some matched.next, updated)) = .ok (some next, after)) :
      RouteChecked functionsApi values transitions bindings codec namesApi sourceApi readers names key
        scope target node before cursor after next := by
    have state : next = matched.next ∧
        (match plan.selector with
          | none => after = before
          | some id => if visible then after = before else check.body.Selectors.insert before id = .ok after) := by
      cases selected : plan.selector with
      | none =>
        rw [selected] at returned
        have ⟨same, final⟩ := Prod.mk.inj (Result.ok_injective returned)
        exact ⟨(Option.some.inj same).symm, final.symm⟩
      | some id =>
        rw [selected] at returned
        cases visible
        · obtain ⟨updated, inserted, returned⟩ := bindOk returned
          have ⟨same, final⟩ := Prod.mk.inj (Result.ok_injective returned)
          exact ⟨(Option.some.inj same).symm, final ▸ inserted⟩
        · have ⟨same, final⟩ := Prod.mk.inj (Result.ok_injective returned)
          exact ⟨(Option.some.inj same).symm, final.symm⟩
    exact ⟨plan, visible, matched, readRoute, visibility, checked, state.1, operands, state.2⟩
  cases actual : matched.source with
  | none =>
    simp only [actual] at h
    exact finish (by rw [actual]; trivial) h
  | some actual =>
    simp only [actual] at h
    cases sourceState : plan.state with
    | none =>
      rw [sourceState] at h
      exact (rejectedStep h).elim
    | some state =>
      rw [sourceState] at h
      obtain ⟨_, compared, h⟩ := bindOk h
      obtain ⟨same, h⟩ := stepGuard h
      exact finish (by rw [actual]; exact ⟨state, sourceState, same ▸ compared⟩) h

/-- A Sil step either consumes a marker, a checked binding expansion, or a
single retained statement whose children are covered when it has any. -/
theorem silStepSound {target : Slice S} {node : S} {position cursor next : Usize}
    {scope finalScope : Scope}
    (h : SilStep functionsApi values transitions bindings codec namesApi sourceApi readers names key
      target node position scope cursor finalScope next) :
    SilCase functionsApi values transitions bindings codec namesApi sourceApi readers names key
      target node scope cursor finalScope next := by
  unfold SilStep at h
  rw [check.body.Readers.sil_at.eq_def] at h
  obtain ⟨marker, readMarker, h⟩ := bindOk h
  cases marker
  case true =>
    obtain ⟨eq, restored⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .inl ⟨readMarker, restored.symm, (Option.some.inj eq).symm⟩
  obtain ⟨binding, _, h⟩ := bindOk h
  cases binding
  case true =>
    have coverage := bindingAtSound h
    have plan := coverage
    obtain ⟨checked, _, _, _, _, accepted, rfl, _⟩ := plan
    have span := BodyRange.bindingRange accepted
    exact .inr (.inl ⟨coverage, span.1, span.2⟩)
  obtain ⟨actual, readActual, h⟩ := bindOk h
  cases actual <;> try (exact (rejectedStep h).elim)
  rename_i actual
  obtain ⟨isControl, readControl, h⟩ := bindOk h
  obtain ⟨⟨inner, valid⟩, checked, h⟩ := bindOk h
  obtain ⟨ok, step, final⟩ := advanced h
  subst valid finalScope
  refine .inr (.inr ⟨actual, getSliceNode readActual, step, ?_⟩)
  cases isControl
  · obtain ⟨⟨valid, returned⟩, compared, results⟩ := bindOk checked
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective results)
    have proof := Preservation.sound functionsApi values namesApi readers.syntax readers.values
      names key
    exact .inl ⟨compared, proof.statement compared⟩
  · obtain ⟨⟨valid, returned⟩, compared, results⟩ := bindOk checked
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective results)
    exact .inr (silControlSound compared)


/-- Any source index inside the walk has a checked invocation at that
index. This lookup does not require replaying the extracted loop. -/
theorem visitSource {Node State : Type*} {source : List Node}
    {Step : Node → Usize → State → Usize → State → Usize → Prop}
    {start stop cursor finalCursor : Usize} {before after : State}
    (walk : Walk source Step start before cursor stop after finalCursor)
    {i : Nat} (within : start.val ≤ i ∧ i < stop.val) :
    ∃ pos node state fromCursor nextState toCursor,
      pos.val = i ∧ source[i]? = some node ∧ Step node pos state fromCursor nextState toCursor := by
  induction walk with
  | done => omega
  | @visit pos following stop before intermediate after cursor next final node read advance checked _ ih =>
    by_cases here : i = pos.val
    · subst i
      exact ⟨pos, node, before, cursor, intermediate, next, rfl, read, checked⟩
    · exact ih ⟨by omega, within.2⟩

/-- Move from a source walk to a retained partition using a local cursor
invariant. The bound is propagated using the actual returned cursor. -/
theorem partitionWalk {Node State : Type*} {source : List Node} {length : Nat}
    {Step : Node → Usize → State → Usize → State → Usize → Prop}
    {start stop cursor finalCursor : Usize} {before after : State}
    (each : ∀ {node i before cursor after next}, cursor.val ≤ length →
      Step node i before cursor after next → Span length cursor next)
    (walk : Walk source Step start before cursor stop after finalCursor)
    (bound : cursor.val ≤ length) :
    Partition source length Step start before cursor stop after finalCursor ∧
      Span length cursor finalCursor := by
  induction walk with
  | done => exact ⟨.done _ _ _, le_rfl, bound⟩
  | visit read increment checked _ ih =>
    have span := each bound checked
    obtain ⟨rest, finalSpan⟩ := ih span.2
    exact ⟨.visit read increment ⟨checked, span⟩ rest, span.1.trans finalSpan.1, finalSpan.2⟩

/-- Every retained position in the partition belongs to a step's range.
The successive half-open ranges also make these assignments disjoint. -/
theorem visitRetained {Node State : Type*} {source : List Node} {length : Nat}
    {Step : Node → Usize → State → Usize → State → Usize → Prop}
    {start stop cursor finalCursor : Usize} {before after : State}
    (walk : Partition source length Step start before cursor stop after finalCursor)
    {i : Nat} (within : cursor.val ≤ i ∧ i < finalCursor.val) :
    ∃ pos node state fromCursor nextState toCursor,
      source[pos.val]? = some node ∧ Step node pos state fromCursor nextState toCursor ∧
      fromCursor.val ≤ i ∧ i < toCursor.val := by
  induction walk with
  | done => omega
  | @visit pos following stop before intermediate after cursor next final node read _ checked _ ih =>
    by_cases here : i < next.val
    · exact ⟨pos, node, before, cursor, intermediate, next, read, checked.1, within.1, here⟩
    · exact ih ⟨by omega, within.2⟩

private theorem indexBeforeEnd {target : Slice S} {cursor : Usize} {stmt : S}
    (read : target.val[cursor.val]? = some stmt) : cursor.val < target.val.length :=
  (List.getElem?_eq_some_iff.mp read).1

/-- Every successful Sil step preserves the cursor bound. Its exact
increment is zero, one, or four according to the case that succeeded. -/
theorem silStepRange {target : Slice S} {node : S} {position cursor next : Usize}
    {scope finalScope : Scope} (bound : cursor.val ≤ target.val.length)
    (h : SilStep functionsApi values transitions bindings codec namesApi sourceApi readers names key
      target node position scope cursor finalScope next) :
    Span target.val.length cursor next := by
  rcases silStepSound h with ⟨_, _, rfl⟩ | ⟨_, step, nextBound⟩ |
    ⟨_, read, step, _⟩
  · exact ⟨le_rfl, bound⟩
  · exact ⟨by omega, nextBound⟩
  · have live := indexBeforeEnd read
    exact ⟨by omega, by omega⟩

theorem silPartition {source target : Slice S} {scope finalScope : Scope}
    (walk : silCoverage source target scope finalScope) :
    Partition source.val target.val.length
      (SilStep functionsApi values transitions bindings codec namesApi sourceApi readers names key target)
      0#usize scope 0#usize source.len finalScope target.len :=
  (partitionWalk (fun bound checked => silStepRange bound checked) walk (by simp)).1

theorem routeStepRange
    {scope : Scope} {target : Slice S} {node : SourceRoute} {position cursor next : Usize}
    {before after : Selectors}
    (h : RouteStep functionsApi values transitions bindings codec namesApi sourceApi
      readers names key scope target node position before cursor after next) :
    cursor.val < next.val ∧ next.val ≤ target.val.length := by
  obtain ⟨plan, visible, matched, _, _, checked, rfl, _, _⟩ := routeStepSound h
  have ⟨advanced, bound, _⟩ := BodyRange.transitionRange checked
  exact ⟨advanced, bound⟩

theorem routePartition
    {scope : Scope} {source : Slice SourceRoute} {target : Slice S}
    {before after : Selectors} {cursor next : Usize} (bound : cursor.val ≤ target.val.length)
    (h : routeCoverage scope source target before cursor after next) :
    Partition source.val target.val.length
      (RouteStep functionsApi values transitions bindings codec namesApi sourceApi readers names key scope target)
      0#usize before cursor source.len after next ∧ Span target.val.length cursor next :=
  partitionWalk (fun _ checked => ⟨(routeStepRange checked).1.le, (routeStepRange checked).2⟩) h bound

theorem authoredStepRange {target : Slice S} {entrypoint : Option F}
    {node : Authored} {position cursor next : Usize} {before after : BodyState}
    (bound : cursor.val ≤ target.val.length)
    (h : AuthoredStep functionsApi values transitions bindings codec namesApi sourceApi readers names key
      target entrypoint node position before cursor after next) :
    Span target.val.length cursor next := by
  obtain ⟨view, _, checked⟩ := authoredStepSound h
  cases view with
  | Sil stmt => exact silStepRange bound checked.2
  | Block body =>
    obtain ⟨_, _, read, step, _, _⟩ := checked
    have live := indexBeforeEnd read
    exact ⟨by omega, by omega⟩
  | If condition yes no =>
    obtain ⟨_, read, step, _⟩ := checked
    have live := indexBeforeEnd read
    exact ⟨by omega, by omega⟩
  | Become routes | ForeignBecome routes => exact (routePartition bound checked.2).2
  | Serve authoredPrefix answer =>
    obtain ⟨_, _, _, read, step, _, _⟩ := checked
    have live := indexBeforeEnd read
    exact ⟨by omega, by omega⟩
  | Unchecked output =>
    have eq : next = cursor := checked.2.2
    subst next
    exact ⟨le_rfl, bound⟩

theorem authoredPartition
    {source : Slice Authored} {target : Slice S} {entrypoint : Option F}
    {before after : BodyState} (walk : authoredCoverage source target entrypoint before after) :
    Partition source.val target.val.length
      (AuthoredStep functionsApi values transitions bindings codec namesApi sourceApi readers names key
        target entrypoint) 0#usize before 0#usize source.len after target.len :=
  (partitionWalk (fun bound checked => authoredStepRange bound checked) walk (by simp)).1

/-- Success checks the whole authored entry against the exact retained
suffix after the authenticated prelude. -/
theorem sound
    {source : Slice Authored} {entrypoint : F} {start : Usize} {before after : Scope}
    (h : check.body.check functionsApi values transitions bindings codec namesApi sourceApi
      readers names key before source entrypoint start = .ok (true, after)) :
    EntryCoverage functionsApi values transitions bindings codec namesApi sourceApi
      readers names key source entrypoint start before after := by
  unfold check.body.check at h
  obtain ⟨body, readBody, h⟩ := bindOk h
  by_cases past : start > body.len
  · rw [ite_eq_left past] at h
    cases Result.ok_injective h
  · rw [ite_eq_right past] at h
    obtain ⟨selectors, init, h⟩ := bindOk h
    obtain ⟨suffix, readSuffix, h⟩ := bindOk h
    obtain ⟨⟨valid, scope', selectors'⟩, block, h⟩ := bindOk h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have bound : start ≤ body.len := le_of_not_gt past
    have suffixSpec :=
      core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨start⟩ body bound
    rw [Slice.index_SliceIndexRangeFromUsizeSliceInst] at readSuffix
    rw [readSuffix, spec_ok] at suffixSpec
    exact ⟨body, suffix, selectors, (scope', selectors'), readBody, bound, suffixSpec.1,
      init, authoredPartition (authoredBlockSound block), rfl⟩

end Body
