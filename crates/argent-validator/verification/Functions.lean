import FunctionSpec
import ReaderProof

open ReaderProof
open Aeneas Aeneas.Std Aeneas.Std.WP Validator

/-!
The function gate checks the authored prefix of every selected actor's retained
contract. In the compiler reader this prefix lists global helpers followed by
actor helpers. Coverage is relative to the count and declarations supplied by
that reader. Name uniqueness ranges over the entire retained function slice,
including generated helpers and entrypoints.
-/

namespace Functions

private theorem incrementValue {i next : Usize}
    (increment : (i + 1#usize : Result Usize) = .ok next) :
    next.val = i.val + 1 := by
  have arithmetic := UScalar.add_equiv i (1#usize)
  rw [increment] at arithmetic
  simpa using arithmetic.2.1

/-- Each successful step checks the current position and advances by one.
Induct on the distance to a requested position to establish its coverage. -/
private theorem coverRange (stop : Nat) (accepted covered : Usize → Prop)
    (step : ∀ i : Usize, i.val < stop → accepted i →
      covered i ∧ ∃ next : Usize, next.val = i.val + 1 ∧ accepted next)
    (i k : Usize) (start : i.val ≤ k.val) (bound : k.val < stop)
    (success : accepted i) : covered k := by
  generalize distance : k.val - i.val = n
  induction n generalizing i with
  | zero =>
    have same : i = k := UScalar.eq_of_val_eq (by omega)
    exact same ▸ (step i (by omega) success).1
  | succ n ih =>
    obtain ⟨_, next, advance, rest⟩ := step i (by omega) success
    exact ih next (by omega) rest (by omega)

private theorem checkedGuard {p : Prop} [Decidable p] {rest : Result Bool}
    (accepted : (if p then .ok false else rest) = .ok true) :
    ¬ p ∧ rest = .ok true := by
  by_cases h : p <;> simp_all

private theorem checkedBoolean {b : Bool} {rest : Result Bool}
    (accepted : (if b then rest else .ok false) = .ok true) :
    b = true ∧ rest = .ok true := by
  cases b <;> simp_all

private theorem bytesCompared {left right : Slice U8} {same : Bool}
    (read : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 left right = .ok same) :
    same = true ↔ left = right := by
  have comparison := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8
    left right (fun _ _ => by simp [spec_ok])
  rwa [read, spec_ok] at comparison

private theorem bytesMatch {left right : Slice U8}
    (read : core.cmp.impls.PartialEqShared.ne
      (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) left right = .ok false) :
    left = right := by
  change (do
    let same ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 left right
    Result.ok (!same)) = .ok false at read
  obtain ⟨same, compared, negated⟩ := bindOk read
  exact (bytesCompared compared).mp (by simpa using negated)

section
variable {A F C Entry Input Output Auth Route S E : Type*}
variable (syntaxApi : check.functions.Syntax A F C Entry Input Output Auth Route S E)

/-- An accepted block has equally long slices, and each pair of statements at
the same index passed the extracted statement checker. That checker invokes
the block checker recursively for blocks, loops and conditional branches. -/
theorem blockCoverage (a : A) (source target : Slice S)
    (accepted : check.functions.block syntaxApi a source target = .ok true) :
    source.val.length = target.val.length ∧
      ∀ i : Usize, i.val < source.val.length →
        ∃ lhs rhs, source.val[i.val]? = some lhs ∧ target.val[i.val]? = some rhs ∧
          check.functions.statement syntaxApi a lhs rhs = .ok true := by
  rw [check.functions.block.eq_def] at accepted
  obtain ⟨sameLength, loop⟩ := checkedGuard accepted
  refine ⟨by simpa using sameLength, ?_⟩
  intro k bound
  apply coverRange source.val.length
    (fun i => check.functions.block_loop syntaxApi a source target i = .ok true)
    _ ?_ 0#usize k (by simp) bound loop
  intro i hi h
  rw [check.functions.block_loop.eq_def, ite_eq_left (show i < source.len from hi)] at h
  obtain ⟨lhs, readLeft, h⟩ := bindOk h
  obtain ⟨rhs, readRight, h⟩ := bindOk h
  obtain ⟨matched, readMatch, h⟩ := bindOk h
  obtain ⟨rfl, h⟩ := checkedBoolean h
  obtain ⟨next, increment, rest⟩ := bindOk h
  exact ⟨⟨lhs, rhs, sliceIndex readLeft, sliceIndex readRight, readMatch⟩,
    next, incrementValue increment, rest⟩

/-- A matched block statement supplies a new pair of checked slices. -/
theorem blockStatement (a : A) (source target : S) (sourceBody : Slice S)
    (readSource : syntaxApi.command a source = .ok (.Block sourceBody))
    (accepted : check.functions.statement syntaxApi a source target = .ok true) :
    ∃ targetBody, syntaxApi.command a target = .ok (.Block targetBody) ∧
      check.functions.block syntaxApi a sourceBody targetBody = .ok true := by
  rw [check.functions.statement.eq_def, readSource, bind_ok] at accepted
  obtain ⟨targetCommand, readTarget, compared⟩ := bindOk accepted
  cases targetCommand <;> simp at compared
  case Block body => exact ⟨body, readTarget, compared⟩

/-- A matched loop statement supplies checked source and retained bodies. -/
theorem forStatement (a : A) (source target : S) (sourceBody : Slice S)
    (readSource : syntaxApi.command a source = .ok (.For sourceBody))
    (accepted : check.functions.statement syntaxApi a source target = .ok true) :
    ∃ targetBody, syntaxApi.command a target = .ok (.For targetBody) ∧
      check.functions.block syntaxApi a sourceBody targetBody = .ok true := by
  rw [check.functions.statement.eq_def, readSource, bind_ok] at accepted
  obtain ⟨targetCommand, readTarget, compared⟩ := bindOk accepted
  cases targetCommand <;> simp at compared
  case For body => exact ⟨body, readTarget, compared⟩

/-- A matched conditional has checked then branches. Both else branches are
absent, or both are present and passed the block checker. -/
theorem ifStatement (a : A) (source target : S) (sourceThen : Slice S)
    (sourceElse : Option (Slice S))
    (readSource : syntaxApi.command a source = .ok (.If sourceThen sourceElse))
    (accepted : check.functions.statement syntaxApi a source target = .ok true) :
    ∃ targetThen targetElse,
      syntaxApi.command a target = .ok (.If targetThen targetElse) ∧
      check.functions.block syntaxApi a sourceThen targetThen = .ok true ∧
      (match sourceElse, targetElse with
      | none, none => True
      | some lhs, some rhs => check.functions.block syntaxApi a lhs rhs = .ok true
      | _, _ => False) := by
  rw [check.functions.statement.eq_def, readSource, bind_ok] at accepted
  obtain ⟨targetCommand, readTarget, compared⟩ := bindOk accepted
  cases targetCommand <;> simp at compared
  case If targetThen targetElse =>
    obtain ⟨matched, checkedThen, rest⟩ := bindOk compared
    obtain ⟨rfl, checkedElse⟩ := checkedBoolean rest
    refine ⟨targetThen, targetElse, readTarget, checkedThen, ?_⟩
    cases sourceElse <;> cases targetElse <;> simp_all

/-- Each other position in the retained slice has a readable name distinct
from the authored name. Positions are compared even if the values coincide. -/
theorem uniqueName (a : A) (functions : Slice F) (index : Usize) (authoredName : Slice U8)
    (accepted : check.functions.unique syntaxApi a functions index authoredName = .ok true) :
    ∀ j : Usize, j.val < functions.val.length → j ≠ index →
      ∃ other otherName, functions.val[j.val]? = some other ∧
        syntaxApi.astProgramInst.func_name a other = .ok otherName ∧ otherName ≠ authoredName := by
  intro k bound
  apply coverRange functions.val.length
    (fun i => check.functions.unique_loop syntaxApi a functions index authoredName i = .ok true)
    _ ?_ 0#usize k (by simp) bound accepted
  intro i hi h
  rw [check.functions.unique_loop.eq_def, ite_eq_left (show i < functions.len from hi)] at h
  by_cases different : i ≠ index
  · rw [ite_eq_left (show (i != index) = true by simpa using different)] at h
    obtain ⟨other, readOther, h⟩ := bindOk h
    obtain ⟨otherName, readName, h⟩ := bindOk h
    obtain ⟨same, compared, h⟩ := bindOk h
    obtain ⟨distinct, h⟩ := checkedGuard h
    obtain ⟨next, increment, rest⟩ := bindOk h
    exact ⟨fun _ => ⟨other, otherName, sliceIndex readOther, readName,
      fun equal => distinct ((bytesCompared compared).mpr equal.symm)⟩,
      next, incrementValue increment, rest⟩
  · have same : i = index := not_not.mp different
    rw [ite_eq_right (show ¬ (i != index) = true by simp [same])] at h
    obtain ⟨next, increment, rest⟩ := bindOk h
    exact ⟨fun unequal => (unequal same).elim, next, incrementValue increment, rest⟩

/-- Acceptance of a single matching check yields the complete function
record, with all reader facts referring to the same retained function. -/
theorem functionVerification (a : A) (source : check.functions.Declaration S)
    (functions : Slice F) (index : Usize)
    (accepted : check.functions.matches_function syntaxApi a source functions index = .ok true) :
    ∃ target, FunctionVerified syntaxApi a source functions index target := by
  unfold check.functions.matches_function at accepted
  obtain ⟨target, readTarget, h⟩ := bindOk accepted
  obtain ⟨⟨attributes, tuple, arity⟩, readSignature, h⟩ := bindOk h
  obtain ⟨entrypoint, readEntrypoint, h⟩ := bindOk h
  obtain ⟨isHelper, h⟩ := checkedGuard h
  obtain ⟨targetName, readName, h⟩ := bindOk h
  obtain ⟨nameMismatch, compareName, h⟩ := bindOk h
  obtain ⟨noNameMismatch, h⟩ := checkedGuard h
  obtain ⟨notTuple, h⟩ := checkedGuard h
  obtain ⟨noAttributes, h⟩ := checkedGuard h
  obtain ⟨params, readParams, h⟩ := bindOk h
  obtain ⟨sameParams, h⟩ := checkedGuard h
  obtain ⟨sameArity, h⟩ := checkedGuard h
  obtain ⟨unique, nameScan, h⟩ := bindOk h
  obtain ⟨rfl, h⟩ := checkedBoolean h
  obtain ⟨body, readBody, blockAccepted⟩ := bindOk h
  have equalName : source.name = targetName := bytesMatch
    ((show nameMismatch = false by simpa using noNameMismatch) ▸ compareName)
  have paramsEq : source.params = params := UScalar.eq_of_val_eq (by simpa using sameParams)
  have attrsEq : attributes = 0#usize := UScalar.eq_of_val_eq (by simpa using noAttributes)
  have tupleEq : tuple = false := by simpa using notTuple
  have arityEq : arity = source.returns := UScalar.eq_of_val_eq (by simpa using sameArity)
  exact ⟨target, {
    position := sliceIndex readTarget
    helper := by simpa [show entrypoint = false by simpa using isHelper] using readEntrypoint
    targetName := by simpa [← equalName] using readName
    parameters := paramsEq.symm ▸ readParams
    signature := by simpa only [attrsEq, tupleEq, arityEq] using readSignature
    unique := uniqueName syntaxApi a functions index source.name nameScan
    body := ⟨body, readBody, blockAccepted⟩
  }⟩

variable {M Id Err SourceEntry EntryModel : Type*}
variable (view : check.functions.Functions M S Id Err SourceEntry EntryModel)

/-- Actor acceptance verifies every global and actor helper in the source
reader's ordered list. -/
theorem actorVerification (a : A) (model : M) (id : Id) (sil : C)
    (accepted : check.functions.actor syntaxApi view a model id sil = .ok (.Ok ())) :
    ActorVerified syntaxApi view a model id sil := by
  unfold check.functions.actor at accepted
  obtain ⟨countResult, readCount, h⟩ := bindOk accepted
  cases countResult with
  | Err e => simp at h
  | Ok count =>
    obtain ⟨functions, readFunctions, h⟩ := bindOk h
    by_cases short : functions.len < count
    · simp [short] at h
    rw [ite_eq_right short] at h
    have enough : count.val ≤ functions.val.length := by
      change ¬ functions.val.length < count.val at short
      omega
    refine ⟨count, functions, readCount, readFunctions, enough, ?_⟩
    intro k bound
    apply coverRange count.val
      (fun i => check.functions.actor_loop syntaxApi view a model id count functions i =
        .ok (.Ok ())) _ ?_ 0#usize k (by simp) bound h
    intro i hi h
    rw [check.functions.actor_loop.eq_def, ite_eq_left (show i < count from hi)] at h
    obtain ⟨result, atIndex, rest⟩ := bindOk h
    cases result with
    | Err e => simp at rest
    | Ok success =>
      cases success
      obtain ⟨next, increment, rest⟩ := bindOk rest
      unfold check.functions.check_at at atIndex
      obtain ⟨sourceResult, readSource, matched⟩ := bindOk atIndex
      cases sourceResult with
      | Err e => simp at matched
      | Ok source =>
        obtain ⟨matched, checked, h⟩ := bindOk matched
        have pass : matched = true := by cases matched <;> simp_all
        obtain ⟨target, verified⟩ :=
          functionVerification syntaxApi a source functions i (pass ▸ checked)
        exact ⟨⟨source, target, readSource, verified⟩, next, incrementValue increment, rest⟩

variable {Compiled : Type*}
variable (contracts : check.Contracts Compiled C Id Err)

/-- The function gate reaches every selected actor and verifies its authored
functions in the retained contract returned for that actor's ID. -/
theorem programCoverage (a : A) (model : M) (compiled : Compiled)
    (accepted : check.functions.check syntaxApi view contracts a model compiled = .ok (.Ok ())) :
    ∃ app, view.ModelInst.app model = .ok app ∧
      ∀ i : Usize, i.val < app.actor_count.val →
        ∃ id label sil, view.ModelInst.actor model i = .ok (some (id, label)) ∧
          contracts.contract compiled id = .ok (.Ok sil) ∧
          ActorVerified syntaxApi view a model id sil := by
  have loop : check.functions.check_loop syntaxApi view contracts a model compiled 0#usize =
      .ok (.Ok ()) := accepted
  have first := loop
  rw [check.functions.check_loop.eq_def] at first
  obtain ⟨app, readApp, _⟩ := bindOk first
  refine ⟨app, readApp, ?_⟩
  intro k bound
  apply coverRange app.actor_count.val
    (fun i => check.functions.check_loop syntaxApi view contracts a model compiled i =
      .ok (.Ok ())) _ ?_ 0#usize k (by simp) bound loop
  intro i hi h
  rw [check.functions.check_loop.eq_def] at h
  obtain ⟨currentApp, readCurrentApp, h⟩ := bindOk h
  have sameApp : currentApp = app := Result.ok_injective (readCurrentApp.symm.trans readApp)
  subst currentApp
  rw [ite_eq_left (show i < app.actor_count from hi)] at h
  obtain ⟨selection, readActor, h⟩ := bindOk h
  cases selection with
  | none => simp at h
  | some pair =>
    obtain ⟨id, label⟩ := pair
    obtain ⟨contractResult, readContract, h⟩ := bindOk h
    cases contractResult with
    | Err e => simp at h
    | Ok sil =>
      obtain ⟨actorResult, actorAccepted, h⟩ := bindOk h
      cases actorResult with
      | Err e => simp at h
      | Ok success =>
        cases success
        obtain ⟨next, increment, rest⟩ := bindOk h
        exact ⟨⟨id, label, sil, readActor, readContract,
          actorVerification syntaxApi view a model id sil actorAccepted⟩,
          next, incrementValue increment, rest⟩

end

end Functions
