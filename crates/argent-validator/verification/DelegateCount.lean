import DelegateCountSpec
import ReaderDelegate

open Aeneas Aeneas.Std Aeneas.Std.WP Validator Statements ControlRun ReaderProof
open FrameRun (State)

namespace DelegateCount

open Validator.delegate (Guard Seen validate_loop)

private def pending (seen : Seen) : List Guard :=
  [.BindActiveCovenant, .MinInputs 2#i64, .ActiveDiffersFromSlot 0#i64,
    .BindLeaderSlot 0#i64, .UseLeader, .AuthorizedCount 0#i64].drop
    (match seen with
    | .Start => 0
    | .Covenant => 1
    | .Count => 2
    | .Position => 3
    | .LeaderBound => 4
    | .LeaderUsed => 5)

/-- The accepting scan finds the remaining required guards in order. -/
private theorem scan (body : Slice Guard) (xs : List Guard) (i : Usize) (seen : Seen)
    (suffix : body.val.drop i.val = xs) (accepted : validate_loop body i seen = .ok true) :
    ∃ tail, strip xs = pending seen ++ tail := by
  induction xs generalizing i seen with
  | nil =>
    have done : ¬ i < body.len := by
      change ¬ i.val < body.val.length
      simp at suffix
      omega
    simp [validate_loop.eq_def, done] at accepted
  | cons g rest ih =>
    have inside : i.val < body.val.length := by
      by_contra outside
      rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt outside)] at suffix
      contradiction
    rw [List.drop_eq_getElem_cons inside] at suffix
    obtain ⟨head, tail⟩ := List.cons.inj suffix
    rw [validate_loop.eq_def, ite_eq_left (show i < body.len from inside)] at accepted
    obtain ⟨actual, read, accepted⟩ := bindOk accepted
    obtain ⟨_, returned, elem⟩ := specReturn (Slice.index_usize_spec body i inside)
    have same := (Result.ok_injective (read.symm.trans returned)).trans (elem.trans head)
    subst actual
    have next (phase : Seen)
        (run : (do let j ← i + 1#usize; validate_loop body j phase) = .ok true) :
        ∃ remaining, strip rest = pending phase ++ remaining := by
      have room : i.val + (1#usize).val ≤ Usize.max := by
        have max := body.property
        simp
        omega
      obtain ⟨j, read, continued⟩ := bindOk run
      obtain ⟨_, added, val⟩ := specReturn (Usize.add_spec room)
      have index : j.val = i.val + 1 := by
        simpa using (congrArg UScalar.val (Result.ok_injective (read.symm.trans added))).trans val
      exact ih j phase (by simpa [index] using tail) continued
    have more (phase : Seen)
        (run : (do let j ← i + 1#usize; validate_loop body j phase) = .ok true)
        (kept : strip (g :: rest) = g :: strip rest)
        (expected : pending seen = g :: pending phase) :
        ∃ remaining, strip (g :: rest) = pending seen ++ remaining := by
      obtain ⟨remaining, ordered⟩ := next phase run
      refine ⟨remaining, ?_⟩
      rw [kept, ordered, expected]
      rfl
    cases g with
    | Unsupported => simp at accepted
    | Unrelated => exact next _ accepted
    | BindActiveCovenant =>
      cases seen <;> first | exact more _ accepted rfl rfl | simp at accepted
    | UseLeader =>
      cases seen <;> first | exact more _ accepted rfl rfl | simp at accepted
    | MinInputs literal | ActiveDiffersFromSlot literal | BindLeaderSlot literal =>
      cases seen <;> dsimp only at accepted <;> try solve | simp at accepted
      split at accepted <;> first | exact more _ accepted rfl rfl | simp at accepted
    | AuthorizedCount literal =>
      cases seen <;> dsimp only at accepted <;> try solve | simp at accepted
      split at accepted
      · exact ⟨strip rest, rfl⟩
      · simp at accepted

/-- The scan accepts after the six required guards, with no constraint on
later observations. -/
theorem layout {obs : Slice Guard} (h : Validator.delegate.validate obs = .ok true) :
    ∃ tail, strip obs.val = [.BindActiveCovenant, .MinInputs 2#i64,
      .ActiveDiffersFromSlot 0#i64, .BindLeaderSlot 0#i64, .UseLeader,
      .AuthorizedCount 0#i64] ++ tail :=
  scan obs obs.val 0#usize .Start (by simp) h

private theorem stripSublist (obs : List Guard) : (strip obs).Sublist obs := by
  induction obs with
  | nil => exact .slnil
  | cons guard rest ih =>
    cases guard <;> first | exact .cons_cons _ ih | exact .cons _ ih

private theorem executes {A S E Ty V T : Type} {sil : ast.Sil A S E} {a : A}
    {d : View S E Ty} {m : Model S E Ty V T} {count : Nat}
    {index state : Slice U8} {actor : check.identity.Identity}
    {xs : List S} {obs : List Guard} {initial final : State Bytes V}
    (law : EmptyGuard.ExactLaw sil a d m count)
    (shapes : List.Forall₂ (ReaderDelegate.GuardShape sil a index state actor) xs obs)
    (zero : Guard.AuthorizedCount 0#i64 ∈ obs)
    (run : Run d m.entry (Plain d m) (.sequence xs) initial (.next final)) : count = 0 := by
  induction shapes generalizing initial with
  | nil => simp at zero
  | cons shape _ ih =>
    cases run with
    | step head tail =>
      rcases List.mem_cons.mp zero with same | later
      · rw [← same] at shape
        obtain ⟨condition, stmt, left, right, comparison, active, literal⟩ := shape
        have exactShape : ReaderOutputs.ExactSyntax sil a _ 0#i64 :=
          ⟨condition, left, right, stmt, comparison, active, literal⟩
        simpa using law exactShape head
      · exact ih later tail

theorem sound : Sound := by
  intro A F C Decl Input Output Auth Route S E M Id Err ModelEntry Resolved Ty V T api view
    a model source entry target d m count body initial final kind accepted bodyRead law run
  obtain ⟨actual, index, state, actor, obs, context, shapes, checked⟩ :=
    ReaderDelegate.acceptedProjection a api view model source entry target kind accepted
  have same := Result.ok_injective (context.1.symm.trans bodyRead)
  subst actual
  obtain ⟨_, order⟩ := layout checked
  have zero : Guard.AuthorizedCount 0#i64 ∈ strip obs.val := by simp [order]
  exact executes law shapes ((stripSublist obs.val).subset zero) run

end DelegateCount
