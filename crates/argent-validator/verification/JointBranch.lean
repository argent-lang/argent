import JointBranchSpec
import BranchCall
import JointCall
import InputOrder

open Aeneas Aeneas.Std Validator
open DispatchViews (Whole view)
open LedgerProjection (spentAt)

namespace JointBranch

/-- A projected spend keeps its physical position and identifies the
covenant at that position. -/
private theorem physicalOwner {V : Type} {whole : Whole V} {owner : V} {i coin}
    (spent : spentAt (view whole owner) i = some coin) :
    ∃ input, whole.inputs[i]? = some input ∧ input.covenant = some owner := by
  classical
  unfold spentAt at spent
  change ((whole.inputs.map fun input =>
    if input.covenant = some owner then some input.coin else none)[i]?).join = some coin at spent
  rw [List.getElem?_map] at spent
  cases found : whole.inputs[i]? with
  | none => simp [found] at spent
  | some input =>
    simp only [found, Option.map_some, Option.join_some] at spent
    split at spent
    next tagged => exact ⟨input, rfl, tagged⟩
    next => contradiction

theorem sound : Sound := by
  intro b x r t vm z layouts h p seen live tx runs
    accepted fixed codec laws initialized valid events i coin spent
  obtain ⟨e, entries, resolved, k, matched, takeBranch⟩ :=
    BranchCall.sound accepted fixed codec laws initialized valid events spent
  refine ⟨e, entries, resolved, k, matched, ?_⟩
  intro n node test yes no method atNode branch root localLaws
  obtain ⟨lo, l, mid, s, flag, trace, atStmt, arm, observed⟩ :=
    takeBranch atNode branch root localLaws
  refine ⟨lo, l, mid, s, flag, trace, atStmt, arm, observed, ?_⟩
  intro whole owner projection order header

  -- The recorded covenant and the caller view must track the same input.
  obtain ⟨_, atInput, execution⟩ := events spent
  cases Option.some.inj (matched.selected.symm.trans atInput)
  have members := execution.inputs.valid.spend.members
  rw [← localLaws.domain] at members
  have slots := order e.covenant _ members
  have callerSpend : spentAt (view whole owner) i = some coin := projection ▸ spent
  have recordSpend : ∃ c, spentAt (view whole e.covenant) i = some c := by
    apply InputOrder.mem_iff.mp
    rw [← slots]
    exact InputOrder.mem_iff.mpr ⟨coin, spent⟩
  obtain ⟨callerInput, atCaller, callerCovenant⟩ := physicalOwner callerSpend
  obtain ⟨_, hit⟩ := recordSpend
  obtain ⟨recordInput, atRecord, recordCovenant⟩ := physicalOwner hit
  cases Option.some.inj (atCaller.symm.trans atRecord)
  have sameOwner : e.covenant = owner := Option.some.inj (recordCovenant.symm.trans callerCovenant)

  rw [projection] at observed
  exact ⟨sameOwner, JointCall.sound order observed header⟩

end JointBranch
