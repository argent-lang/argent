import CheckedHistorySpec
import CheckedTransaction
import DynamicExit

namespace CheckedHistory

theorem sound : Sound := by
  intro b x r vm z layouts h p seen accepted fixed laws
  obtain ⟨paths, step⟩ := CheckedTransaction.sound accepted fixed laws
  refine ⟨paths, ?_⟩
  intro authority genesis initial live items
  induction items generalizing live with
  | nil =>
    intro before _
    rw [Verified]
    exact ⟨before, Lineage.sound before⟩
  | cons item rest ih =>
    intro before evidence
    rw [Inputs] at evidence
    obtain ⟨ledger, events, more⟩ := evidence
    obtain ⟨all, result⟩ := step before ledger events
    have calls := DynamicExit.sound laws.names (fun spent read => by
      obtain ⟨_, atInput, execution⟩ := events spent
      cases Option.some.inj (read.symm.trans atInput)
      exact execution.inputs.valid.spend.event.selected) all
    rw [Verified]
    refine ⟨before, Lineage.sound before, all, ?_⟩
    by_cases called : DynamicExit.Called (vm.ledger item.tx) item.runs
    · exact .inl ⟨called, calls.mp called⟩
    obtain ⟨localStep, after, _⟩ := result.resolve_left (mt calls.mpr called)
    exact .inr ⟨called, localStep, ih after (more called)⟩

end CheckedHistory
