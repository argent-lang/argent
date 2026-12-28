import ShellProgramSpec
import Complete

open Aeneas Aeneas.Std Validator ReaderProof
open Selection (Build)

namespace ShellProgram

variable {b : Build} {r : Reader b}

private theorem actorsSound {count start : Usize}
    (accepted : check.shell.program_loop b.dispatch.ModelInst r.api b.contracts
      r.state b.model b.compiled count start = .ok (.Ok ())) :
    ∀ index : Usize, start ≤ index → index < count → ∃ id label contract,
      b.dispatch.ModelInst.actor b.model index = .ok (some (id, label)) ∧
      b.contracts.contract b.compiled id = .ok (.Ok contract) ∧ Actor r id contract := by
  rw [check.shell.program_loop.eq_def] at accepted
  intro index fromStart inside
  have startLive : start < count := lt_of_le_of_lt fromStart inside
  rw [ite_eq_left startLive] at accepted
  obtain ⟨_ | ⟨id, label⟩, actorRead, accepted⟩ := bindOk accepted <;> simp at accepted
  obtain ⟨contract | _, contractRead, accepted⟩ := bindOk accepted <;> simp at accepted
  obtain ⟨inputs | _, read, accepted⟩ := bindOk accepted <;> simp at accepted
  obtain ⟨⟨⟩ | _, actorOk, accepted⟩ := bindOk accepted <;> simp at accepted
  obtain ⟨next, added, rest⟩ := bindOk accepted
  by_cases here : index = start
  · subst index
    exact ⟨id, label, contract, actorRead, contractRead, inputs, read, actorOk⟩
  · exact actorsSound rest index (Complete.nextLe added fromStart here) inside
termination_by count.val - start.val
decreasing_by
  have := Complete.increment added
  change start.val < count.val at startLive
  omega

theorem sound : Sound := by
  intro b r accepted
  unfold Accepted check.shell.program at accepted
  obtain ⟨app, read, accepted⟩ := bindOk accepted
  refine ⟨app, read, ?_⟩
  intro i inside
  exact actorsSound accepted i (Nat.zero_le _) inside

/-- Reuse the selected actor and compiled contract from the entry proof.
The two lookups are functions of the very same model and contract table. -/
theorem selected {app i id label contract} (accepted : Accepted r)
    (read : b.dispatch.ModelInst.app b.model = .ok app) (bound : i < app.actor_count)
    (owner : b.dispatch.ModelInst.actor b.model i = .ok (some (id, label)))
    (lookup : b.contracts.contract b.compiled id = .ok (.Ok contract)) :
    Actor r id contract :=
  Complete.selected (sound accepted) read bound owner lookup

end ShellProgram
