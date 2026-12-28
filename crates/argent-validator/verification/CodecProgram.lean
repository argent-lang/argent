import CodecProgramSpec
import Complete
import Wire

open Aeneas Aeneas.Std Validator ReaderProof
open Selection (Build)

namespace CodecProgram

variable {b : Build} {r : Readers b}

private theorem entrySound {id : b.Id} {contract : b.Contract} {i : Usize} {decl : b.Decl}
    (accepted : check.codec.entry b.codec b.dispatch r.serves r.reader b.model id decl i contract =
      .ok (.Ok ())) : Entry r id contract i decl := by
  unfold check.codec.entry at accepted
  obtain ⟨resolved | _, resolvedRead, accepted⟩ := bindOk accepted <;> simp at accepted
  obtain ⟨_ | authored, bodyRead, accepted⟩ := bindOk accepted <;> simp at accepted
  obtain ⟨_ | _, checked, accepted⟩ := bindOk accepted <;> simp at accepted
  exact ⟨resolved, authored, resolvedRead, bodyRead,
    Wire.serveSound b.codec r.reader r.serves b.model decl resolved authored contract checked⟩

private theorem entriesSound {id : b.Id} {contract : b.Contract} {entries : Slice b.Decl}
    {start : Usize}
    (accepted : check.codec.actor_loop b.codec b.dispatch r.serves r.reader b.model
      id contract entries start = .ok (.Ok ())) :
    ∀ i : Usize, start ≤ i → i < entries.len → ∃ decl,
      entries.val[i.val]? = some decl ∧ Entry r id contract i decl := by
  rw [check.codec.actor_loop.eq_def] at accepted
  intro index fromStart inside
  have startLive : start < entries.len := lt_of_le_of_lt fromStart inside
  rw [ite_eq_left startLive] at accepted
  obtain ⟨declaration, read, accepted⟩ := bindOk accepted
  obtain ⟨⟨⟩ | _, entryOk, accepted⟩ := bindOk accepted <;> simp at accepted
  obtain ⟨next, added, rest⟩ := bindOk accepted
  by_cases here : index = start
  · subst index
    exact ⟨declaration, sliceIndex read, entrySound entryOk⟩
  · exact entriesSound rest index (Complete.nextLe added fromStart here) inside
termination_by entries.val.length - start.val
decreasing_by
  have := Complete.increment added
  change start.val < entries.val.length at startLive
  omega

private theorem actorSound {id : b.Id} {contract : b.Contract}
    (accepted : check.codec.actor b.codec b.dispatch r.serves r.schemas r.reader b.model
      id contract = .ok (.Ok ())) : Actor r id contract := by
  unfold check.codec.actor at accepted
  obtain ⟨_ | helpers, inventory, accepted⟩ := bindOk accepted <;> simp at accepted
  obtain ⟨_ | _, checked, accepted⟩ := bindOk accepted <;> simp at accepted
  obtain ⟨entries | _, declared, accepted⟩ := bindOk accepted <;> simp at accepted
  refine ⟨⟨helpers, inventory, checked, Wire.sound b.codec r.reader contract _ checked⟩,
    entries, declared, ?_⟩
  intro i inside
  exact entriesSound accepted i (Nat.zero_le _) inside

private theorem actorsSound {count start : Usize}
    (accepted : check.codec.program_loop b.codec b.dispatch r.serves r.schemas b.contracts
      r.reader b.model b.compiled count start = .ok (.Ok ())) :
    ∀ index : Usize, start ≤ index → index < count → ∃ id label contract,
      b.dispatch.ModelInst.actor b.model index = .ok (some (id, label)) ∧
      b.contracts.contract b.compiled id = .ok (.Ok contract) ∧ Actor r id contract := by
  rw [check.codec.program_loop.eq_def] at accepted
  intro index fromStart inside
  have startLive : start < count := lt_of_le_of_lt fromStart inside
  rw [ite_eq_left startLive] at accepted
  obtain ⟨_ | ⟨id, label⟩, actorRead, accepted⟩ := bindOk accepted <;> simp at accepted
  obtain ⟨contract | _, contractRead, accepted⟩ := bindOk accepted <;> simp at accepted
  obtain ⟨⟨⟩ | _, actorOk, accepted⟩ := bindOk accepted <;> simp at accepted
  obtain ⟨next, added, rest⟩ := bindOk accepted
  by_cases here : index = start
  · subst index
    exact ⟨id, label, contract, actorRead, contractRead, actorSound actorOk⟩
  · exact actorsSound rest index (Complete.nextLe added fromStart here) inside
termination_by count.val - start.val
decreasing_by
  have := Complete.increment added
  change start.val < count.val at startLive
  omega

theorem sound : Sound := by
  intro b r accepted
  unfold Accepted check.codec.program at accepted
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
    Actor r id contract := by
  obtain ⟨_, read', actors⟩ := sound accepted
  cases Result.ok_injective (read.symm.trans read')
  obtain ⟨_, _, _, owner', lookup', checked⟩ := actors i bound
  cases Option.some.inj (Result.ok_injective (owner.symm.trans owner'))
  cases Result.ok_injective (lookup.symm.trans lookup')
  exact checked

end CodecProgram
