import BranchCallSpec
import ConditionalRead

open Aeneas Aeneas.Std Validator

namespace BranchCall

theorem sound : Sound := by
  intro b x r t vm z layouts h p seen live tx runs accepted fixed checked laws initialized
    ledger events i coin spent
  obtain ⟨e, entries, resolved, k, matched⟩ :=
    CheckedSpend.sound accepted fixed laws initialized ledger events spent
  refine ⟨e, entries, resolved, k, matched, ?_⟩
  intro n node test yes no method read branch root localLaws
  obtain ⟨_, atInput, exec⟩ := events spent
  cases Option.some.inj (matched.selected.symm.trans atInput)
  obtain ⟨lo, l, mid, s, flag, trace, index, arm, paths⟩ :=
    ConditionalRead.paths accepted fixed checked laws ledger exec matched read branch localLaws
  have answer := (paths (.call root)).2
  rw [localLaws.domain, ← e.d.call.flags] at answer
  exact ⟨lo, l, mid, s, flag, trace, index, arm, answer⟩

end BranchCall
