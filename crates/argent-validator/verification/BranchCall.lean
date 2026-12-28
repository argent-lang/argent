import BranchCallSpec
import MatchedCondition
import LiveCall
import CodecProgram
import CheckedSpend

open Aeneas Aeneas.Std Validator

namespace BranchCall

theorem sound : Sound := by
  intro b x r t vm z layouts h p seen live tx runs accepted fixed checked laws initialized
    ledger events i coin spent
  obtain ⟨e, entries, resolved, k, matched⟩ :=
    CheckedSpend.sound accepted fixed laws initialized ledger events spent
  refine ⟨e, entries, resolved, k, matched, ?_⟩
  intro node test yes no method first branch root localLaws
  obtain ⟨_, atInput, exec⟩ := events spent
  cases Option.some.inj (matched.selected.symm.trans atInput)
  obtain ⟨_, _, _, app, bound, actor, lookup, _⟩ := exec.inputs.valid.spend.event.selected
  obtain ⟨⟨helpers, inventory, codec, _⟩, _⟩ := CodecProgram.selected checked app bound actor lookup
  rw [← localLaws.reader] at codec
  obtain ⟨s, mid, y, flag, index, aligned, valid, _, checked, point, evaluated, arm⟩ :=
    MatchedCondition.sound laws.selection exec matched first branch
  have ctx : LiveCall.Context k (vm.ledger tx) e.d.effects.wire i (t.schema e.t.owner)
      (e.d.effects.eval e.d.source) (e.d.call.runtime.dst s mid)
      e.t.contract (alloc.vec.Vec.deref helpers) :=
    ⟨codec, localLaws.catalog inventory, localLaws.source, localLaws.target index aligned valid⟩
  refine ⟨s, mid, flag, index, arm, LiveCall.sound ctx checked root ?_ evaluated⟩
  rw [localLaws.domain]
  exact point

end BranchCall
