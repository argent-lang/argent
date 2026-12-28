import BranchCallSpec
import MatchedFocus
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
  intro n node test yes no method read branch root localLaws
  obtain ⟨_, atInput, exec⟩ := events spent
  cases Option.some.inj (matched.selected.symm.trans atInput)
  obtain ⟨_, _, _, app, bound, actor, lookup, _⟩ := exec.inputs.valid.spend.event.selected
  obtain ⟨⟨helpers, inventory, codec, _⟩, _⟩ := CodecProgram.selected checked app bound actor lookup
  rw [← localLaws.reader] at codec
  have reached := MatchedFocus.sound accepted fixed laws ledger exec matched read
  obtain ⟨lo, scope, l, mid, s, y, flag, trace, index, aligned, valid, _, term, point, evaluated, arm⟩ :=
    EntryFocus.sound.condition reached branch
  have ctx : LiveCall.Context k (vm.ledger tx) e.d.effects.wire i (t.schema e.t.owner)
      (e.d.effects.eval l) (e.d.call.runtime.dst s mid)
      e.t.contract (alloc.vec.Vec.deref helpers) :=
    ⟨codec, localLaws.catalog inventory, localLaws.source trace,
      localLaws.target trace index aligned valid⟩
  refine ⟨lo, l, mid, s, flag, trace, index, arm, LiveCall.sound ctx term root ?_ evaluated⟩
  rw [localLaws.domain, ← MatchedFocus.sameEval (h := h) (p := p) (tx := vm.ledger tx)
    (i := i) (k := k)]
  exact point

end BranchCall
