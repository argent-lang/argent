import ConditionalReadSpec
import MatchedFocus
import CodecProgram
import CheckedSpend
import NestedCall
import LogicalReads

open Aeneas Aeneas.Std Validator

namespace ConditionalRead

theorem atCondition : AtConditionSound := by
  intro b x r t vm z layouts h p seen live tx runs i coin entries resolved e k n node test yes no
    accepted fixed checked laws ledger exec matched read branch localLaws
  obtain ⟨_, _, _, app, bound, actor, lookup, _⟩ := exec.inputs.valid.spend.event.selected
  obtain ⟨⟨helpers, inventory, codec, _⟩, _⟩ := CodecProgram.selected checked app bound actor lookup
  rw [← localLaws.reader] at codec
  have reached := MatchedFocus.sound accepted fixed laws ledger exec matched read
  obtain ⟨lo, scope, l, mid, s, y, flag, trace, index, aligned, valid, operand, term, point, run, arm⟩ :=
    EntryFocus.sound.condition reached branch
  refine ⟨lo, l, mid, s, y, scope, flag, alloc.vec.Vec.deref helpers, trace, index, operand, arm,
    term, ?_, ⟨codec, localLaws.catalog inventory, localLaws.source trace,
      localLaws.target trace index aligned valid⟩, ?_⟩
  · rw [localLaws.domain, ← MatchedFocus.sameEval (h := h) (p := p) (tx := vm.ledger tx)
      (i := i) (k := k)]
    exact point
  · rw [localLaws.domain, ← e.d.call.flags]
    exact run

theorem paths : PathSound := by
  intro b x r t vm z layouts h p seen live tx runs i coin entries resolved e k n node test yes no
    accepted fixed checked laws ledger exec matched read branch localLaws
  obtain ⟨lo, l, mid, s, y, scope, flag, helpers, trace, index, _, arm, compared, point, ctx, run⟩ :=
    atCondition accepted fixed checked laws ledger exec matched read branch localLaws
  exact ⟨lo, l, mid, s, flag, trace, index, arm,
    fun path => (LogicalReads.sound ctx compared point run path).2⟩

theorem sound : Sound := by
  intro b x r t vm z layouts h p seen live tx runs accepted fixed checked laws initialized
    ledger events i coin spent
  obtain ⟨e, entries, resolved, k, matched⟩ :=
    CheckedSpend.sound accepted fixed laws initialized ledger events spent
  refine ⟨e, entries, resolved, k, matched, ?_⟩
  intro n node test yes no left right op method read branch operator binary root localLaws
  obtain ⟨_, selected, exec⟩ := events spent
  cases Option.some.inj (matched.selected.symm.trans selected)
  obtain ⟨lo, l, mid, s, y, scope, flag, helpers, trace, index, operand, arm, compared, point, ctx, run⟩ :=
    atCondition accepted fixed checked laws ledger exec matched read branch localLaws
  obtain ⟨first, out, result, leftDone, done, observed⟩ :=
    NestedCall.sound ctx compared operator binary root point run
  have same := e.d.effects.wire.domain.flag_inj result
  subst out
  exact ⟨lo, l, mid, s, y, flag, first, trace, index, operand, arm, run, leftDone, done, observed⟩

end ConditionalRead
