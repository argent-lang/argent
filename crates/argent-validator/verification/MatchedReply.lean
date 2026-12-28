import MatchedReplySpec
import ServedTrace
import Reply

open Aeneas Aeneas.Std Validator

namespace MatchedReply

private theorem align {V : Type} {c : WireValue.Codec V} {left right script data}
    (same : WireAlias.Compatible c left right) (frame : WirePair.Frame left script data) :
    WirePair.Frame right script data := by
  obtain ⟨size, first, selected⟩ := frame
  refine ⟨size.trans (congrArg UScalar.val same.statementLen), ?_, ?_⟩
  · rw [← same.pushHeader]
    exact first
  · simpa only [Bus.selected, Array.to_slice, same.methodId] using selected

theorem sound : Sound := by
  intro b tx e active i schema method mode receiver args result chosen reply
    h p seen runs coin entries resolved k position node stmts answer service
    matched atNode read site serves compatible
  obtain ⟨j, script, slot, found, caller⟩ := reply
  cases Reply.unique chosen slot
  obtain ⟨_, _, _, _, actual, frame, observed, ran⟩ :=
    ServedTrace.sound matched atNode read site serves
  cases Option.some.inj (found.symm.trans actual)
  obtain ⟨rfl, rfl⟩ :=
    WirePair.agree (align compatible frame) caller (WireAlias.observed compatible observed)
  exact ran

end MatchedReply
