import LiveCallSpec
import DispatchSite
import DispatchLink
import MatchedReply

namespace LiveCall

private theorem explains {V : Type} {tx : LedgerProjection.Transaction} {wire : WireValue.Codec V}
    {i active mode receiver method schema args result}
    (slot : InputSelect.Selected wire active (DispatchLink.target mode) receiver i)
    (reply : DispatchLink.service (MatchedReply.world tx wire active schema)
      method mode receiver args result) :
    Explains tx wire i (schema method) args result := by
  intro b e same codec
  subst V
  change wire = e.d.effects.wire at codec
  subst wire
  exact MatchedReply.sound slot reply

theorem sound : Sound := by
  intro c V k tx wire active schema src dst contract helpers scope x y method result
    ctx compared root point run
  have reader := DispatchLink.observed c.codec k.bodyFacts.readers.codec contract helpers
    c.values.TermsInst c.names k.bodyFacts.readers.values c.model k.bodyFacts.key
    (MatchedReply.world tx wire active schema) dst ctx.checked ctx.catalog ctx.target
  obtain ⟨source, mode, receiver, args, sent, reply⟩ :=
    DispatchSite.sound compared root point ctx.source reader run
  obtain ⟨j, script, slot, input, observed⟩ := id reply
  exact ⟨source, mode, receiver, args, j, script, sent, slot, input, observed,
    explains slot reply⟩

end LiveCall
