import WirePairSpec
import ReaderBus
import WireValue

open Aeneas Aeneas.Std Validator
open check.codec (Method)

namespace WirePair

/-- Both offsets follow from the same ordered parameter widths, even
though the two checker invocations can be in different contracts. -/
theorem sameOffset {V : Type} {c : WireValue.Codec V} {method : Method}
    {i j sent data}
    (left : Wire.PayloadBoundary method i) (right : Wire.PayloadBoundary method j)
    (args : WireValue.EncodeList c method.params.val sent data) : i = j := by
  obtain ⟨_, _, _, _, _, _, ls, _, lo, _⟩ := left
  obtain ⟨_, _, _, _, _, _, rs, _, ro, _⟩ := right
  have sizes := WireValue.roundTripList args
  apply UScalar.eq_of_val_eq
  rw [lo, ro, sizes.length ls, sizes.length rs]

theorem Served.checked {A F C D I O X R S E M Id Err Entry Resolved : Type}
    {api : ast.Program A F C D I O X R S E}
    {dispatchApi : check.bus.Dispatch M X Id Err Entry Resolved}
    {a target dispatch entry body script bus position method}
    (served : Served api a target dispatchApi dispatch entry body script bus position method) :
    (∀ j, ReaderBus.Serves a api.SourceInst body j ↔ j = position) ∧ Frame method script bus := by
  rcases ReaderBus.verified api a target dispatchApi dispatch entry body script bus
      served.enabled served.accepted served.runs with
    ⟨none, _⟩ | ⟨pos, declared, unique, identified, length, framed, selected⟩
  · exact False.elim (none position served.site)
  have atSite := (unique position).mp served.site
  subst pos
  cases Option.some.inj (Result.ok_injective (served.signature.symm.trans identified))
  exact ⟨unique, length, by simpa [header, alloc.vec.Vec.deref] using framed.2, selected⟩

theorem agree {V : Type} {c : WireValue.Codec V} {method : Method}
    {script bus sent received provided returned}
    (frame : Frame method script bus)
    (caller : WireReader.Observed c method script sent returned)
    (server : WireServer.Observed c method bus received provided) :
    received = sent ∧ returned = provided := by
  obtain ⟨i, data, left, prefixEq, writeArgs, readResult⟩ := caller
  obtain ⟨j, right, readArgs, writeResult⟩ := server
  cases sameOffset left right writeArgs
  have frame : Wire.FrameObservations method i script bus data
      (bus.slice i.val method.statement_len.val) :=
    ⟨frame.length, frame.first, prefixEq, rfl⟩
  exact (WireValue.sound (c := c) left frame ⟨writeArgs, readArgs, writeResult, readResult⟩).2

theorem sound : Sound := by
  intro A Func Contract Decl Input Output Auth Route S E M Id Err Entry EntryModel V
    api a target dispatchApi dispatch entry body script bus position method c
    sent received provided returned served caller server
  exact agree served.checked.2 caller server

end WirePair
