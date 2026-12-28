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

theorem sound : Sound := by
  intro A Func Contract Decl Input Output Auth Route S E M Id Err Entry EntryModel V
    api a target dispatchApi dispatch entry body script bus position method c
    sent received provided returned served caller server
  rcases ReaderBus.verified api a target dispatchApi dispatch entry body script bus
      served.enabled served.accepted served.runs with
    ⟨none, _⟩ | ⟨pos, declared, unique, identified, length, framed, _⟩
  · exact False.elim (none position served.site)
  have atSite := (unique position).mp served.site
  subst pos
  cases Option.some.inj (Result.ok_injective (served.signature.symm.trans identified))
  obtain ⟨i, data, left, prefixEq, writeArgs, readResult⟩ := caller
  obtain ⟨j, right, readArgs, writeResult⟩ := server
  cases sameOffset left right writeArgs
  have frame : Wire.FrameObservations method i script bus data
      (bus.slice i.val method.statement_len.val) :=
    ⟨length, by simpa [header, alloc.vec.Vec.deref] using framed.2, prefixEq, rfl⟩
  exact (WireValue.sound (c := c) left frame ⟨writeArgs, readArgs, writeResult, readResult⟩).2

end WirePair
