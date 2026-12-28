import CurrentSpec

open Aeneas Aeneas.Std Validator

namespace PeerOffset

/-- The accepted loop offset is the literal added to the loop local in
an input lookup on the covenant local. -/
def Sound : Prop :=
  ∀ {A S E : Type} {sil : ast.Sil A S E} {a : A}
    {lookup : E} {ident : Slice U8} {offset : I64},
    check.peers.loop_offset sil a lookup ident = .ok (some offset) →
    Current.Lookup sil a true
      (fun ordinal => Current.Binary sil a ordinal .Add
        (Current.Integer sil a offset) (Current.Ident sil a ident)) lookup

end PeerOffset
