import CurrentSpec

open Aeneas Aeneas.Std Validator

namespace PeerDistance

/-- The checked peer ordinal is either a literal or the distance subtracted
from the input count for the same covenant. -/
def Ordinal {A S E : Type*} (sil : ast.Sil A S E) (a : A)
    (fromEnd : Bool) (n : Nat) (e : E) : Prop :=
  ∃ lit : I64, lit.val = (n : Int) ∧
    if fromEnd then Current.Binary sil a e .Sub
      (Current.Count sil a true) (Current.Integer sil a lit)
    else Current.Integer sil a lit e

def Sound : Prop :=
  ∀ {A S E : Type} {sil : ast.Sil A S E} {a : A}
    {e : E} {fromEnd : Bool} {slot : outputs.Slot},
    check.mixed.lookup sil a e fromEnd true = .ok (some slot) →
    slot.active = true →
    Current.Lookup sil a true (Ordinal sil a fromEnd slot.ordinal.val) e

end PeerDistance
