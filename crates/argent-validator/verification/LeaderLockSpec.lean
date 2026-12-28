import InputOpeningSpec

namespace LeaderLock

open Lineage

/-- For the coin opened by this read, a lock check against the expected actor's
width-correct payload identifies the actor that executed. Binding equates the
presented script with the expected opening, and unambiguity identifies the actor
from the two width-correct framings of that script. -/
def Sound : Prop :=
  ∀ {h p seen coin actual env script expected payload},
    Binding h p seen → Unambiguous p → InputOpening.Read h p seen coin actual env script →
    expected ∈ p.actors → payload.length = p.width expected →
    coin.lockingScript = h.lock ((p.frame expected).redeem payload) → actual = expected

end LeaderLock
