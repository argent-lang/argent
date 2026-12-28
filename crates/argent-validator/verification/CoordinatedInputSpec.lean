import InvokedSpec
import LedgerProjectionSpec
import OwnershipTraceSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)
open LedgerProjection (Transaction Payment project spentAt)

namespace CoordinatedInput

/-- The transaction projection labels continuations by spent outpoint.
No input may appear twice, so counting an outpoint counts exactly the
outputs of its authorizing input. -/
def owners (tx : Transaction) : List Nat :=
  (project tx).outputs.map Lineage.Continuation.owner

/-- Every continuation of the tracked covenant names this absolute
input position as authorizer. Unrelated outputs are outside the claim. -/
def Owns (tx : Transaction) (active : Nat) : Prop :=
  ∀ out ∈ tx.outputs, ∀ i coin, out.authorizer = some i →
    spentAt tx i = some coin → i = active

def Sound : Prop :=
  ∀ {b : Build} {t : Invoked.Target b} {entries resolved k} {d : PathRun.Context b}
    {tx live covenant},
    Selection.Readers b → Invoked.Origin t entries resolved k →
    LedgerProjection.Valid tx live → LedgerProjection.Reads tx d.effects.world →
    ReaderRule5.Coordinated b.api.SourceInst b.reader k.decl →
    OwnershipTrace.Primitives b.api.SourceInst.SilInst b.reader (PathRun.view k)
      d.call.runtime d.call.domain d.effects.world.active (project tx).outputs.length
      (LedgerProjection.positions d.effects.world.active tx.outputs).length covenant →
    EntryFrame.Empty d.initial → PathRun.Runs k d → Owns tx d.effects.world.active

end CoordinatedInput
