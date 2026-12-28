import LiveCallSpec
import InputOrderSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)
open LedgerProjection (Transaction spentAt)

namespace DispatchViews

/-- One physical input. A funding input can have no covenant. It still
occupies an absolute slot and has a SigScript. -/
structure Input (V : Type) where
  covenant : Option V
  coin : Lineage.Coin
  script : List U8

structure Whole (V : Type) where
  inputs : List (Input V)
  outputs : List LedgerProjection.Payment

variable {V : Type} (tx : Whole V)

/-- Only spent-coin visibility changes with the tracked covenant. -/
noncomputable def view (owner : V) : Transaction := by
  classical
  exact ⟨tx.inputs.map fun input => if input.covenant = some owner then some input.coin else none,
    tx.outputs, tx.inputs.map Input.script⟩

/-- VM lookup must report the ordered absolute slots for a covenant. -/
def Order (wire : WireValue.Codec V) : Prop :=
  ∀ owner slots, wire.domain.inputs owner = some slots →
    slots = InputOrder.indices (view tx owner).inputs

/-- A covenant reader reaches the first tracked input of the provider,
even when it is invisible to the caller's own ledger projection.
An explicit P2SH receiver makes no claim about a covenant. -/
def Chosen (wire : WireValue.Codec V) (active : Nat) (receiver : V) (j : Nat) :
    DispatchRun.Mode → Prop
  | .covenant => j ≠ active ∧ (∃ coin, spentAt (view tx receiver) j = some coin) ∧
      ∀ {n : Nat}, n < j → spentAt (view tx receiver) n = none
  | .input => receiver = wire.domain.num (j : Int)

/-- Both ends read one physical script. Each service explanation uses
the provider's own ledger view, with its own lineage and execution. -/
def Sound : Prop :=
  ∀ {V : Type} {tx : Whole V} {owner : V} {wire : WireValue.Codec V}
    {c : Build} {k : EntryPath.Cut c} {active schema src x method result},
    Order tx wire →
    LiveCall.Observed k (view tx owner) wire active schema src x method result →
    ∃ mode receiver args j input,
      DispatchRun.Request c.values.TermsInst c.names k.bodyFacts.readers.values c.model
        k.bodyFacts.key wire.domain src x method mode receiver args ∧
      Chosen tx wire active receiver j mode ∧ tx.inputs[j]? = some input ∧
      WireReader.Observed wire (schema method) input.script args result ∧
      ∀ provider, LiveCall.Explains (view tx provider) wire j (schema method) args result

end DispatchViews
