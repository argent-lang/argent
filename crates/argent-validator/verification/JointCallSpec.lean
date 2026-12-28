import DispatchViewsSpec
import ReadServiceSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)
open DispatchViews (Whole view)
open LedgerProjection (spentAt)
open check.codec (Method)

namespace JointCall

variable {V : Type} (tx : Whole V)

/-- A covenant receiver identifies its own provider. For an explicit
script input the application must identify a tracked coin separately. -/
def Provider (mode : DispatchRun.Mode) (receiver : V) (j : Nat) (owner : V) : Prop :=
  match mode with
  | .covenant => owner = receiver
  | .input => ∃ coin, spentAt (view tx owner) j = some coin

/-- The provider may use another app and a different ledger projection.
The selected index is fixed before its build and runs are supplied. -/
def Answered (wire : WireValue.Codec V) (mode : DispatchRun.Mode) (receiver : V)
    (j : Nat) (method : Method) (args : List V) (result : V) : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {r : BuildStep.Table b}
    {vm : ScriptRun.VM b} {z layouts h p seen live actual runs owner},
    Provider tx mode receiver j owner → vm.ledger actual = view tx owner →
    LocalBuild.Accepted x r → ArtifactLock.Accepted b z →
    CheckedSpend.Assumptions x r z vm layouts h p seen →
    Lineage.Initialized h p live → LedgerProjection.Valid (vm.ledger actual) live →
    CheckedSpend.Events x r z vm layouts h p seen actual runs →
    b.dispatch.ModelInst.has_bus b.model = .ok true →
    ∃ coin e entries resolved k, spentAt (vm.ledger actual) j = some coin ∧
      CheckedSpend.Matched h p seen (vm.ledger actual) runs j coin e entries resolved k ∧
      ∀ same : V = e.d.V, (same ▸ wire : WireValue.Codec e.d.V) = e.d.effects.wire →
        ReadService.Readers k → ∀ {script}, BusInput.Reads vm actual j e k script →
        ReadService.Provides k h p (vm.ledger actual) j e method (same ▸ args) (same ▸ result)

/-- The read from a successful caller selects an actual provider input.
Every checked bus-enabled provider at that input must serve the observed
selector. With aligned schemas its replay supplies the caller's result. -/
def Sound : Prop :=
  ∀ {V : Type} {tx : Whole V} {owner : V} {wire : WireValue.Codec V}
    {c : Build} {k : EntryPath.Cut c} {active schema src x method result},
    DispatchViews.Order tx wire →
    LiveCall.Observed k (view tx owner) wire active schema src x method result →
    FrameSelector.Header (schema method) →
    ∃ mode receiver args j input,
      DispatchRun.Request c.values.TermsInst c.names k.bodyFacts.readers.values c.model
        k.bodyFacts.key wire.domain src x method mode receiver args ∧
      DispatchViews.Chosen tx wire active receiver j mode ∧ tx.inputs[j]? = some input ∧
      WireReader.Observed wire (schema method) input.script args result ∧
      Answered tx wire mode receiver j (schema method) args result

end JointCall
