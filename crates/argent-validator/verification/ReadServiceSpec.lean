import EmptyBusSpec
import ServedTraceSpec
import FrameSelectorSpec
import WireAliasSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)
open DelegatePair (Input)
open LedgerProjection (Transaction)
open check.codec (Method)

namespace ReadService

variable {b : Build} (k : EntryPath.Cut b)

/-- The guard and body adapters classify the same authored node. The
schema adapter supplies the shape of each declared method's header. -/
structure Readers : Prop where
  serve : ∀ {node}, b.api.SourceInst.authored b.reader node = .ok .Serve →
    ∃ stmts answer, b.source.authored k.bodyFacts.readers.source node = .ok (.Serve stmts answer)
  header : ∀ {pos node service}, ServiceBus.Site k pos node service →
    FrameSelector.Header service.method

/-- A reader succeeded at a tracked input with the bus enabled. The
selected entry must serve the same selector. Only the interpretation
of its schemas is conditional. -/
def Provides (h : Lineage.Hashes) (p : Lineage.Plan) (tx : Transaction) (i : Nat)
    (e : Input b) (caller : Method) (args : List e.d.V) (value : e.d.V) : Prop :=
  ∃ pos node stmts answer service,
    ServiceBus.Site k pos node service ∧
    b.source.authored k.bodyFacts.readers.source node = .ok (.Serve stmts answer) ∧
    (∀ j, ReaderBus.Serves b.reader b.api.SourceInst k.xs j ↔ j = pos) ∧
    service.method.push_header.val = caller.push_header.val ∧
    service.method.method_id.val = caller.method_id.val ∧
    (WireAlias.AlignedList e.d.effects.wire service.method.params.val caller.params.val →
      WireAlias.Aligned e.d.effects.wire service.method.result caller.result →
      ServedTrace.Ran h p tx i e k pos service stmts answer args value)

def Sound : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {r : BuildStep.Table b}
    {vm : ScriptRun.VM b} {z layouts h p seen tx i} {e : Input b}
    {runs coin entries resolved k script caller args value},
    Selection.Readers b →
    CheckedSpend.Execution x r z vm layouts h p seen tx i e →
    CheckedSpend.Matched h p seen (vm.ledger tx) runs i coin e entries resolved k →
    b.dispatch.ModelInst.has_bus b.model = .ok true → Readers k →
    BusInput.Reads vm tx i e k script → FrameSelector.Header caller →
    WireReader.Observed e.d.effects.wire caller script args value →
    Provides k h p (vm.ledger tx) i e caller args value

end ReadService
