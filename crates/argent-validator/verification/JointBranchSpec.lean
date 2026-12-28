import BranchCallSpec
import JointCallSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)
open DelegatePair (Input)
open DispatchViews (Whole view)
open LedgerProjection (Transaction spentAt)
open check.values.dispatch (Method)

namespace JointBranch

variable {b : Build} (t : BranchCall.Table b) (tx : Transaction) (i : Nat)
    (e : Input b) (k : EntryPath.Cut b) (h : Lineage.Hashes) (p : Lineage.Plan) (n : Nat)

/-- The caller's execution fixes the stores, Boolean and read. A whole
transaction with the caller's value type and ledger view identifies the
physical input for this read. A checked provider at that slot can explain
the arm's Boolean using its own entry and ledger view. -/
def Replayed (test : b.Expr) (method : Method) : Prop :=
  let site := MatchedFocus.site h p tx i e k
  let schema := t.schema e.t.owner
  let wire := e.d.effects.wire
  ∃ lo l mid s flag,
    let result := e.d.call.runtime.ops.flag flag
    EntryFocus.Trace site n lo l mid ∧
    (EntryWindow.rest site)[lo.val]? = some s ∧
    FirstCondition.Arm site s mid flag ∧
    LiveCall.Observed k tx wire i schema (e.d.effects.eval l) test method result ∧
    ∀ {whole : Whole e.d.V} {owner : e.d.V},
      tx = view whole owner → DispatchViews.Order whole wire →
      FrameSelector.Header (schema method) →
      e.covenant = owner ∧
      ∃ mode receiver args j input,
        DispatchRun.Request b.values.TermsInst b.names k.bodyFacts.readers.values b.model
          k.bodyFacts.key wire.domain (e.d.effects.eval l) test method mode receiver args ∧
        DispatchViews.Chosen whole wire i receiver j mode ∧
        whole.inputs[j]? = some input ∧
        WireReader.Observed wire (schema method) input.script args result ∧
        JointCall.Answered whole wire mode receiver j (schema method) args result

/-- Fix the checked caller and locate its condition using its own execution
records and local interpretation laws. The resolved provider may have a
different build and lineage. Its obligations concern the slot established
by the read in `Replayed`, with schema alignment in `ReadService.Provides`. -/
def Sound : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {r : BuildStep.Table b} {t : BranchCall.Table b}
    {vm : ScriptRun.VM b} {z layouts h p seen live tx runs},
    LocalBuild.Accepted x r → ArtifactLock.Accepted b z → CodecProgram.Accepted t.toReaders →
    CheckedSpend.Assumptions x r z vm layouts h p seen →
    Lineage.Initialized h p live → LedgerProjection.Valid (vm.ledger tx) live →
    CheckedSpend.Events x r z vm layouts h p seen tx runs →
    ∀ {i coin}, spentAt (vm.ledger tx) i = some coin →
    ∃ e entries resolved k,
      CheckedSpend.Matched h p seen (vm.ledger tx) runs i coin e entries resolved k ∧
      ∀ {n : Nat} {node test yes no method},
        k.xs.val[n]? = some node →
        b.source.authored k.bodyFacts.readers.source node = .ok (.If test yes no) →
        DispatchSite.Root b.values.TermsInst b.names k.bodyFacts.readers.values b.model
          k.bodyFacts.key test method →
        BranchCall.Laws t (vm.ledger tx) i e k h p n →
        Replayed t (vm.ledger tx) i e k h p n test method

end JointBranch
