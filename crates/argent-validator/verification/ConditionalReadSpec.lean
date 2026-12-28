import BranchCallSpec
import LogicalReadsSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)
open DelegatePair (Input)
open LedgerProjection (Transaction)
open check.terms (Kind)
open check.values.dispatch (Method)

namespace ConditionalRead

variable {b : Build} (t : BranchCall.Table b) (tx : Transaction) (i : Nat)
    (e : Input b) (k : EntryPath.Cut b) (h : Lineage.Hashes) (p : Lineage.Plan) (n : Nat)

local notation "site" => MatchedFocus.site h p tx i e k

/-- Keep the actual retained operand and Boolean run at this statement,
in the same stores used by the reader laws and the branch replay. -/
def AtCondition (test : b.Expr) : Prop :=
  ∃ lo l mid s y scope flag helpers, EntryFocus.Trace site n lo l mid ∧
    (EntryWindow.rest site)[lo.val]? = some s ∧
    (site).view.operand s 0#usize = .ok (some y) ∧
    FirstCondition.Arm site s mid flag ∧
    check.values.term.equivalent b.values.TermsInst b.names k.bodyFacts.readers.values
      b.model k.bodyFacts.key scope test y = .ok true ∧
    EntryValue.Point b.values.TermsInst b.names k.bodyFacts.readers.values b.model
      k.bodyFacts.key scope e.d.effects.wire.domain (e.d.effects.eval l) (e.d.call.runtime.dst s mid) test ∧
    LiveCall.Context k tx e.d.effects.wire i (t.schema e.t.owner)
      (e.d.effects.eval l) (e.d.call.runtime.dst s mid) e.t.contract helpers ∧
    e.d.call.runtime.dst s mid y (e.d.effects.wire.domain.flag flag)

/-- Obtain the local laws and checked term from this input's matched spend.
The condition can be observed at its root or through a nested operand. -/
def AtConditionSound : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {r : BuildStep.Table b} {t : BranchCall.Table b}
    {vm : ScriptRun.VM b} {z layouts h p seen live tx runs i coin entries resolved}
    {e : Input b} {k : EntryPath.Cut b} {n : Nat} {node test yes no},
    LocalBuild.Accepted x r → ArtifactLock.Accepted b z → CodecProgram.Accepted t.toReaders →
    CheckedSpend.Assumptions x r z vm layouts h p seen →
    LedgerProjection.Valid (vm.ledger tx) live →
    CheckedSpend.Execution x r z vm layouts h p seen tx i e →
    CheckedSpend.Matched h p seen (vm.ledger tx) runs i coin e entries resolved k →
    k.xs.val[n]? = some node →
    b.source.authored k.bodyFacts.readers.source node = .ok (.If test yes no) →
    BranchCall.Laws t (vm.ledger tx) i e k h p n →
    AtCondition t (vm.ledger tx) i e k h p n test

/-- One condition execution fixes the cursor, stores, result and arm
before choosing a path through its source operands. The empty path
queries the condition itself. -/
def Paths (test : b.Expr) : Prop :=
  ∃ lo l mid s flag, EntryFocus.Trace site n lo l mid ∧
    (EntryWindow.rest site)[lo.val]? = some s ∧
    FirstCondition.Arm site s mid flag ∧
    ∀ {leaf method sides},
      LogicalReads.Path b.values.TermsInst b.names k.bodyFacts.readers.values b.model
        k.bodyFacts.key leaf method sides test →
      LogicalReads.Trace b.values.TermsInst k.bodyFacts.readers.values
        e.d.effects.wire.domain (e.d.effects.eval l) leaf
        (LiveCall.Observed k tx e.d.effects.wire i (t.schema e.t.owner) (e.d.effects.eval l)
          leaf method) sides test (e.d.effects.wire.domain.flag flag)

def PathSound : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {r : BuildStep.Table b} {t : BranchCall.Table b}
    {vm : ScriptRun.VM b} {z layouts h p seen live tx runs i coin entries resolved}
    {e : Input b} {k : EntryPath.Cut b} {n : Nat} {node test yes no},
    LocalBuild.Accepted x r → ArtifactLock.Accepted b z → CodecProgram.Accepted t.toReaders →
    CheckedSpend.Assumptions x r z vm layouts h p seen →
    LedgerProjection.Valid (vm.ledger tx) live →
    CheckedSpend.Execution x r z vm layouts h p seen tx i e →
    CheckedSpend.Matched h p seen (vm.ledger tx) runs i coin e entries resolved k →
    k.xs.val[n]? = some node →
    b.source.authored k.bodyFacts.readers.source node = .ok (.If test yes no) →
    BranchCall.Laws t (vm.ledger tx) i e k h p n →
    Paths t (vm.ledger tx) i e k h p n test

/-- The logical result selects the retained statement arm. Only a reached
right operand contributes a reader observation to that result. -/
def Taken (test left right : b.Expr) (op : Kind) (method : Method) : Prop :=
  ∃ lo l mid s y flag first, EntryFocus.Trace site n lo l mid ∧
    (EntryWindow.rest site)[lo.val]? = some s ∧
    (site).view.operand s 0#usize = .ok (some y) ∧
    FirstCondition.Arm site s mid flag ∧
    e.d.call.runtime.dst s mid y (e.d.effects.wire.domain.flag flag) ∧
    e.d.effects.eval l left (e.d.effects.wire.domain.flag first) ∧
    e.d.effects.eval l test (e.d.effects.wire.domain.flag flag) ∧
    NestedCall.RightOutcome
      (fun value => LiveCall.Observed k tx e.d.effects.wire i (t.schema e.t.owner)
        (e.d.effects.eval l) right method (e.d.effects.wire.domain.flag value))
      op first flag

/-- Locate the expression through the matched input at the source position,
including earlier statements and the input's typed or open exit. -/
def Sound : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {r : BuildStep.Table b} {t : BranchCall.Table b}
    {vm : ScriptRun.VM b} {z layouts h p seen live tx runs},
    LocalBuild.Accepted x r → ArtifactLock.Accepted b z → CodecProgram.Accepted t.toReaders →
    CheckedSpend.Assumptions x r z vm layouts h p seen →
    Lineage.Initialized h p live → LedgerProjection.Valid (vm.ledger tx) live →
    CheckedSpend.Events x r z vm layouts h p seen tx runs →
    ∀ {i coin}, LedgerProjection.spentAt (vm.ledger tx) i = some coin →
    ∃ e entries resolved k,
      CheckedSpend.Matched h p seen (vm.ledger tx) runs i coin e entries resolved k ∧
      ∀ {n : Nat} {node test yes no left right op method},
        k.xs.val[n]? = some node →
        b.source.authored k.bodyFacts.readers.source node = .ok (.If test yes no) →
        (op = .And ∨ op = .Or) →
        LogicRun.Binary b.values.TermsInst k.bodyFacts.readers.values test op left right →
        DispatchSite.Root b.values.TermsInst b.names k.bodyFacts.readers.values b.model
          k.bodyFacts.key right method →
        BranchCall.Laws t (vm.ledger tx) i e k h p n →
        Taken t (vm.ledger tx) i e k h p n test left right op method

end ConditionalRead
