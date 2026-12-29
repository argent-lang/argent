import MatchedFocusSpec
import FirstConditionSpec
import LiveCallSpec
import EntryReadersSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)
open DelegatePair (Input)
open LedgerProjection (Transaction)
open check.values.dispatch (Method)

namespace BranchCall

variable {b : Build} (t : Table b)

variable (tx : Transaction) (i : Nat) (e : Input b) (k : EntryPath.Cut b)

variable (h : Lineage.Hashes) (p : Lineage.Plan) (n : Nat)

local notation "site" => MatchedFocus.site h p tx i e k

/-- A resolved call is the entire condition at index n. The same Boolean selects
the retained branch and is explained by any matching source service. -/
def Taken (test : b.Expr) (method : Method) : Prop :=
  ∃ lo l mid s flag, EntryFocus.Trace site n lo l mid ∧
    (EntryWindow.rest site)[lo.val]? = some s ∧
    FirstCondition.Arm site s mid flag ∧
    LiveCall.Observed k tx e.d.effects.wire i (t.schema e.t.owner)
      (e.d.effects.eval l) test method (e.d.call.runtime.ops.flag flag)

/-- Use the matches from a single checked transaction, including its
typed or open exits. The extra local laws are needed only at a call. -/
def Sound : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {r : BuildStep.Table b} {t : Table b}
    {vm : ScriptRun.VM b} {z layouts h p seen live tx runs},
    LocalBuild.Accepted x r → ArtifactLock.Accepted b z → CodecProgram.Accepted t.toReaders →
    CheckedSpend.Assumptions x r z vm layouts h p seen →
    Lineage.Initialized h p live → LedgerProjection.Valid (vm.ledger tx) live →
    CheckedSpend.Events x r z vm layouts h p seen tx runs →
    ∀ {i coin}, LedgerProjection.spentAt (vm.ledger tx) i = some coin →
    ∃ e entries resolved k,
      CheckedSpend.Matched h p seen (vm.ledger tx) runs i coin e entries resolved k ∧
      ∀ {n : Nat} {node test yes no method},
        k.xs.val[n]? = some node →
        b.source.authored k.bodyFacts.readers.source node = .ok (.If test yes no) →
        DispatchSite.Root b.values.TermsInst b.names k.bodyFacts.readers.values b.model
          k.bodyFacts.key test method →
        EntryReaders.Laws t (vm.ledger tx) i e k →
        Taken t (vm.ledger tx) i e k h p n test method

end BranchCall
