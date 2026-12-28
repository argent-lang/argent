import MatchedFocusSpec
import FirstConditionSpec
import LiveCallSpec
import CodecProgramSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)
open DelegatePair (Input)
open LedgerProjection (Transaction)
open check.values.dispatch (Method)

namespace BranchCall

/-- The adapter interprets each resolved method in the actor's schema. -/
structure Table (b : Build) extends CodecProgram.Readers b where
  schema : b.Id → Method → check.codec.Method

variable {b : Build} (t : Table b)

variable (tx : Transaction) (i : Nat) (e : Input b) (k : EntryPath.Cut b)

abbrev world := MatchedReply.world tx e.d.effects.wire i (t.schema e.t.owner)
variable (h : Lineage.Hashes) (p : Lineage.Plan) (n : Nat)

local notation "site" => MatchedFocus.site h p tx i e k

/-- The local interpretation at a reached condition. No Boolean,
chosen arm, reader run or server result is supplied. -/
structure Laws : Prop where
  reader : k.bodyFacts.readers.codec = t.reader
  domain : e.d.effects.wire.domain = e.d.call.domain
  catalog : ∀ {helpers}, t.schemas.reader_schemas b.model e.t.owner = .ok (some helpers) →
    DispatchLink.Catalog (alloc.vec.Vec.deref helpers) b.names b.model k.bodyFacts.key (world t tx i e)
  source : ∀ {lo l mid}, EntryFocus.Trace site n lo l mid →
    DispatchRun.Source b.values.TermsInst b.names k.bodyFacts.readers.values b.model
      k.bodyFacts.key e.d.effects.wire.domain (e.d.effects.eval l)
      (DispatchLink.service (world t tx i e))
  target : ∀ {lo l mid s scope}, EntryFocus.Trace site n lo l mid →
    (EntryWindow.rest site)[lo.val]? = some s → FrameRun.Related scope l mid →
    (PathRun.call k e.d).runtime.valid s mid →
    DispatchLink.Target b.codec k.bodyFacts.readers.codec e.t.contract
      b.values.TermsInst b.names k.bodyFacts.readers.values b.model k.bodyFacts.key
      (world t tx i e) (e.d.call.runtime.dst s mid)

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
        Laws t (vm.ledger tx) i e k h p n →
        Taken t (vm.ledger tx) i e k h p n test method

end BranchCall
