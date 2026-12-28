import MatchedConditionSpec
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
abbrev site := PathRun.window k e.d e.d.effects e.t.fn

/-- The local interpretation at the first reached condition. No Boolean,
chosen arm, reader run or server result is supplied. -/
structure Laws : Prop where
  reader : k.bodyFacts.readers.codec = t.reader
  domain : e.d.effects.wire.domain = e.d.call.domain
  catalog : ∀ {helpers}, t.schemas.reader_schemas b.model e.t.owner = .ok (some helpers) →
    DispatchLink.Catalog (alloc.vec.Vec.deref helpers) b.names b.model k.bodyFacts.key (world t tx i e)
  source : DispatchRun.Source b.values.TermsInst b.names k.bodyFacts.readers.values b.model
    k.bodyFacts.key e.d.effects.wire.domain (e.d.effects.eval e.d.source)
    (DispatchLink.service (world t tx i e))
  target : ∀ {s mid}, (EntryWindow.rest (site e k))[0]? = some s →
    FrameRun.Related k.before e.d.source mid → (PathRun.call k e.d).runtime.valid s mid →
    DispatchLink.Target b.codec k.bodyFacts.readers.codec e.t.contract
      b.values.TermsInst b.names k.bodyFacts.readers.values b.model k.bodyFacts.key
      (world t tx i e) (e.d.call.runtime.dst s mid)

/-- A resolved call is the entire first condition. The same Boolean selects
the retained branch and is explained by any matching source service. -/
def Taken (test : b.Expr) (method : Method) : Prop :=
  ∃ s mid flag, (EntryWindow.rest (site e k))[0]? = some s ∧
    FirstCondition.Arm (site e k) s mid flag ∧
    LiveCall.Observed k tx e.d.effects.wire i (t.schema e.t.owner)
      (e.d.effects.eval e.d.source) test method (e.d.call.runtime.ops.flag flag)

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
      ∀ {node test yes no method},
        k.xs.val[0]? = some node →
        b.source.authored k.bodyFacts.readers.source node = .ok (.If test yes no) →
        DispatchSite.Root b.values.TermsInst b.names k.bodyFacts.readers.values b.model
          k.bodyFacts.key test method →
        Laws t (vm.ledger tx) i e k →
        Taken t (vm.ledger tx) i e k test method

end BranchCall
