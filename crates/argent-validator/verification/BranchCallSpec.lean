import MatchedConditionSpec
import LiveCallSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)
open DelegatePair (Input)
open LedgerProjection (Transaction)
open check.values.dispatch (Method)

namespace BranchCall

/-- The compiler uses its retained contract as the codec reader's contract.
The adapter also supplies the helper inventory and method schemas by actor. -/
structure Table (b : Build) where
  contract : b.Contract → b.CodecContract
  reader : b.L
  helpers : b.Id → Slice check.codec.Helper
  schema : b.Id → Method → check.codec.Method

variable {b : Build} (t : Table b)

/-- The for-each-actor loop of the codec adapter is still trusted. The
inner check is the production codec validator on this actor's contract. -/
def Accepted : Prop :=
  ∀ {app i owner label contract},
    b.dispatch.ModelInst.app b.model = .ok app → i < app.actor_count →
    b.dispatch.ModelInst.actor b.model i = .ok (some (owner, label)) →
    b.contracts.contract b.compiled owner = .ok (.Ok contract) →
    check.codec.check b.codec t.reader (t.contract contract) (t.helpers owner) = .ok true

variable (tx : Transaction) (i : Nat) (e : Input b) (k : EntryPath.Cut b)

abbrev world := MatchedReply.world tx e.d.effects.wire i (t.schema e.t.owner)
abbrev site := PathRun.window k e.d e.d.effects e.t.fn

/-- The local interpretation at the first reached condition. No Boolean,
chosen arm, reader run or server result is supplied. -/
structure Laws : Prop where
  reader : k.bodyFacts.readers.codec = t.reader
  domain : e.d.effects.wire.domain = e.d.call.domain
  catalog : DispatchLink.Catalog (t.helpers e.t.owner) b.names b.model k.bodyFacts.key (world t tx i e)
  source : DispatchRun.Source b.values.TermsInst b.names k.bodyFacts.readers.values b.model
    k.bodyFacts.key e.d.effects.wire.domain (e.d.effects.eval e.d.source)
    (DispatchLink.service (world t tx i e))
  target : ∀ {s mid}, (EntryWindow.rest (site e k))[0]? = some s →
    FrameRun.Related k.before e.d.source mid → (PathRun.call k e.d).runtime.valid s mid →
    DispatchLink.Target b.codec k.bodyFacts.readers.codec (t.contract e.t.contract)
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
    LocalBuild.Accepted x r → ArtifactLock.Accepted b z → Accepted t →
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
