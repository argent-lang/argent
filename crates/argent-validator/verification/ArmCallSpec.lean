import ArmFocusSpec
import StatementCallSpec

open Aeneas Aeneas.Std Validator ControlRun
open DelegatePair (Input)
open EntryRun (Site)
open FrameRun (State)
open LedgerProjection (Transaction)
open RouteStep (Invocation)
open Selection (Build)
open Statements (Bytes)
open check.values.dispatch (Method)

namespace ArmCall

variable {a : Invocation} {c : Site a}

/-- The retained block's selected arm, execution point and scope exit are
all tied to the visit for this source statement. -/
structure Location {n test yes no} (taken : ArmFocus.Taken c n test yes no)
    (xs : Slice a.X) (m : Nat) (node : a.X) where
  ys : Slice a.S
  names : List Bytes
  final : State Bytes a.V
  selected : (if taken.flag then some taken.thenBody else taken.elseBody) = some ys
  ending : Lifetime.Ending c.view c.call.runtime.entry ys.val names
  cleanup : taken.after = FrameRun.leave names taken.target final
  visit : ArmFocus.Visit c xs ys taken.source taken.target final m node

variable {b : Build} (t : BranchCall.Table b) (tx : Transaction) (i : Nat)
    (e : Input b) (k : EntryPath.Cut b) (h : Lineage.Hashes) (p : Lineage.Plan)

local notation "site" => MatchedFocus.site h p tx i e k
local notation "world" => BranchCall.world t tx i e

variable {n : Nat} {test : b.Expr} {yes : b.Auth} {no : Option b.Auth}
    (taken : ArmFocus.Taken (MatchedFocus.site h p tx i e k) n test yes no)
    (xs : Slice b.Auth) (m : Nat) (node : b.Auth) (stmt : b.Stmt)

/-- Interpret the call primitives on the same transaction at an actual
arm visit. Execution of the child and the values it produces are derived. -/
structure Laws : Prop where
  reader : k.bodyFacts.readers.codec = t.reader
  domain : e.d.effects.wire.domain = e.d.call.domain
  catalog : ∀ {helpers}, t.schemas.reader_schemas b.model e.t.owner = .ok (some helpers) →
    DispatchLink.Catalog (alloc.vec.Vec.deref helpers) b.names b.model k.bodyFacts.key world
  source : ∀ (loc : Location taken xs m node),
    DispatchRun.Source b.values.TermsInst b.names k.bodyFacts.readers.values b.model
      k.bodyFacts.key e.d.effects.wire.domain (e.d.call.runtime.src stmt loc.visit.source)
      (DispatchLink.service world)
  target : ∀ (loc : Location taken xs m node) {s},
    loc.ys.val[loc.visit.lo.val]? = some s →
    (PathRun.call k e.d).runtime.valid s loc.visit.target →
    DispatchLink.Target b.codec k.bodyFacts.readers.codec e.t.contract
      b.values.TermsInst b.names k.bodyFacts.readers.values b.model k.bodyFacts.key world
      (e.d.call.runtime.dst s loc.visit.target)

/-- One reached arm statement consumes the reply of the resolved method.
The retained result is true for a requirement and is installed by an
initialized declaration. A matching source service explains the reply. -/
def Called (kind : StatementCall.Kind) (x : b.Expr) (method : Method) : Prop :=
  ∃ loc : Location taken xs m node, ∃ s y post value,
    loc.ys.val[loc.visit.lo.val]? = some s ∧
    (PathRun.view k).operand s 0#usize = .ok (some y) ∧
    ArmFocus.Exec site (.statement s) loc.visit.target (.next post) ∧
    e.d.call.runtime.dst s loc.visit.target y value ∧
    StatementCall.Effect site kind s loc.visit.target post value ∧
    LiveCall.Observed k tx e.d.effects.wire i (t.schema e.t.owner)
      (e.d.call.runtime.src stmt loc.visit.source) x method value

/-- The parent conditional and child statement are taken from one matched
entry. The Boolean follows from execution of the condition. The query
chooses a source index within the block selected by that Boolean. -/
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
      ∀ {n parent test yes no},
        k.xs.val[n]? = some parent →
        b.source.authored k.bodyFacts.readers.source parent = .ok (.If test yes no) →
        ∃ taken : ArmFocus.Taken (MatchedFocus.site h p (vm.ledger tx) i e k) n test yes no,
          ∀ {arm xs} {m : Nat} {node stmt kind operand method},
            (if taken.flag then some yes else no) = some arm →
            b.source.authored k.bodyFacts.readers.source arm = .ok (.Block xs) →
            xs.val[m]? = some node →
            b.source.authored k.bodyFacts.readers.source node = .ok (.Sil stmt) →
            (PathRun.view k).command stmt = .ok (StatementCall.Kind.command kind) →
            check.bind.is_binding b.bindings k.bodyFacts.readers.bindings stmt = .ok false →
            (PathRun.view k).operand stmt 0#usize = .ok (some operand) →
            DispatchSite.Root b.values.TermsInst b.names k.bodyFacts.readers.values b.model
              k.bodyFacts.key operand method →
            Laws t (vm.ledger tx) i e k h p taken xs m node stmt →
            Called t (vm.ledger tx) i e k h p taken xs m node stmt kind operand method

end ArmCall
