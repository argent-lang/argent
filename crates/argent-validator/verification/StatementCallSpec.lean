import BranchCallSpec

open Aeneas Aeneas.Std Validator ControlRun
open Selection (Build)
open DelegatePair (Input)
open LedgerProjection (Transaction)
open EntryRun (Site)
open RouteStep (Invocation)
open FrameRun (State Related)
open check.functions (Command)
open check.values (Scope)
open check.values.dispatch (Method)

namespace StatementCall

inductive Kind where
  | require
  | initialized

def Kind.command : Kind → Command S
  | .require => .Require
  | .initialized => .Let true

variable {a : Invocation} (c : Site a)

/-- A requirement evaluates to true and leaves the store unchanged.
An initialized declaration installs the observed value under its binder. -/
def Effect (kind : Kind) (s : a.S) (mid post : State Statements.Bytes a.V)
    (value : a.V) : Prop :=
  match kind with
  | .require => value = c.call.runtime.ops.flag true ∧ post = mid
  | .initialized => ∃ binder, c.view.binder s 0#usize = .ok (some binder) ∧
      post = { mid with frame := Store.put mid.frame value (.symbol binder.name) }

/-- The statement and both operand reads come from one checked entry.
The two incoming stores are those after the prefixes of that entry's replay. -/
structure Reached (n : Nat) (stmt : a.S) (kind : Kind) (x : a.E) where
  lo : Usize
  scope : Scope
  source : State Usize a.V
  mid : State Statements.Bytes a.V
  target : a.S
  operand : a.E
  value : a.V
  post : State Statements.Bytes a.V
  trace : EntryFocus.Trace c n lo source mid
  index : (EntryWindow.rest c)[lo.val]? = some target
  related : Related scope source mid
  sourceRead : c.view.operand stmt 0#usize = .ok (some x)
  targetRead : c.view.operand target 0#usize = .ok (some operand)
  ran : Run c.view c.call.runtime.entry (right c.view c.call.runtime)
    (.statement target) mid (.next post)
  evaluated : c.call.runtime.dst target mid operand value
  effect : Effect c kind target mid post value

variable {b : Build} (t : BranchCall.Table b) (tx : Transaction) (i : Nat)
    (e : Input b) (k : EntryPath.Cut b) (h : Lineage.Hashes) (p : Lineage.Plan)
    (n : Nat) (stmt : b.Stmt)

local notation "site" => MatchedFocus.site h p tx i e k

/-- The evaluated result explains the selected input's actual wire reply.
A matching source service, when present, explains that same result. -/
def Called (kind : Kind) (x : b.Expr) (method : Method) : Prop :=
  ∃ reached : Reached site n stmt kind x,
    LiveCall.Observed k tx e.d.effects.wire i (t.schema e.t.owner)
      (e.d.call.runtime.src stmt reached.source) x method reached.value

/-- At a matched input, follow the entire operand of an ordinary top-level
requirement or initialized declaration. The binding test excludes special
input-handle declarations that expand to several retained statements. -/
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
      ∀ {n : Nat} {node stmt kind operand method},
        k.xs.val[n]? = some node →
        b.source.authored k.bodyFacts.readers.source node = .ok (.Sil stmt) →
        (PathRun.view k).command stmt = .ok (Kind.command kind) →
        check.bind.is_binding b.bindings k.bodyFacts.readers.bindings stmt = .ok false →
        (PathRun.view k).operand stmt 0#usize = .ok (some operand) →
        DispatchSite.Root b.values.TermsInst b.names k.bodyFacts.readers.values b.model
          k.bodyFacts.key operand method →
        EntryReaders.Laws t (vm.ledger tx) i e k →
        Called t (vm.ledger tx) i e k h p n stmt kind operand method

end StatementCall
