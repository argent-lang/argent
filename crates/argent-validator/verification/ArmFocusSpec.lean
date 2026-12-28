import EntryFocusSpec
import MatchedFocusSpec

open Aeneas Aeneas.Std Validator ControlRun
open BodySpec (BodyState)
open DelegatePair (Input)
open EntryRun (Site)
open FrameRun (State Related)
open RouteStep (Invocation)
open Selection (Build)
open Statements (Bytes)

namespace ArmFocus

variable {a : Invocation} (c : Site a)

abbrev Checked := BodySpec.AuthoredStep c.functions c.values c.transitions c.bindings
  c.codec c.namesApi a.api c.readers c.names c.key

abbrev Local (depth : Nat) :=
  AuthRun.Node c.functions c.values c.transitions c.bindings c.codec c.namesApi a.api
    c.readers c.names c.key c.call c.scripts a.effects
    (fun xs ys start => RouteBinding.Walk c (AuthRun.positions c.call a.effects) depth xs ys none start)

abbrev Exec := Run c.view c.call.runtime.entry (right c.view c.call.runtime)

/-- Locate an authored statement inside a normally completed block.
The cursors and scope come from the block's own checker walk. The stores
come from executing its prefixes, before any block-local names go out of scope. -/
structure Visit (xs : Slice a.X) (ys : Slice a.S) (origin : State Usize a.V)
    (initial final : State Bytes a.V) (n : Nat) (node : a.X) where
  i : Usize
  before : BodyState
  lo : Usize
  after : BodyState
  hi : Usize
  depth : Nat
  source : State Usize a.V
  target : State Bytes a.V
  sourceFinal : State Usize a.V
  position : i.val = n
  found : xs.val[n]? = some node
  checked : Checked c ys none node i before lo after hi
  span : BodySpec.Span ys.val.length lo hi
  localLaws : Local c depth ys none node i before lo after hi
  sourcePrefix : SpanRun.Sequence (EntryFocus.action (a := a)) (xs.val.take n)
    origin (.next source)
  targetPrefix : Exec c (.sequence (ys.val.take lo.val)) initial (.next target)
  aligned : Related before.1 source target
  sourceSuffix : SpanRun.Sequence (EntryFocus.action (a := a)) (xs.val.drop n)
    source (.next sourceFinal)
  targetSuffix : Exec c (.sequence (ys.val.drop lo.val)) target (.next final)

/-- The block's exit is obtained from the end of this visit's retained
sequence by applying the prescribed lexical cleanup. -/
def Located (xs : Slice a.X) (ys : Slice a.S) (origin : State Usize a.V)
    (initial after : State Bytes a.V) (n : Nat) (node : a.X) : Prop :=
  ∃ names final, Lifetime.Ending c.view c.call.runtime.entry ys.val names ∧
    after = FrameRun.leave names initial final ∧
    Nonempty (Visit c xs ys origin initial final n node)

/-- Recover the branch from the actual retained condition. A query for an
index in the selected authored block obtains a visit from that block's run.
The result also retains the then/else choice when it selects an empty else. -/
structure Taken (n : Nat) (test : a.E) (yes : a.X) (no : Option a.X) where
  lo : Usize
  source : State Usize a.V
  target : State Bytes a.V
  stmt : a.S
  operand : a.E
  thenBody : Slice a.S
  elseBody : Option (Slice a.S)
  flag : Bool
  after : State Bytes a.V
  trace : EntryFocus.Trace c n lo source target
  index : (EntryWindow.rest c)[lo.val]? = some stmt
  command : c.view.command stmt = .ok (.If thenBody elseBody)
  read : c.view.operand stmt 0#usize = .ok (some operand)
  testSource : a.effects.eval source test (c.call.runtime.ops.flag flag)
  testTarget : c.call.runtime.dst stmt target operand (c.call.runtime.ops.flag flag)
  chosen : Exec c (.block (if flag then thenBody.val else (elseBody.map fun s => s.val).getD []))
    target (.next after)
  visit : ∀ {arm xs m child}, (if flag then some yes else no) = some arm →
    a.api.authored c.readers.source arm = .ok (.Block xs) →
    xs.val[m]? = some child →
    ∃ ys, (if flag then some thenBody else elseBody) = some ys ∧
      Located c xs ys source target after m child

def Sound : Prop :=
  ∀ {a : Invocation} {c : Site a} {n node test yes no},
    EntryRun.Linked c → c.call.runtime.entry = true → CheckedRun.Calls c.call →
    EntryFocus.Reached c n node →
    a.api.authored c.readers.source node = .ok (.If test yes no) →
    Nonempty (Taken c n test yes no)

/-- Reuse the checked spend's same entry, transaction and runtime. -/
def Matched : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {r : BuildStep.Table b}
    {vm : ScriptRun.VM b} {z layouts h p seen live tx i} {e : Input b}
    {runs coin entries resolved} {k : EntryPath.Cut b} {n node test yes no},
    LocalBuild.Accepted x r → ArtifactLock.Accepted b z →
    CheckedSpend.Assumptions x r z vm layouts h p seen →
    LedgerProjection.Valid (vm.ledger tx) live →
    CheckedSpend.Execution x r z vm layouts h p seen tx i e →
    CheckedSpend.Matched h p seen (vm.ledger tx) runs i coin e entries resolved k →
    k.xs.val[n]? = some node →
    b.source.authored k.bodyFacts.readers.source node = .ok (.If test yes no) →
    Nonempty (Taken (MatchedFocus.site h p (vm.ledger tx) i e k) n test yes no)

end ArmFocus
