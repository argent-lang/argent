import GroupRulesSpec
import LeaderOperandSpec
import ExpectedIdentitySpec
import DelegateSiteSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)
open LedgerProjection (Transaction positions spentAt)
open Statements ControlRun

namespace InputHandle

variable {b : Build}

/-- A physical input check at an actual statement in the execution.
The resolved consume ordinal fixes the expected actor independently
of the runtime comparison. -/
structure Site (b : Build) (d : PathRun.Context b) where
  index : Slice U8
  state : Slice U8
  actorName : Slice U8
  fields : Usize
  identity : check.identity.Identity
  stmt : b.Stmt
  before : FrameRun.State Bytes d.V
  after : FrameRun.State Bytes d.V

structure Check (t : Invoked.Target b) (k : EntryPath.Cut b) (ordinal : Usize)
    (d : PathRun.Context b) (world : LeaderOperand.World b.Stmt d.V)
    (i peer : Nat) (target : b.Id) (a : Site b d) (optional : Bool) : Prop where
  source : b.dispatch.ModelInst.consume_target b.model t.owner k.index ordinal = .ok (some target)
  actorName : b.dispatch.ModelInst.actor_name b.model target = .ok (some a.actorName)
  fields : b.dispatch.ModelInst.physical_fields b.model target = .ok (.Ok a.fields)
  shape : ExpectedIdentity.Shape b.dispatch.ModelInst b.model t.owner target a.actorName a.fields a.identity
  reached : Reaches (PathRun.view k) d.call.runtime (.sequence k.body.val) d.initial
    (.next d.final) a.stmt a.before
  stepped : GuardTrace.Step (PathRun.view k) d.call.runtime a.stmt a.before a.after
  empty : EntryFrame.Empty a.before
  index : a.before.frame.globals a.index = some (d.call.domain.num peer)
  guard : ReaderDelegate.InputUse b.api.SourceInst.SilInst b.reader a.index a.state a.stmt optional a.identity
  used : LeaderOperand.InputUses world a.stmt i peer a.state a.before a.after optional a.identity

end InputHandle

namespace DelegateRules

variable {b : Build}

/-- The delegate has one input handle at consume ordinal zero. -/
structure Access (t : Invoked.Target b) (resolved : b.Resolved) (k : EntryPath.Cut b)
    (d : PathRun.Context b) (world : LeaderOperand.World b.Stmt d.V)
    (i peer : Nat) (target : b.Id) (a : InputHandle.Site b d) : Prop
    extends InputHandle.Check t k 0#usize d world i peer target a false where
  handle : ReaderDelegate.Context b.api b.dispatch.ModelInst b.reader b.model k.decl resolved
    t.fn k.body a.index a.state a.identity

/-- At the first covenant position there is a distinct spent coin. The
retained check uses this absolute input and the entry authorizes nothing.
Identifying the actor also needs the contents of the live operands. -/
def Sound : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {vm : ScriptRun.VM b}
    {layouts h seen tx i t} {d : PathRun.Context b} {script covenant entries resolved k}
    {world : LeaderOperand.World b.Stmt d.V},
    Selection.Readers b → ExpectedIdentity.IdEquality b.dispatch.ModelInst →
    GroupRules.Spend x vm layouts h seen tx i t d script covenant →
    Invoked.Origin t entries resolved k → PathRun.Runs k d →
    b.api.SourceInst.kind b.reader k.decl = .ok .Delegate →
    DelegateSite.Unequal b.api.SourceInst.SilInst b.reader d.call.runtime →
    LeaderOperand.Primitives b.api.SourceInst.SilInst b.reader d.call.runtime d.call.domain world →
    let ledger := vm.ledger tx
    let group := InputOrder.indices ledger.inputs
    (positions i ledger.outputs).length = 0 ∧ group.length ≥ 2 ∧
      ∃ peer coin target a, group[0]? = some peer ∧ peer ≠ i ∧ spentAt ledger peer = some coin ∧
        Access t resolved k d world i peer target a

end DelegateRules
