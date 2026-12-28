import DelegateSiteSpec
import LeaderOperandSpec

open Aeneas Aeneas.Std Validator Statements ControlRun

namespace PeerSite

/-- The fixed consume's slot is the declaration ordinal plus one.
The absolute input index depends on the transaction. A successful step
uses that very index when checking the actor at the next statement. -/
def Sound : Prop :=
  ∀ {A S E Ty V T : Type} {sil : ast.Sil A S E} {a : A}
    {d : View S E Ty} {m : Model S E Ty V T} {domain : TermRun.Domain V}
    {world : LeaderOperand.World S V} {active total mine covenant group}
    {body : Slice S} {boundAt init input handle actor slot initial final},
    OwnershipTrace.Primitives sil a d m domain active total mine covenant →
    GroupTrace.Inputs sil a m domain → LeaderOperand.Primitives sil a m domain world →
    domain.inputs covenant = some group →
    Binding.Matches sil a body ast.COV (.FixedBytes 32#usize) boundAt init →
    ast.unary sil a init ReaderPeers.covenantOp = .ok (some input) →
    sil.expr a input = .ok .ActiveInputIndex →
    ReaderPeers.SingletonRead sil a body boundAt handle actor slot →
    EntryFrame.Empty initial →
    Run d m.entry (Plain d m) (.sequence body.val) initial (.next final) →
    ∃ (peer : Nat) (index state : alloc.vec.Vec U8) (s : S) (before after : FrameRun.State Bytes V),
      group[slot]? = some peer ∧
      ast.generated handle ReaderPeers.indexSuffix = .ok index ∧
      ast.generated handle ReaderPeers.stateSuffix = .ok state ∧
      Reaches d m (.sequence body.val) initial (.next final) s before ∧
      GuardTrace.Step d m s before after ∧ EntryFrame.Empty before ∧
      before.frame.globals index.deref = some (domain.num peer) ∧
      ReaderDelegate.LeaderUse sil a index.deref state.deref s actor ∧
      LeaderOperand.Uses world s active peer state.deref before after actor

end PeerSite
