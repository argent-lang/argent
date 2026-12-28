import DelegateCountSpec
import GroupTraceSpec

open Aeneas Aeneas.Std Validator Statements ControlRun
open FrameRun (State)

namespace DelegateSite

variable {A S E Ty V T : Type}

/-- A true inequality test evaluates both sides to distinct values. -/
def Unequal (sil : ast.Sil A S E) (a : A) (m : Model S E Ty V T) : Prop :=
  ∀ {s st test left right}, sil.expr a test = .ok (.Binary .Ne left right) →
    m.dst s st test (m.ops.flag true) →
    ∃ l r, m.dst s st left l ∧ m.dst s st right r ∧ l ≠ r

/-- The index is live at the actual statement authenticating the leader.
Its value is the leader's absolute input index. -/
def Hit (sil : ast.Sil A S E) (a : A) (d : View S E Ty) (m : Model S E Ty V T)
    (domain : TermRun.Domain V) (body : Slice S) (initial final : State Bytes V)
    (index state : Bytes) (actor : check.identity.Identity) (leader : Nat) : Prop :=
  ∃ s before after,
    Reaches d m (.sequence body.val) initial (.next final) s before ∧
    GuardTrace.Step d m s before after ∧ EntryFrame.Empty before ∧
    before.frame.globals index = some (domain.num leader) ∧
    ReaderDelegate.LeaderUse sil a index state s actor

/-- One accepted guard scan and its execution identify the peer.
The size lower bound also follows from two distinct tracked inputs. -/
def Sound : Prop :=
  ∀ {A S E Ty V T : Type} {sil : ast.Sil A S E} {a : A}
    {d : View S E Ty} {m : Model S E Ty V T} {domain : TermRun.Domain V}
    {active total mine covenant group position} {body : Slice S}
    {initial final : State Bytes V} {index state actor} {obs : Slice delegate.Guard},
    OwnershipTrace.Primitives sil a d m domain active total mine covenant →
    GroupTrace.Inputs sil a m domain → Unequal sil a m →
    domain.inputs covenant = some group → GroupTrace.At group active position →
    List.Forall₂ (ReaderDelegate.GuardShape sil a index state actor) body.val obs.val →
    delegate.validate obs = .ok true →
    EntryFrame.Empty initial →
    Run d m.entry (Plain d m) (.sequence body.val) initial (.next final) →
    group.length ≥ 2 ∧ ∃ leader, group[0]? = some leader ∧ leader ≠ active ∧
      Hit sil a d m domain body initial final index state actor leader

end DelegateSite
