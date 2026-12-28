import PeerBoundsSpec
import PeerSiteSpec

open Aeneas Aeneas.Std Validator Statements ControlRun
open FrameRun (State)

namespace PeerCount

/-- The range count at its declaration and every later top-level use
comes from the active covenant. The retained comparisons constrain the
same value. The subtraction excludes the leader and all singletons. -/
def Sound : Prop :=
  ∀ {A S E Ty V T : Type} {sil : ast.Sil A S E} {a : A}
    {d : View S E Ty} {m : Model S E Ty V T} {domain : TermRun.Domain V}
    {active total mine covenant group} {body bounds : Slice S}
    {atCov countAt : Usize} {cov input id init subtract lo hi} {initial final : State Bytes V},
    OwnershipTrace.Primitives sil a d m domain active total mine covenant →
    GroupTrace.Inputs sil a m domain → domain.inputs covenant = some group →
    Binding.Matches sil a body ast.COV (.FixedBytes 32#usize) atCov cov →
    ast.unary sil a cov ReaderPeers.covenantOp = .ok (some input) →
    sil.expr a input = .ok .ActiveInputIndex → atCov.val < countAt.val →
    Binding.Matches sil a body id .Int countAt init →
    bounds.val = body.val.slice countAt.val (countAt.val + 3) →
    check.outputs.bounded sil a bounds true = .ok (some (.Bounded true subtract lo hi)) →
    EntryFrame.Empty initial →
    Run d m.entry (Plain d m) (.sequence body.val) initial (.next final) →
    let n := (group.length : Int) - subtract.val
    (lo.val ≤ n ∧ n ≤ hi.val) ∧
      ∀ {cursor mid}, countAt.val < cursor →
        Run d m.entry (Plain d m) (.sequence (body.val.take cursor)) initial (.next mid) →
        mid.frame.globals id = some (domain.num n)

end PeerCount
