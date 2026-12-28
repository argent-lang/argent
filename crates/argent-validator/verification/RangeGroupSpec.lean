import ConsumeShapeSpec
import PeerCountSpec
import PeerLoopSpec

open Aeneas Aeneas.Std Validator ControlRun
open Selection (Build)

namespace RangeGroup

/-- Coordinates for a single ranged declaration and the corresponding
portion of the retained body. The length n is the actual number of
inputs in the range. It can be zero. -/
structure Range (b : Build) where
  n : Nat
  input : b.Input
  handle : Slice U8
  lo : I64
  hi : I64
  boundAt : Usize
  cov : b.Expr
  active : b.Expr
  countAt : Usize
  count : alloc.vec.Vec U8
  after : Slice b.Stmt
  code : peers.Traversal
  actor : check.identity.Identity

variable {b : Build}

/-- Source bounds, the executed count, and the loop all name the same
handle. The other handles are checked against this entry and body. -/
structure Checked (k : EntryPath.Cut b) (resolved : b.Resolved)
    (xs : Slice b.Input) (r : Usize) (d : PathRun.Context b) (g : Range b) : Prop where
  declared : xs.val[r.val]? = some g.input
  ranged : b.api.SourceInst.input b.reader g.input = .ok (g.handle, .Range)
  bounds : b.bounds.input_bounds resolved r = .ok (some (g.handle, g.lo, g.hi))
  within : g.lo.val ≤ g.n ∧ (g.n : Int) ≤ g.hi.val
  covenant : Binding.Matches b.api.SourceInst.SilInst b.reader k.body ast.COV
    (.FixedBytes 32#usize) g.boundAt g.cov
  call : ast.unary b.api.SourceInst.SilInst b.reader g.cov ReaderPeers.covenantOp =
    .ok (some g.active)
  active : b.api.SourceInst.SilInst.expr b.reader g.active = .ok .ActiveInputIndex
  later : g.boundAt.val < g.countAt.val
  countName : ast.generated g.handle ReaderPeers.countSuffix = .ok g.count
  live : ∀ {cursor mid}, g.countAt.val < cursor →
    Run (PathRun.view k) d.call.runtime.entry (Plain (PathRun.view k) d.call.runtime)
      (.sequence (k.body.val.take cursor)) d.initial (.next mid) →
    mid.frame.globals g.count.deref = some (d.call.domain.num g.n)
  suffix : g.after.val = k.body.val.drop (g.countAt.val + 3)
  expected : check.identity.Identity.expected b.dispatch.ModelInst b.model resolved r =
    .ok (some g.actor)
  first : g.code.start.val = 0
  limit : g.code.limit.val = g.hi.val
  offset : g.code.offset.val = (r.val : Int) + 1
  loop : PeerLoop.Shape b.api.SourceInst.SilInst b.reader g.after g.handle g.actor
    (decide (g.lo = 0#i64)) g.code
  mixed : check.mixed.check
    (check.peers.PeerSlots.Insts.ValidatorCheckMixedReadSlot b.api.SourceInst b.dispatch.ModelInst)
    xs.len r true ⟨b.reader, b.model, resolved, k.body, xs, g.boundAt⟩ = .ok true

/-- The size includes the leader and one fewer singleton than handles.
Every bound is taken from this source entry, including named constants. -/
def Sound : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {vm : ScriptRun.VM b}
    {layouts h seen tx i t d script covenant entries resolved k xs r},
    Selection.Readers b → GroupRules.Spend x vm layouts h seen tx i t d script covenant →
    Invoked.Origin t entries resolved k → PathRun.Runs k d →
    GroupRules.Ordinary t entries resolved k (vm.ledger tx) i →
    ConsumeShape.Ranged k xs r →
    let group := InputOrder.indices (vm.ledger tx).inputs
    group[0]? = some i ∧ ∃ g : Range b,
      group.length = xs.val.length + g.n ∧ Checked k resolved xs r d g

end RangeGroup
