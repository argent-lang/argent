import RangeGroupSpec
import RouteLoopSpec

open Aeneas Aeneas.Std Validator Statements ControlRun
open Selection (Build)

namespace PeerSchedule

/-- The statement and operand readers see the same loop. The other two
laws describe integer literals and the target's zero-based For semantics.
None of these laws knows the number of inputs in this transaction. -/
structure Primitives {A S E Ty V T : Type} (sil : ast.Sil A S E) (a : A) (d : View S E Ty)
    (m : Model S E Ty V T) (dom : TermRun.Domain V) : Prop where
  loop : ∀ {s label lo hi limit body}, sil.stmt a s = .ok (.For label lo hi limit body) →
    d.command s = .ok (.For body) ∧ d.operand s 0#usize = .ok (some lo) ∧
    d.operand s 1#usize = .ok (some hi) ∧ d.operand s 2#usize = .ok (some limit) ∧
    ∃ binder, d.binder s 0#usize = .ok (some binder) ∧ binder.name = label
  integer : ∀ {s st e n v}, Current.Integer sil a n e → m.dst s st e v → v = dom.num n.val
  schedule : RouteLoop.Schedule dom m

/-- The loop visits exactly 0 through n−1. Any site reached inside it
belongs to the full body execution and still sees the active covenant. -/
def Sound : Prop :=
  ∀ {b : Build} {k : EntryPath.Cut b} {d : PathRun.Context b}
    {resolved xs r g active total mine covenant},
    OwnershipTrace.Primitives b.api.SourceInst.SilInst b.reader (PathRun.view k)
      d.call.runtime d.call.domain active total mine covenant →
    Primitives b.api.SourceInst.SilInst b.reader (PathRun.view k) d.call.runtime d.call.domain →
    RangeGroup.Checked k resolved xs r d g → EntryFrame.Empty d.initial → PathRun.Runs k d →
    let sil := b.api.SourceInst.SilInst
    let m := d.call.runtime
    let v := PathRun.view k
    let ticks := (List.range g.n).map (fun j : Nat => d.call.domain.num (j : Int))
    ∃ (loop : b.Stmt) (body : Slice b.Stmt) (index state : alloc.vec.Vec U8)
      (lookup : b.Expr) (guard : b.Stmt) (binder : check.values.Binder)
      (mid out : FrameRun.State Bytes d.V),
      ast.generated g.handle ReaderPeers.indexSuffix = .ok index ∧
      ast.generated g.handle ReaderPeers.stateSuffix = .ok state ∧
      Binding.Matches sil b.reader body index.deref .Int 0#usize lookup ∧
      body.val[1]? = some guard ∧
      check.identity.Identity.matches sil g.actor b.reader guard index.deref state.deref
        (decide (g.lo = 0#i64)) = .ok true ∧
      check.peers.loop_offset sil b.reader lookup binder.name = .ok (some g.code.offset) ∧
      v.binder loop 0#usize = .ok (some binder) ∧ EntryFrame.Empty mid ∧
      Run v m.entry (Plain v m) (.loop loop body.val ticks) mid (.next out) ∧
      ∀ {s before}, Reaches v m (.loop loop body.val ticks) mid (.next out) s before →
        Reaches v m (.sequence k.body.val) d.initial (.next d.final) s before ∧
        before.frame.globals ast.COV = some covenant

end PeerSchedule
