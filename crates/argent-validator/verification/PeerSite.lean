import PeerSiteSpec
import LeaderOperand
import ReaderDelegate
import OwnershipTrace
import PreludeLet
import EntryFrame
import Current

open Aeneas Aeneas.Std Validator Statements ControlRun
open FrameRun (State)

namespace PeerSite

variable {A S E Ty V T : Type} {sil : ast.Sil A S E} {a : A}
    {d : View S E Ty} {m : Model S E Ty V T} {domain : TermRun.Domain V}
    {active total mine : Nat} {covenant : V}

local notation "Exec" => Run d m.entry (Plain d m)
local notation "Ops" => OwnershipTrace.Primitives sil a d m domain active total mine covenant

private abbrev plainModel (m : Model S E Ty V T) : Model S E Ty V T :=
  { m with valid := fun _ _ => True }

/-- Follow a reached site back through a normally executed prefix. -/
theorem earlier {xs ys : List S} {initial mid final s before}
    (pref : Exec (.sequence xs) initial (.next mid))
    (later : Reaches d m (.sequence ys) mid final s before) :
    Reaches d m (.sequence (xs ++ ys)) initial final s before := by
  induction xs generalizing initial with
  | nil => cases pref; exact later
  | cons _ _ ih =>
    cases pref with
    | step head tail => exact .tail head (ih tail)

theorem bound {body : Slice S} {pos : Usize} {init input cursor initial mid}
    (ops : Ops) (binding : Binding.Matches sil a body ast.COV (.FixedBytes 32#usize) pos init)
    (call : ast.unary sil a init ReaderPeers.covenantOp = .ok (some input))
    (current : sil.expr a input = .ok .ActiveInputIndex) (before : pos.val < cursor)
    (empty : EntryFrame.Empty initial)
    (prefixRun : Exec (.sequence (body.val.take cursor)) initial (.next mid)) :
    EntryFrame.Empty mid ∧ mid.frame.globals ast.COV = some covenant := by
  obtain ⟨⟨node, indexed, read⟩, stable⟩ := binding
  have shape : Current.Binding sil a body pos.val ast.COV (.FixedBytes 32#usize)
      (fun e => e = init) := ⟨node, indexed, init, read, rfl⟩
  obtain ⟨_, _, _, _, _, _, _, rfl, _, _, eval, _, _, stored⟩ :=
    PreludeLet.sound (m := plainModel m) ops.readers ops.entry before shape
      (fun k stmt later _ found => stable k stmt found later.ne') prefixRun
  have unary := Current.unaryShape sil a (op := "OpInputCovenantId") rfl call
  exact ⟨EntryFrame.sequenceEmpty ops.entry empty prefixRun,
    stored.trans (congrArg some (ops.initialCovenant unary current eval))⟩

/-- The same reached-site argument works for front and end-relative
lookups. The caller evaluates the initializer in the actual store. -/
theorem withLookup :
  ∀ {A S E Ty V T : Type} {sil : ast.Sil A S E} {a : A}
    {d : View S E Ty} {m : Model S E Ty V T} {domain : TermRun.Domain V}
    {world : LeaderOperand.World S V} {active total mine covenant} {group : List Nat}
    {body : Slice S} {shape : E → Prop} {boundAt init input handle actor} {slot : Nat} {initial final},
    OwnershipTrace.Primitives sil a d m domain active total mine covenant →
    LeaderOperand.Primitives sil a m domain world →
    Binding.Matches sil a body ast.COV (.FixedBytes 32#usize) boundAt init →
    ast.unary sil a init ReaderPeers.covenantOp = .ok (some input) →
    sil.expr a input = .ok .ActiveInputIndex →
    (∃ (index state : alloc.vec.Vec U8) (pos : Usize) (lookup : E) (guard : S),
      ast.generated handle ReaderPeers.indexSuffix = .ok index ∧
      ast.generated handle ReaderPeers.stateSuffix = .ok state ∧
      boundAt.val < pos.val ∧ Binding.Matches sil a body index.deref .Int pos lookup ∧
      body.val[pos.val + 1]? = some guard ∧
      check.identity.Identity.matches sil actor a guard index.deref state.deref false = .ok true ∧
      shape lookup) →
    (∀ {s st lookup value}, EntryFrame.Empty st → st.frame.globals ast.COV = some covenant →
      shape lookup → m.dst s st lookup value →
      ∃ peer : Nat, group[slot]? = some peer ∧ value = domain.num peer) →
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
      LeaderOperand.Uses world s active peer state.deref before after actor := by
  intro A S E Ty V T sil a d m domain world active total mine covenant group body shape
    boundAt init input handle actor slot initial final ops reads
    binding call current single resolve empty run
  obtain ⟨index, state, pos, lookup, guard, indexName, stateName, later, stable,
    atGuard, matchesId, atSlot⟩ := single
  obtain ⟨⟨node, atNode, decl⟩, _⟩ := stable
  obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp atNode
  obtain ⟨next, nextEq⟩ := List.getElem?_eq_some_iff.mp atGuard
  have split : body.val = body.val.take pos.val ++ node :: guard :: body.val.drop (pos.val + 1 + 1) := by
    conv_lhs => rw [← List.take_append_drop pos.val body.val]
    rw [List.drop_eq_getElem_cons inside, eq, List.drop_eq_getElem_cons next, nextEq]
  rw [split] at run
  rcases SpanRun.split run with ⟨mid, pref, more⟩ | ⟨_, impossible, _⟩
  · obtain ⟨ready, live⟩ := bound ops binding call current later empty pref
    cases more with
    | step first tail =>
      rename_i before
      obtain ⟨cmd, operand, binder, atIndex⟩ := ops.readers.declaration decl
      have spelling := ops.readers.noWrite.binder decl atIndex
      obtain ⟨value, evaluated, stored⟩ := SilHead.declared (m := plainModel m)
        ops.entry cmd operand atIndex first
      obtain ⟨peer, atPeer, valueEq⟩ := resolve ready live atSlot evaluated
      have clean := EntryFrame.stepEmpty ops.entry ready first
      cases tail with
      | step hit rest =>
        rename_i after
        have installed : before.frame.globals index.deref = some (domain.num peer) := by
          rw [Exit.next.inj stored, ← spelling, valueEq]
          simp [Store.put]
        have shape := ReaderDelegate.identityShape sil a actor guard _ _ matchesId
        have used := LeaderOperand.sound ops reads shape hit clean installed
        refine ⟨peer, index, state, guard, before, after, atPeer, indexName, stateName,
          ?_, hit, clean, installed, shape, used⟩
        rw [split]
        exact earlier pref (.tail first (.first (.head hit) rest))
  · cases impossible

theorem sound : Sound := by
  intro A S E Ty V T sil a d m domain world active total mine covenant group body
    boundAt init input handle actor slot initial final ops inputs reads members
    binding call current single empty run
  refine withLookup (shape := fun e => ReaderPeers.Lookup sil a e slot)
    ops reads binding call current single ?_ empty run
  intro s mid lookup value ready live atSlot evaluated
  obtain ⟨fn, args, id, n, _, read, op, operands, ident, literal, ordinal⟩ := atSlot
  obtain ⟨cid, xs, k, peer, cidRead, kRead, found, atPeer, valueEq⟩ :=
    inputs.index ⟨fn, args, read, op, operands⟩ evaluated
  cases OwnershipTrace.readBinding ops ready live ident cidRead
  cases Option.some.inj (found.symm.trans members)
  have slotEq := Int.ofNat.inj ((ops.guards.integer literal kRead).trans ordinal)
  subst k
  exact ⟨peer, atPeer, valueEq⟩

end PeerSite
