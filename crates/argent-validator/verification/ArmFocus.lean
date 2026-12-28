import ArmFocusSpec
import AuthRun
import EntryScope
import EntryValue
import FirstNode
import MatchedFocus
import ServiceBus
import SilBranch
import SpanFocus

open Aeneas Aeneas.Std Validator ControlRun
open EntryRun (Site)
open FrameRun (State Related)
open RouteStep (Invocation)
open Statements (Bytes)

namespace ArmFocus

variable {a : Invocation} {c : Site a}

/-- The selected source node executes in the store at the focus. -/
theorem Visit.sourceHead {xs ys l r final n node} (hit : Visit c xs ys l r final n node) :
    ∃ post, EntryFocus.action node hit.source (.next post) := by
  have read : (xs.val.drop n)[0]? = some node := by simpa using hit.found
  have suffix := hit.sourceSuffix
  generalize xs.val.drop n = tail at read suffix
  cases tail with
  | nil => simp at read
  | cons _ _ =>
    cases Option.some.inj read
    cases suffix with
    | more step _ => exact ⟨_, step⟩

/-- A nonempty checked span has a retained head that executes in the
target store at the focus. -/
theorem Visit.retainedHead {xs ys l r final n node} (hit : Visit c xs ys l r final n node)
    (advances : hit.lo.val < hit.hi.val) :
    ∃ stmt post, ys.val[hit.lo.val]? = some stmt ∧
      Exec c (.statement stmt) hit.target (.next post) := by
  let inner := { c with final := final }
  have bound : hit.lo.val < ys.val.length := advances.trans_le hit.span.2
  have read : ys.val[hit.lo.val]? = some ys.val[hit.lo.val] := List.getElem?_eq_getElem bound
  obtain ⟨post, ran⟩ := FirstNode.head (c := inner) (s := ys.val[hit.lo.val])
    hit.targetSuffix (by simpa only [List.getElem?_drop, Nat.add_zero] using read)
  exact ⟨_, post, read, ran⟩

private theorem sequenceOfBlock {ys : List a.S} {rt out}
    (run : Exec c (.block ys) rt out) :
    ∃ names final, Lifetime.Ending c.view c.call.runtime.entry ys names ∧
      Exec c (.sequence ys) rt final ∧ out = close names rt final := by
  cases run with
  | block ending body => exact ⟨_, _, ending, body, rfl⟩

/-- Split the run inside the block, before its scope is restored. Apply
the checked partition to that run and preserve the enclosing block exit. -/
theorem block {xs : Slice a.X} {ys : Slice a.S} {depth n node before after l r post}
    (linked : EntryRun.Linked c) (entry : c.call.runtime.entry = true)
    (calls : CheckedRun.Calls c.call)
    (laws : RouteBinding.Walk c (AuthRun.positions c.call a.effects) depth xs ys none before)
    (checked : BodySpec.ScopedAuthored c.functions c.values c.transitions c.bindings c.codec
      c.namesApi a.api c.readers c.names c.key xs ys before after)
    (aligned : Related before.1 l r)
    (run : Exec c (.block ys.val) r (.next post)) (read : xs.val[n]? = some node) :
    Located c xs ys l r post n node := by
  obtain ⟨names, inner, ending, body, closed⟩ := sequenceOfBlock run
  cases inner with
  | returned _ => cases closed
  | next final =>
    obtain ⟨_, coverage, _⟩ := checked
    obtain ⟨i, scope, lo, after, hi, st, rt, sourceFinal, pos, cursor, hit, span, left, right,
      relation, sourceRest, rest, _⟩ :=
      SpanFocus.sound (AuthRun.steps entry calls laws) (Body.authoredPartition coverage)
        read aligned body
    cases depth with
    | zero => cases laws
    | succ depth =>
      have localLaws := laws.2 cursor (by rw [pos]; exact read) hit
      have sourcePrefix : SpanRun.Sequence (EntryFocus.action (a := a))
          (xs.val.take n) l (.next st) := by
        unfold EntryFocus.action
        rw [linked.reader, linked.view, linked.machine, linked.flag, linked.service]
        exact left
      have sourceSuffix : SpanRun.Sequence (EntryFocus.action (a := a))
          (xs.val.drop n) st (.next sourceFinal) := by
        unfold EntryFocus.action
        rw [linked.reader, linked.view, linked.machine, linked.flag, linked.service]
        exact sourceRest
      exact ⟨names, final, ending, Exit.next.inj closed,
        ⟨⟨i, scope, lo, after, hi, depth, st, rt, sourceFinal, pos, read, hit, span, localLaws,
          sourcePrefix, right, relation, sourceSuffix, rest⟩⟩⟩

theorem sound : Sound := by
  intro a c n node test yes no linked entry calls reached authored
  obtain ⟨ys, _, before, lo, after, _, _, l, r, suffix, _, step, laws, aligned, trace⟩ := reached
  obtain ⟨_, seen, coverage⟩ := Body.authoredStepSound step
  cases Result.ok_injective (authored.symm.trans seen)
  obtain ⟨stmt, index, _, arms⟩ := coverage
  obtain ⟨thenBody, elseBody, xs, operand, middle, cmd, yesBlock, op, term, first, other⟩ := arms
  have copy := trace
  obtain ⟨_, _, _, _, _, _, _, rest, _⟩ := copy
  have pos : (EntryWindow.rest c)[lo.val]? = some stmt := by rw [← suffix]; exact index
  obtain ⟨post, ran⟩ := FirstNode.head (c := c) (s := stmt) rest (by simpa using pos)
  obtain ⟨b, valid, value, chosen⟩ := SilBranch.branch cmd op ran
  obtain ⟨depth, obligations⟩ := laws.branch authored index
  cases depth with
  | zero => cases obligations
  | succ depth =>
    obtain ⟨condition, children⟩ := obligations
    obtain ⟨yesCtx, noCtx⟩ := children cmd yesBlock first
    have eval := EntryValue.term term (condition aligned valid) _ value
    refine ⟨⟨lo, l, r, stmt, operand, thenBody, elseBody, b, post, trace, pos, cmd, op,
      eval, value, chosen, ?_⟩⟩
    intro arm body m child selected read atSource
    cases b with
    | true =>
      change some yes = some arm at selected
      cases Option.some.inj selected
      cases Result.ok_injective (yesBlock.symm.trans read)
      exact ⟨thenBody, rfl, block linked entry calls yesCtx first aligned chosen atSource⟩
    | false =>
      change no = some arm at selected
      subst no
      cases elseBody with
      | none => cases other
      | some retained =>
        obtain ⟨elseCtx, _⟩ := noCtx rfl rfl
        rcases other with ⟨body', seen, coverage⟩ | ⟨_, _, _, _, seen, _, _⟩
        · cases Result.ok_injective (seen.symm.trans read)
          have current := (EntryScope.scopedAuthored first).reindex.mp aligned
          exact ⟨retained, rfl, block linked entry calls (elseCtx read) coverage current chosen atSource⟩
        · cases Result.ok_injective (seen.symm.trans read)

theorem matched : Matched := by
  intro b x r vm z layouts h p seen live tx i e runs coin entries resolved k n node test yes no
    accepted fixed laws ledger exec hit index authored
  have reached := MatchedFocus.sound accepted fixed laws ledger exec hit index
  have spend := exec.inputs.valid.spend
  have bus : ServiceBus.Ready k (vm.ledger tx) i e :=
    ServiceBus.sound laws.selection spend hit.origin hit.run (exec.service hit.origin)
  have setup := (exec.body hit.origin bus).setup
  have linked : EntryRun.Linked (MatchedFocus.site h p (vm.ledger tx) i e k) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact sound linked spend.ops.entry
    ⟨setup.calls.expressions, setup.calls.statements⟩ reached authored

end ArmFocus
