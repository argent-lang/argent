import FirstNode
import SilBranch
import EntryFocusSpec
import EntryWindow
import SpanFocus

open Aeneas Aeneas.Std Validator

namespace EntryFocus

theorem sound : Sound := by
  constructor
  · intro a c p n node checked body supplies read
    obtain ⟨_, ys, ids, final, original, _, suffix, init, walk, _⟩ := checked.coverage
    cases Result.ok_injective (original.symm.trans checked.body)
    obtain ⟨mid, prelude, aligned, ran⟩ := checked.pieces suffix
    obtain ⟨depth, obligations⟩ := body suffix init
    have ready := RouteBinding.sound supplies obligations
    obtain ⟨i, before, lo, after, hi, l, r, post, pos, cursor, hit, _, left, pre, link,
      right, rest, finish⟩ :=
      SpanFocus.sound (AuthRun.steps checked.entry checked.calls ready) walk read aligned ran
    cases depth with
    | zero => cases ready
    | succ depth =>
      refine ⟨ys, i, before, lo, after, hi, depth, l, r, suffix, pos, hit,
        ready.2 cursor (by rw [pos]; exact read) hit, link, mid, post, prelude, aligned, ?_⟩
      unfold action EntryWindow.rest
      rw [checked.link.reader, checked.link.view, checked.link.machine,
        checked.link.flag, checked.link.service, ← suffix]
      exact ⟨left, pre, right, rest, finish.stores.globals⟩
  · intro a c n node x yes no reached branch
    obtain ⟨ys, i, before, lo, after, hi, depth, l, mid, suffix, _, step, laws, aligned, trace⟩ :=
      reached
    obtain ⟨_, read, coverage⟩ := Body.authoredStepSound step
    cases Result.ok_injective (branch.symm.trans read)
    obtain ⟨s, index, _, _, _, _, y, _, cmd, _, operand, term, _⟩ := coverage
    have reachedRun := trace
    obtain ⟨_, _, _, _, _, _, _, ran, _⟩ := reachedRun
    have pos : (EntryWindow.rest c)[lo.val]? = some s := by rw [← suffix]; exact index
    obtain ⟨_, executed⟩ := FirstNode.head (c := c) (s := s) ran (by simpa using pos)
    obtain ⟨b, valid, hit, arm⟩ := SilBranch.branch cmd operand executed
    obtain ⟨m, obligations⟩ := laws.branch branch index
    cases m with
    | zero => cases obligations
    | succ m =>
      exact ⟨lo, before.1, l, mid, s, y, b, trace, pos, aligned, valid, operand, term,
        obligations.1 aligned valid, hit, _, _, _, cmd, arm⟩

end EntryFocus
