import EntryWindowSpec
import RouteBinding
import SuffixScope
import AuthRun

open Aeneas Aeneas.Std Validator ControlRun Statements
open EntryRun (Site)
open RouteStep (Invocation)
open FrameRun (State)

namespace EntryWindow

variable {a : Invocation} {c : Site a}

/-- Relabel a prefix for local reasoning, without imposing suffix validity
on the prelude or changing which successful prefixes are admitted. -/
theorem annotatePrefix {mid}
    (run : Run c.view c.call.runtime.entry (Plain c.view c.call.runtime)
      (.sequence (first c)) c.initial (.next mid)) :
    Run c.view (prefixModel c).entry (right c.view (prefixModel c))
      (.sequence (first c)) c.initial (.next mid) := by
  refine annotate (m := prefixModel c) ?_ run
  intro s rt reached
  exact ⟨mid, SuffixScope.relabel reached c.call.runtime.valid⟩

theorem Replay.ran {final} (replayed : Replay a final) : RouteStep.Ran a := by
  obtain ⟨post, run, _⟩ := replayed
  exact ⟨post, run⟩

/-- The very suffix covered by the entry checker executes from the store
left by this run's prelude. Every step carries the visit predicate. -/
theorem Start.pieces (checked : Start c) {ys : List a.S} (suffix : ys = rest c) :
    ∃ mid, Run c.view c.call.runtime.entry (Plain c.view c.call.runtime)
        (.sequence (first c)) c.initial (.next mid) ∧
      FrameRun.Related c.before a.st mid ∧
      Run c.view c.call.runtime.entry (right c.view c.call.runtime)
        (.sequence ys) mid (.next c.final) := by
  unfold rest at suffix
  have whole := checked.ran
  rw [← List.take_append_drop c.cursor.val c.body.val, ← suffix] at whole
  rcases SpanRun.split whole with ⟨mid, pre, body⟩ | ⟨_, impossible, _⟩
  · have live : Live c.view c.call.runtime (.sequence ys) mid (.next c.final) := by
      intro s rt reached
      rw [suffix] at reached
      exact (checked.visits s rt).mpr ⟨mid, pre, reached⟩
    exact ⟨mid, pre, checked.prelude pre, annotate live body⟩
  · cases impossible

theorem Start.suffix (checked : Start c) {ys : List a.S} (suffix : ys = rest c) :
    ∃ mid, FrameRun.Related c.before a.st mid ∧
      Run c.view c.call.runtime.entry (right c.view c.call.runtime)
        (.sequence ys) mid (.next c.final) := by
  obtain ⟨mid, _, aligned, ran⟩ := checked.pieces suffix
  exact ⟨mid, aligned, ran⟩

theorem sound : Sound := by
  intro a c p checked suffixLaw supplies
  obtain ⟨_, ys, ids, finalState, original, _, suffix, init, walk, _⟩ := checked.coverage
  cases Result.ok_injective (original.symm.trans checked.body)
  obtain ⟨mid, aligned, ran⟩ := checked.suffix suffix
  obtain ⟨_, obligations⟩ := suffixLaw suffix init
  have ready := RouteBinding.sound supplies obligations
  obtain ⟨result, ran, same⟩ := AuthRun.sequence checked.entry checked.calls
    ready walk aligned ran
  unfold Replay
  rw [checked.link.source, checked.link.reader, checked.link.view, checked.link.machine,
    checked.link.flag, checked.link.service]
  cases same with
  | next related => exact ⟨_, ran, related.stores.globals⟩

end EntryWindow
