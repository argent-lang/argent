import EntryRunSpec
import AuthRun
import RouteStep

open Aeneas Aeneas.Std Validator ControlRun Statements
open FrameRun (State Related)
open RouteStep (Invocation)

namespace EntryRun

/-- Split the normal execution at the partition cursor. A return from
the prologue is incompatible with this outcome. Keep exactly the store
reached by executing that prefix. -/
theorem replay {a : Invocation} {c : Site a} (checked : Checked c) : RouteStep.Ran a := by
  obtain ⟨_, ys, ids, finalState, original, _, suffix, init, walk, _⟩ := checked.coverage
  cases Result.ok_injective (original.symm.trans checked.body)
  have whole := annotate checked.laws.live checked.ran
  rw [← List.take_append_drop c.cursor.val c.body.val, ← suffix] at whole
  rcases SpanRun.split whole with ⟨mid, pre, body⟩ | ⟨_, impossible, _⟩
  · obtain ⟨_, ready⟩ := checked.laws.suffix suffix init
    obtain ⟨result, ran, same⟩ := AuthRun.sequence checked.laws.entry checked.laws.calls
      ready walk (checked.laws.prelude pre) body
    unfold RouteStep.Ran
    rw [checked.link.source, checked.link.reader, checked.link.view, checked.link.machine,
      checked.link.flag, checked.link.service]
    cases same
    exact ⟨_, ran⟩
  · cases impossible

theorem sound : Sound := by
  intro h p seen entries bindings live tx coverage substrate spends
  apply RouteStep.sound coverage substrate
  intro input spent
  rcases spends input spent with empty | ⟨a, evidence, c, executed⟩
  · exact Or.inl empty
  · exact Or.inr ⟨a, evidence, replay executed⟩

end EntryRun
