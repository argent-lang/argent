import OutputRulesSpec
import CoordinatedInput
import ScriptRun
import Invoked

open Aeneas Aeneas.Std Validator

namespace OutputRules

theorem sound : Sound := by
  intro b x vm layouts h p seen readers accepted names views checks faithful models
    tx i t d script live event valid empty same covenant ops
  obtain ⟨entries, resolved, k, origin, _⟩ := Invoked.sound readers accepted names event.selected
  have view := same origin
  have run := (ScriptRun.interpret readers accepted views checks faithful models event).2 origin view
  refine ⟨entries, resolved, k, origin, run, ?_⟩
  rw [view, ← event.active] at ops
  rw [← event.active]
  refine ⟨?_, fun together =>
    CoordinatedInput.sound readers origin valid event.reads together ops empty run⟩
  have syntaxView := GuardPrimitives.readers ops.readers ops.require
  have output := origin.checked.outputs
  unfold check.outputs.check_body at output
  obtain ⟨kind, read, _⟩ := ReaderProof.bindOk output
  cases kind with
  | Delegate =>
    have checked := origin.gate.delegate
    rw [readers.program] at checked
    exact .inl ⟨read, DelegateCount.sound read checked origin.checked.retained
      (GuardPrimitives.exactCase syntaxView ops.guards) run⟩
  | Leader =>
    obtain ⟨observations⟩ := GuardTrace.execution (body := k.body) ops.entry empty
      (GuardPrimitives.sound ops.entry syntaxView ops.guards) run
    exact .inr ⟨read, ReaderOutputs.allowedOfExecution b.reader b.api.SourceInst b.bounds
      k.decl resolved k.body _ read origin.checked.outputs observations⟩

end OutputRules
