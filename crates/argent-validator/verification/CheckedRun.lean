import CheckedRunSpec
import Evaluation
import ControlRun
import Preservation
import ScopeReach

open Aeneas Aeneas.Std Validator Statements TermRun ControlRun
open check.values (Names Scope)
open FrameRun (Related)

namespace CheckedRun

variable {A B M K F C Entry Input Output Auth Route VF Ty S E V T : Type}
    {syntaxApi : check.functions.Syntax A F C Entry Input Output Auth Route S E}
    {api : check.values.Values B VF Ty S E} {names : Names M K}
    {a : A} {b : B} {model : M} {key : K} {call : Invocation S E Ty V T}
    {root : Visit S} {before after : Scope}

local notation "reader" => Preservation.view syntaxApi api names a b model key

/-- Discharge the operand premise of the control-flow proof by applying
expression induction in the two frames at the current point. -/
theorem ready (laws : Laws names b model key call syntaxApi api a root before after) :
    Ready reader call.runtime root before after where
  block := laws.block
  point inside read := by
    refine ⟨laws.calls.statements, laws.lexical inside read, laws.types, laws.casts, ?_⟩
    intro st rt related live i x y operand term
    have p := laws.evaluation inside related live
    refine TermRun.evaluated (domain := call.domain) term
      ⟨⟨p.entryScope, st.frame, rt.frame, related.stores, p.source, p.target⟩,
       p.logic, p.dispatch, T, call.runtime.lt, call.runtime.rt, call.sourceOps, call.targetOps,
       ⟨p.ordinary, laws.calls.expressions⟩⟩ (Usage.closed) (.operand operand) ?_
    intro env present
    obtain ⟨w, pre, _, _, access⟩ := p.entry env present
    exact ⟨w, pre, access⟩

theorem block {ss ts : List S} (checked : Walk reader (.block ss ts) before after)
    (laws : Laws names b model key call syntaxApi api a (.block ss ts) before after) :
    Replays reader call.runtime before before (.block ss) (.block ts) := by
  intro st rt out related run live
  exact ControlRun.walk (ready laws) checked related (annotate live run)

theorem sound : Sound where
  statement syntaxApi api names a b model key call _ _ _ _ accepted laws := by
    have checked := (Preservation.sound syntaxApi api names a b model key).statement accepted
    intro st rt out related run live
    exact ControlRun.walk (ready laws) checked related (annotate live run)
  block syntaxApi api names a b model key call _ _ _ _ accepted laws :=
    block ((Preservation.sound syntaxApi api names a b model key).block accepted) laws

end CheckedRun
