import EntryValueSpec
import CheckedRunSpec
import Evaluation
import Operand

open Aeneas Aeneas.Std Validator TermRun
open check.values (Names Scope Terms)

namespace EntryValue

variable {V Ty S E M K D : Type} {terms : Terms V Ty S E} {names : Names M K}
    {a : V} {model : M} {key : K} {scope : Scope} {domain : Domain D}
    {src dst : Eval E D} {x y : E}

/-- A statement operand can use the same frames and call refinement as
the statement interpreter. The live set includes its nested accesses. -/
theorem ofStatement {R : Type} {call : CheckedRun.Invocation S E Ty D R} {s t st rt}
    (point : CheckedRun.AtPoint terms names a model key call s t scope st rt)
    (related : FrameRun.Related scope st rt)
    (calls : OrdinaryRun.Refines call.sourceOps call.targetOps)
    (live : Usage.InStatement terms a scope s x) :
    Point terms names a model key scope call.domain (call.runtime.src s st) (call.runtime.dst t rt) x := by
  refine ⟨⟨⟨point.entryScope, st.frame, rt.frame, related.stores, point.source, point.target⟩,
    point.logic, point.dispatch, R, call.runtime.lt, call.runtime.rt, call.sourceOps,
    call.targetOps, ⟨point.ordinary, calls⟩⟩, _, Usage.closed, live, ?_⟩
  intro env present
  obtain ⟨world, pre, _, _, access⟩ := point.entry env present
  exact ⟨world, pre, access⟩

theorem Point.preserves (point : Point terms names a model key scope domain src dst x)
    (checked : Values.Fidelity terms names a model key scope
      (ValuesSpec.Access terms.accessSyntaxInst a) x y) :
    Preserves src dst x y := by
  obtain ⟨_, closed, live, access⟩ := point.access
  exact evaluated checked point.laws closed live access

section
variable {A T B C Q F VF U Field Contract Entry Input Output Auth Route
      CodecContract CodecEntry CodecInput CodecOutput CodecAuth CodecRoute Authored SourceRoute : Type}
    {transitions : check.transition.Syntax T U S E}
    {bindings : check.bind.Syntax B S E}
    {codec : check.codec.Syntax C Field F CodecContract CodecEntry CodecInput CodecOutput
      CodecAuth CodecRoute S E}
    {functionsApi : check.functions.Syntax A F Contract Entry Input Output Auth Route S E}
    {values : check.values.Values V VF Ty S E}
    {sourceApi : check.body.Source Q S E Authored SourceRoute}
    {readers : check.body.Readers A V T B C Q}

theorem termFidelity
    (checked : check.body.Readers.term transitions bindings codec functionsApi values sourceApi
        names readers model key scope x y = .ok true) :
    Values.Fidelity values.TermsInst names readers.values model key scope
      (ValuesSpec.Access values.TermsInst.accessSyntaxInst readers.values) x y :=
  Values.soundWithAccess _ _ _ _ _ _ checked

theorem term
    (checked : check.body.Readers.term transitions bindings codec functionsApi values sourceApi
        names readers model key scope x y = .ok true)
    (point : Point values.TermsInst names readers.values model key scope domain src dst x) :
    Preserves src dst x y :=
  point.preserves (termFidelity checked)

end

variable {width : Option Usize}

theorem matchedFidelity
    (matched : Operand.AnswerMatches terms a names model key scope x y width) :
    Values.Arg terms a
      (Values.Fidelity terms names a model key scope (ValuesSpec.Access terms.accessSyntaxInst a))
      x y width := by
  rcases matched with ⟨ordinary, compared⟩ | ⟨n, h, bytes, rfl, read, kind, size, literal, content⟩
  · exact .inl ⟨ordinary, Values.soundWithAccess _ _ _ _ _ _ compared⟩
  refine .inr ⟨h, n, rfl, read, kind, UScalar.eq_of_val_eq size, ?_⟩
  rw [content]
  exact Values.fixedBytesSound literal (by rw [← content]; exact size)

theorem answerFidelity
    (checked : check.values.dispatch.argument terms names a model key scope x y width = .ok true) :
    Values.Arg terms a
      (Values.Fidelity terms names a model key scope (ValuesSpec.Access terms.accessSyntaxInst a))
      x y width :=
  matchedFidelity (Operand.argument_sound _ _ _ _ _ _ _ _ _ checked)

/-- The bytes of a fixed-width string are supplied directly by the source
answer rule. Ordinary results use the expression comparison at this point. -/
theorem answer
    (checked : check.values.dispatch.argument terms names a model key scope x y width = .ok true)
    (point : Point terms names a model key scope domain src dst x)
    {value} (run : dst y value) :
    DispatchRun.Argument terms a domain src x width value := by
  rcases answerFidelity checked with ⟨ordinary, pair⟩ | ⟨h, n, rfl, read, kind, size, literal⟩
  · exact .ordinary ordinary (point.preserves pair value run)
  obtain ⟨_, _, rules⟩ := point.laws.dispatch
  rw [rules.literal literal run]
  exact .literal read kind size

theorem sound : Sound where
  term checked point := EntryValue.term checked point
  answer checked point := EntryValue.answer checked point

end EntryValue
