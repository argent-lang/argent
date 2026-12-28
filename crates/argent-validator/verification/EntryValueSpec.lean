import EvaluationSpec

open Aeneas Aeneas.Std Validator TermRun
open check.values (Names Scope Terms)

namespace EntryValue

/-- A condition, route state or serve answer can be an authored expression
without an enclosing Sil statement. Its access rules only need to cover a
closed set of source expressions containing the operand at this point. -/
structure Point {V Ty S E M K D : Type} (terms : Terms V Ty S E) (names : Names M K)
    (a : V) (model : M) (key : K) (scope : Scope) (domain : Domain D)
    (src dst : Eval E D) (root : E) : Prop where
  laws : Laws terms names a model key scope domain src dst
  access : ∃ P, Usage.Closed terms a scope P ∧ P root ∧
    ∀ env, scope.environment = some env → AccessRun.Laws terms a env domain src dst P

/-- Conditions, route states, binding indices and dynamic identity operands
use the body term checker. Serve answers instead use dispatch comparison in
the scope following the lambda prefix, with the method's result width. -/
structure Sound : Prop where
  term {V Ty S E M K D : Type}
      {A T B C Q F VF U Field Contract Entry Input Output Auth Route
        CodecContract CodecEntry CodecInput CodecOutput CodecAuth CodecRoute Authored SourceRoute : Type}
      {transitions : check.transition.Syntax T U S E}
      {bindings : check.bind.Syntax B S E}
      {codec : check.codec.Syntax C Field F CodecContract CodecEntry CodecInput CodecOutput
        CodecAuth CodecRoute S E}
      {functionsApi : check.functions.Syntax A F Contract Entry Input Output Auth Route S E}
      {values : check.values.Values V VF Ty S E}
      {sourceApi : check.body.Source Q S E Authored SourceRoute}
      {readers : check.body.Readers A V T B C Q}
      {names : Names M K} {model : M} {key : K} {scope : Scope} {x y : E}
      {domain : Domain D} {src dst : Eval E D} :
    check.body.Readers.term transitions bindings codec functionsApi values sourceApi
        names readers model key scope x y = .ok true →
    Point values.TermsInst names readers.values model key scope domain src dst x →
    Preserves src dst x y
  answer {V Ty S E M K D : Type} {terms : Terms V Ty S E} {names : Names M K}
      {a : V} {model : M} {key : K} {scope : Scope} {x y : E} {width : Option Usize}
      {domain : Domain D} {src dst : Eval E D} :
    check.values.dispatch.argument terms names a model key scope x y width = .ok true →
    Point terms names a model key scope domain src dst x →
    ∀ {value}, dst y value → DispatchRun.Argument terms a domain src x width value

end EntryValue
