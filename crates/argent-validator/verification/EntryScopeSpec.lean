import BodySpec

open Aeneas Aeneas.Std Validator BodySpec
open Statements (Extends visibleLocals)

namespace EntryScope

/-- A block may reuse storage beyond the live prefix. It leaves the
incoming depth, declarations and transaction environment unchanged. -/
structure Restored (before after : Scope) : Prop where
  extension : Extends before after
  used : after.used = before.used
  visible : visibleLocals after = visibleLocals before

/-- The production entry checker restores its incoming lexical scope. -/
def Sound : Prop :=
  ∀ {A V T B C Q M F VF TypeId Ty Field Contract Entry Input Output Auth Route
  CodecContract CodecEntry CodecInput CodecOutput CodecAuth CodecRoute
  S E Authored SourceRoute Key : Type}
  {functionsApi : check.functions.Syntax A F Contract Entry Input Output Auth Route S E}
  {values : check.values.Values V VF TypeId S E}
  {transitions : check.transition.Syntax T Ty S E}
  {bindings : check.bind.Syntax B S E}
  {codec : check.codec.Syntax C Field F CodecContract CodecEntry CodecInput CodecOutput
    CodecAuth CodecRoute S E}
  {namesApi : check.values.Names M Key} {sourceApi : check.body.Source Q S E Authored SourceRoute}
  {readers : check.body.Readers A V T B C Q} {names : M} {key : Key}
    {source : Slice Authored} {entrypoint : F} {start : Usize} {before after : Scope},
    check.body.check functionsApi values transitions bindings codec namesApi sourceApi
      readers names key before source entrypoint start = .ok (true, after) →
    Restored before after

end EntryScope
