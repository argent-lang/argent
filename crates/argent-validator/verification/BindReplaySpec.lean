import BindSliceSpec
import EntryValueSpec
import CheckedRunSpec
import SpanRunSpec

open Aeneas Aeneas.Std Validator ControlRun
open check.values (Scope)
open FrameRun (Related)

namespace BindReplay

variable {A R T B C Q M F VF TypeId Ty Field Contract Entry Input Output Auth Route
    CodecContract CodecEntry CodecInput CodecOutput CodecAuth CodecRoute
    S E Authored SourceRoute Key V D : Type}
    (functionsApi : check.functions.Syntax A F Contract Entry Input Output Auth Route S E)
    (values : check.values.Values R VF TypeId S E)
    (transitions : check.transition.Syntax T Ty S E)
    (bindings : check.bind.Syntax B S E)
    (codec : check.codec.Syntax C Field F CodecContract CodecEntry CodecInput CodecOutput
      CodecAuth CodecRoute S E)
    (namesApi : check.values.Names M Key) (sourceApi : check.body.Source Q S E Authored SourceRoute)
    (readers : check.body.Readers A R T B C Q) (names : M) (key : Key)
    (call : CheckedRun.Invocation S E TypeId V D) (scripts : BindRun.Scripts V)

local notation "view" => Preservation.view functionsApi values namesApi readers.syntax readers.values names key

/-- Each binding has one source action, independently of the number of
statements used to implement it. The installed value is the input index. -/
def bind : SpanRun.Action S V :=
  fun node st out => ∃ result i, out = .next result ∧
    BindRun.Source bindings readers.bindings view call.domain scripts call.runtime.src node st result i

/-- Local obligations on the precise operands and the two stores around
this binding. Both start with the live invariant at the retained let.
The term comparison and the successful guards come from
the checker and the execution respectively. -/
structure Context (node : S) (target : Slice S) (before : Scope) (cursor : Usize) : Prop where
  entry : call.runtime.entry = true
  frontend : DeclareRun.Frontend view node true 0 1 before
  syntaxViews : BindSlice.Readers bindings.astSilInst readers.bindings view
  primitive : ∀ {r out next t}, target.val[cursor.val]? = some t → call.runtime.valid t r →
    BindRun.Target bindings readers.bindings call.domain call.runtime.dst target cursor next r out →
    BindRun.Laws bindings readers.bindings view call.domain scripts call.runtime.dst node target cursor r out
  point : ∀ {checked t l r x}, Related before l r →
    check.bind.check bindings readers.bindings node target cursor = .ok (some checked) →
    target.val[cursor.val]? = some t → call.runtime.valid t r →
    (x = checked.index.1 ∨ ∃ y, checked.hash = some (x, y)) →
    EntryValue.Point values.TermsInst namesApi readers.values names key before call.domain
      (call.runtime.src node l) (call.runtime.dst t r) x

/-- With faithful readers and local execution laws, accepting this
binding and running its exact slice implements the source binding.
Both executions leave related stacks for the next step. -/
def Sound : Prop :=
  ∀ {A R T B C Q M F VF TypeId Ty Field Contract Entry Input Output Auth Route
    CodecContract CodecEntry CodecInput CodecOutput CodecAuth CodecRoute
    S E Authored SourceRoute Key V D : Type}
    (functionsApi : check.functions.Syntax A F Contract Entry Input Output Auth Route S E)
    (values : check.values.Values R VF TypeId S E)
    (transitions : check.transition.Syntax T Ty S E)
    (bindings : check.bind.Syntax B S E)
    (codec : check.codec.Syntax C Field F CodecContract CodecEntry CodecInput CodecOutput
      CodecAuth CodecRoute S E)
    (namesApi : check.values.Names M Key) (sourceApi : check.body.Source Q S E Authored SourceRoute)
    (readers : check.body.Readers A R T B C Q) (names : M) (key : Key)
    (call : CheckedRun.Invocation S E TypeId V D) (scripts : BindRun.Scripts V)
    {target : Slice S} {node : S} {before after : Scope} {cursor next : Usize},
    BodySpec.BindingCoverage functionsApi values transitions bindings codec namesApi sourceApi readers names key
      target node before cursor after next →
    Context functionsApi values bindings namesApi readers names key call scripts node target before cursor →
    let d := Preservation.view functionsApi values namesApi readers.syntax readers.values names key
    SpanRun.Replay d call.runtime.entry (right d call.runtime) before after
      (bind functionsApi values bindings namesApi readers names key call scripts node)
      (SpanRun.part target.val cursor next)

end BindReplay
