import ServeRunSpec
import DispatchLinkSpec
import WirePairSpec
import WireAliasSpec

open Aeneas Aeneas.Std Validator ControlRun
open Statements (Bytes)
open FrameRun (State Related)
open check.values (Scope)
open check.codec (Serve)
open DispatchRun (Mode)

namespace Reply

/-- The service index may be chosen by covenant or by a typed input.
The server prelude and service statement are in one entry, at one
source position. The asserted reply must come from evaluating the
authored lambda with exactly the caller's argument values.

The prologue and block executions still come as separate premises.
A complete entry proof must supply them from a single successful run. -/
def Sound : Prop :=
  ∀ {A R T B C Q M F VF TypeId Ty Field Contract Entry Input Output Auth Route
    CodecContract CodecEntry CodecInput CodecOutput CodecAuth CodecRoute
    S E Authored SourceRoute Key V D : Type}
    {DM Id Err EntryModel : Type}
    (functionsApi : check.functions.Syntax A F Contract Entry Input Output Auth Route S E)
    (values : check.values.Values R VF TypeId S E)
    (transitions : check.transition.Syntax T Ty S E)
    (bindings : check.bind.Syntax B S E)
    (codec : check.codec.Syntax C Field F CodecContract CodecEntry CodecInput CodecOutput
      CodecAuth CodecRoute S E)
    (namesApi : check.values.Names M Key) (sourceApi : check.body.Source Q S E Authored SourceRoute)
    (readers : check.body.Readers A R T B C Q) (names : M) (key : Key)
    (call : CheckedRun.Invocation S E TypeId V D) (scripts : BindRun.Scripts V)
    (eval : State Usize V → TermRun.Eval E V)
    (tx : DispatchLink.World V) (method : check.values.dispatch.Method)
    (mode : Mode) (receiver : V) (args : List V) (result : V)
    (scan : check.bus.Dispatch DM Auth Id Err Entry EntryModel) (dm : DM)
    (owner : EntryModel) (body : Slice Auth)
    {entry : F} {position : Usize} {node : Authored} {stmts : Slice S} {answer : E}
    {before after : Scope} {block : S} {serve : Serve} {bus : Bytes} {script data : List U8} {l r exit},
    let d := Preservation.view functionsApi values namesApi readers.syntax readers.values names key
    DispatchLink.service tx method mode receiver args result →
    InputSelect.Selected tx.codec tx.active (DispatchLink.target mode) receiver scripts.active →
    tx.scripts[scripts.active]? = some script →
    WirePair.Served functionsApi.astProgramInst readers.syntax entry scan dm owner body
      script data position (tx.schema method) →
    WireAlias.Compatible tx.codec serve.method (tx.schema method) →
    tx.codec.domain = call.domain →
    sourceApi.serve readers.source position node = .ok (some serve) →
    codec.codec_param readers.codec entry 0#usize = .ok (some (bus, .Bytes)) →
    BodySpec.ServeCoverage functionsApi values transitions bindings codec namesApi sourceApi readers names key
      entry position node stmts answer block before after →
    WireServer.Laws codec readers.codec d call.runtime tx.codec bus serve.method.result →
    (∀ {region inner}, check.codec.serve_block codec readers.codec block serve bus = .ok (some region) →
      BodySpec.SilCoverage functionsApi values transitions bindings codec namesApi sourceApi readers names key
        stmts region.statements before inner →
      ServeRun.Context functionsApi values transitions bindings codec namesApi sourceApi readers names key call scripts eval
        serve region stmts answer before inner) →
    Related before l r → r.frame.globals bus = some (call.domain.bytes data) →
    Run d call.runtime.entry (right d call.runtime) (.statement block) r exit →
    ∃ out post, exit = .next out ∧ Related after post out ∧
    ServeRun.Source functionsApi values bindings namesApi readers names key call scripts eval serve stmts answer l args result post

end Reply
