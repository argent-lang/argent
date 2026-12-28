import EntryTreeSpec
import WireServerSpec
import OperandSpec

open Aeneas Aeneas.Std Validator ControlRun
open Statements (Bytes)
open FrameRun (State Related)
open check.values (Scope)
open check.codec (Serve ServeBody ANSWER)

namespace ServeRun

/-- Install decoded parameters over the caller's captured environment.
Resolved IDs stay on their own stack while entry names bind as symbols. -/
def install {V : Type} (st : State Usize V) (args : List (Bytes × V)) : State Usize V :=
  args.foldl (fun r arg => {r with frame := Store.put r.frame arg.2 (.symbol arg.1)}) st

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
    (eval : State Usize V → TermRun.Eval E V)

local notation "view" => Preservation.view functionsApi values namesApi readers.syntax readers.values names key
local notation "src" => EntryTree.machine functionsApi values bindings namesApi readers names key call scripts

/-- Executing a lambda with the decoded values reaches its final
expression and supplies the answer. At exit the argument names and
prefix declarations go out of scope. Assignments to captured variables
survive according to ordinary block scoping. -/
def Source (method : Serve) (stmts : Slice S) (answer : E) (st : State Usize V)
    (received : List V) (provided : V) (out : State Usize V) : Prop :=
  ∃ post labels,
    Run view call.runtime.entry src (.sequence stmts.val)
      (install st ((method.binders.val.map alloc.vec.Vec.deref).zip received)) (.next post) ∧
    DispatchRun.Argument values.TermsInst readers.values call.domain (eval post)
      answer (Operand.resultWidth method.method.result) provided ∧
    Lifetime.Block view stmts.val labels ∧
    out = FrameRun.leave (method.binders.val.map alloc.vec.Vec.deref ++ labels) st post

/-- The local obligations at the checked prefix and answer site. The
source expression sees the frame after the prefix. Only the actual
answer declaration supplies the target evaluator for that expression. -/
structure Context (method : Serve) (region : ServeBody S E) (stmts : Slice S)
    (answer : E) (before inner : Scope) : Prop where
  entry : call.runtime.entry = true
  views : BindSlice.Readers bindings.astSilInst readers.bindings view
  calls : CheckedRun.Calls call
  prefixLaws : ∃ n, EntryTree.Ready functionsApi values transitions bindings codec namesApi sourceApi readers names key call scripts
    n stmts region.statements before
  site : ∀ {l r s kind}, Related inner l r → call.runtime.valid s r →
    codec.«local» readers.codec s = .ok (some (ANSWER, kind, 0#usize, region.answer)) →
    check.codec.matches_type kind method.method.result = .ok true →
    EntryValue.Point values.TermsInst namesApi readers.values names key inner call.domain
      (eval l) (call.runtime.dst s r) answer

/-- A checked service computes a reply from its own captured environment.
Here the bus is the first argument after the entry prologue. The server
need not have a caller. The protected prefix must
reach the answer check on every successful execution. -/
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
    (eval : State Usize V → TermRun.Eval E V) (c : WireValue.Codec V)
    {entry : F} {position : Usize} {node : Authored} {stmts : Slice S} {answer : E}
    {before after : Scope} {block : S} {method : Serve} {bus : Bytes} {data : List U8} {l r exit},
    let d := Preservation.view functionsApi values namesApi readers.syntax readers.values names key
    c.domain = call.domain →
    sourceApi.serve readers.source position node = .ok (some method) →
    codec.codec_param readers.codec entry 0#usize = .ok (some (bus, .Bytes)) →
    BodySpec.ServeCoverage functionsApi values transitions bindings codec namesApi sourceApi readers names key
      entry position node stmts answer block before after →
    WireServer.Laws codec readers.codec d call.runtime c bus method.method.result →
    (∀ {region inner}, check.codec.serve_block codec readers.codec block method bus = .ok (some region) →
      BodySpec.SilCoverage functionsApi values transitions bindings codec namesApi sourceApi readers names key
        stmts region.statements before inner →
      Context functionsApi values transitions bindings codec namesApi sourceApi readers names key call scripts eval
        method region stmts answer before inner) →
    Related before l r →
    r.frame.globals bus = some (call.domain.bytes data) →
    Run d call.runtime.entry (right d call.runtime) (.statement block) r exit →
    ∃ out received provided, exit = .next out ∧ WireServer.Observed c method.method data received provided ∧
      ∃ result, Related after result out ∧
      Source functionsApi values bindings namesApi readers names key call scripts eval method stmts answer l received provided result

end ServeRun
