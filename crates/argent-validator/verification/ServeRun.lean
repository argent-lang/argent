import ServeRunSpec
import EntryTree
import WireServer

open Aeneas Aeneas.Std Validator ControlRun
open Statements (Bytes)
open FrameRun (State Related)
open check.values (Scope)
open check.codec (Serve ServeBody ANSWER)

namespace ServeRun

theorem installed {V : Type} {scope : Scope} {l : State Usize V} {r : State Bytes V}
    (args : List (Bytes × V)) (aligned : Related scope l r) :
    Related scope (install l args) (WireServer.install r args) := by
  induction args generalizing l r with
  | nil => exact aligned
  | cons arg rest ih =>
    simp only [install, WireServer.install, List.foldl_cons]
    apply ih
    refine ⟨aligned.ids, aligned.labels, aligned.stores.active,
      aligned.stores.leftLength, aligned.stores.rightLength, aligned.stores.slots, ?_⟩
    intro name'
    simp only [WireServer.put, Store.put, aligned.stores.globals]

variable {A R T B C Q M F VF TypeId Ty Field Contract Entry Input Output Auth Route
    CodecContract CodecEntry CodecInput CodecOutput CodecAuth CodecRoute
    S E Authored SourceRoute Key V D : Type}
    {functionsApi : check.functions.Syntax A F Contract Entry Input Output Auth Route S E}
    {values : check.values.Values R VF TypeId S E}
    {transitions : check.transition.Syntax T Ty S E}
    {bindings : check.bind.Syntax B S E}
    {codec : check.codec.Syntax C Field F CodecContract CodecEntry CodecInput CodecOutput
      CodecAuth CodecRoute S E}
    {namesApi : check.values.Names M Key} {sourceApi : check.body.Source Q S E Authored SourceRoute}
    {readers : check.body.Readers A R T B C Q} {names : M} {key : Key}
    {call : CheckedRun.Invocation S E TypeId V D} {scripts : BindRun.Scripts V}
    {eval : State Usize V → TermRun.Eval E V}

local notation "view" => Preservation.view functionsApi values namesApi readers.syntax readers.values names key

theorem compute {method : Serve} {region : ServeBody S E} {stmts : Slice S} {answer : E}
    {before inner : Scope} {l r out block received provided}
    (context : Context functionsApi values transitions bindings codec namesApi sourceApi readers names key call scripts eval
      method region stmts answer before inner)
    (checked : BodySpec.SilCoverage functionsApi values transitions bindings codec namesApi sourceApi readers names key
      stmts region.statements before inner)
    (compare : check.values.dispatch.argument values.TermsInst namesApi readers.values names key inner
      answer region.answer (Operand.resultWidth method.method.result) = .ok true)
    (related : Related before l r)
    (executed : WireServer.Region codec readers.codec view call.runtime
      method region block r out received provided) :
    Source functionsApi values bindings namesApi readers names key call scripts eval method stmts answer l received provided := by
  obtain ⟨_, _, _, post, s, kind, _, _, rfl, prefixRun, _, localRead, typed, valid, value, _⟩ := executed
  obtain ⟨_, ready⟩ := context.prefixLaws
  obtain ⟨_, replay, same⟩ :=
    EntryTree.sequence context.entry context.views context.calls ready checked (installed _ related) prefixRun
  cases same with
  | next frames =>
    exact ⟨_, replay, EntryValue.sound.answer compare (context.site frames valid localRead
      typed) value⟩

theorem sound : Sound := by
  intro A R T B C Q M F VF TypeId Ty Field Contract Entry Input Output Auth Route
    CodecContract CodecEntry CodecInput CodecOutput CodecAuth CodecRoute
    S E Authored SourceRoute Key V D
    functionsApi values transitions bindings codec namesApi sourceApi readers names key
    call scripts eval c entry position node stmts answer before after block method bus data l r exit
    d domain methodAt parameter checked laws localLaws aligned initial run
  obtain ⟨_, _, region, inner, found, param, _, accepted, covered, compare, _⟩ := checked
  cases Option.some.inj (Result.ok_injective (methodAt.symm.trans found))
  cases Option.some.inj (Result.ok_injective (parameter.symm.trans param))
  have ctx := localLaws accepted covered
  have boundary := Wire.serveBlockSound codec readers.codec block method bus region accepted
  rw [← domain] at initial
  obtain ⟨out, received, provided, done, observed, executed⟩ :=
    WireServer.observe ctx.entry laws initial boundary run
  have matched : check.values.dispatch.argument values.TermsInst namesApi readers.values names key
      inner answer region.answer (Operand.resultWidth method.method.result) = .ok true := by
    cases kind : method.method.result <;> simp only [kind, Operand.resultWidth] at compare ⊢ <;> exact compare
  exact ⟨out, received, provided, done, observed, compute ctx covered matched aligned executed⟩

end ServeRun
