import RouteStepSpec

open Aeneas Aeneas.Std Validator ControlRun Statements
open FrameRun (State Related)
open RouteStep (Invocation)

namespace EntryRun

/-- A retained function and its body readers. The type fields allow
different source and target node types in different builds. The target
slice, source slice and boundary are each fixed once. -/
structure Site (a : Invocation) where
  A : Type
  R : Type
  T : Type
  B : Type
  C : Type
  M : Type
  F : Type
  VF : Type
  Ty : Type
  Field : Type
  Contract : Type
  Entry : Type
  Input : Type
  Output : Type
  Auth : Type
  Route : Type
  CodecContract : Type
  CodecEntry : Type
  CodecInput : Type
  CodecOutput : Type
  CodecAuth : Type
  CodecRoute : Type
  Key : Type
  D : Type
  functions : check.functions.Syntax A F Contract Entry Input Output Auth Route a.S a.E
  values : check.values.Values R VF a.Ty a.S a.E
  transitions : check.transition.Syntax T Ty a.S a.E
  bindings : check.bind.Syntax B a.S a.E
  codec : check.codec.Syntax C Field F CodecContract CodecEntry CodecInput CodecOutput
    CodecAuth CodecRoute a.S a.E
  namesApi : check.values.Names M Key
  readers : check.body.Readers A R T B C a.Q
  names : M
  key : Key
  call : CheckedRun.Invocation a.S a.E a.Ty a.V D
  scripts : BindRun.Scripts a.V
  entry : F
  xs : Slice a.X
  body : Slice a.S
  cursor : Usize
  before : check.values.Scope
  after : check.values.Scope
  initial : State Bytes a.V
  final : State Bytes a.V

variable {a : Invocation} (c : Site a)

abbrev Site.view := Preservation.view c.functions c.values c.namesApi
  c.readers.syntax c.readers.values c.names c.key

/-- Both the replay and the transport inventory use the very same
source, statement semantics, condition values and service behavior. -/
structure Linked : Prop where
  source : a.nodes = c.xs.val
  reader : a.q = c.readers.source
  view : a.view = c.view
  machine : a.sil = EntryTree.machine c.functions c.values c.bindings c.namesApi
    c.readers c.names c.key c.call c.scripts
  flag : a.flag = c.call.runtime.ops.flag
  service : a.serve = AuthRun.Service c.functions c.values c.bindings c.namesApi
    c.readers c.names c.key c.call c.scripts a.effects

/-- Local interpretation obligations at the retained entry. The prologue
must establish the input relation at the checked boundary. This premise
mentions only its execution, with no assumption that the suffix replays. -/
structure Laws : Prop where
  entry : c.call.runtime.entry = true
  calls : CheckedRun.Calls c.call
  live : Live c.view c.call.runtime (.sequence c.body.val) c.initial (.next c.final)
  prelude : ∀ {mid}, Run c.view c.call.runtime.entry (right c.view c.call.runtime)
      (.sequence (c.body.val.take c.cursor.val)) c.initial (.next mid) →
    Related c.before a.st mid
  suffix : ∀ {ys : Slice a.S} {ids}, ys.val = c.body.val.drop c.cursor.val →
    check.body.Selectors.new = .ok ids →
    ∃ depth, AuthRun.Ready c.functions c.values c.transitions c.bindings c.codec c.namesApi
      a.api c.readers c.names c.key c.call c.scripts a.effects depth c.xs ys (some c.entry) (c.before, ids)

/-- The suffix partition is the result returned by complete entry checking.
Execution is independently given on the whole plain Sil body. -/
structure Checked : Prop where
  link : Linked c
  coverage : BodySpec.EntryCoverage c.functions c.values c.transitions c.bindings c.codec
    c.namesApi a.api c.readers c.names c.key c.xs c.entry c.cursor c.before c.after
  body : c.functions.astProgramInst.body c.readers.syntax c.entry = .ok c.body
  laws : Laws c
  ran : Run c.view c.call.runtime.entry (Plain c.view c.call.runtime)
    (.sequence c.body.val) c.initial (.next c.final)

def Executes (a : Invocation) : Prop := ∃ c : Site a, Checked c

def Sound : Prop :=
  ∀ {h p seen entries bindings live tx},
    RouteOutput.Covers h p entries bindings → Lineage.Substrate live tx →
    RouteStep.SpendsUsing h p seen entries bindings live tx Executes →
    Lineage.TypedStep h p seen live tx ∧
    (Lineage.Binding h p seen → Lineage.Compatible p → Lineage.Initialized h p live →
      Lineage.Initialized h p (tx.after live))

end EntryRun
