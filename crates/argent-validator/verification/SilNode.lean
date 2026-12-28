import EntryTree

open Aeneas Aeneas.Std Validator ControlRun Statements
open check.values (Scope)

namespace EntryTree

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

local notation "view" => Preservation.view functionsApi values namesApi readers.syntax readers.values names key
local notation "lhs" => machine functionsApi values bindings namesApi readers names key call scripts
local notation "rhs" => right view call.runtime
local notation "atNode" => AtNode functionsApi values transitions bindings codec namesApi sourceApi readers names key call scripts
local notation "readyAt" => Ready functionsApi values transitions bindings codec namesApi sourceApi readers names key call scripts

/-- Replay the retained span for one checked Sil statement. Control children
replay their own sequences and restore the bindings that end with the block. -/
theorem single {s : S} {ys : Slice S} {before after : Scope} {i cursor next : Usize} {depth : Nat}
    (entry : call.runtime.entry = true)
    (views : BindSlice.Readers bindings.astSilInst readers.bindings view)
    (calls : CheckedRun.Calls call)
    (one : EntryLifetime.One bindings readers.bindings view [s])
    (atStep : atNode (readyAt depth) s ys before cursor after next)
    (check : BodySpec.SilStep functionsApi values transitions bindings codec namesApi sourceApi
      readers names key ys s i before cursor after next) :
    SpanRun.Replay view call.runtime.entry rhs before after
      (Run view call.runtime.entry lhs (.statement s)) (SpanRun.part ys.val cursor next) := by
  rcases EntryCases.step check with
    ⟨hit, rfl, rfl⟩ | bind | ⟨other, plain, t, seen, width, matched⟩
  · intro st rt out related run
    exact marker (ys := ys.val) (a := next) hit related run
  · intro st rt out related run
    let source := Slice.from [s] (by scalar_tac)
    have covers : EntryLifetime.One bindings readers.bindings view source.val := by
      change EntryLifetime.One bindings readers.bindings view [s]
      exact one
    exact binding (xs := source) (List.mem_cons_self ..) covers bind (atStep.binding bind) related run
  · rw [SpanRun.one seen width]
    apply singleton
    rcases matched with ⟨walk, leaf⟩ | nested
    · exact ordinary other plain (atStep.ordinary seen width) calls walk leaf
    · apply control other plain seen width atStep calls nested
      rintro ls rs start stop ctx ⟨inner, child, _⟩
      cases depth with
      | zero => cases ctx
      | succ depth =>
        exact closeBlock entry views ctx.1 ctx.2.1 child (sequence entry views calls ctx child)

end EntryTree
