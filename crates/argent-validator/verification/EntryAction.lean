import EntryTreeSpec
import EntryScope
import ControlRun
import BindReplay

open Aeneas Aeneas.Std Validator ControlRun Statements
open check.values (Scope)
open check.functions (Command)
open FrameRun (Related State)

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

theorem Local.point {s t before l}
    (laws : Local functionsApi values namesApi readers names key call s t before)
    (calls : CheckedRun.Calls call) (read : (view).command s = .ok l) :
    Point view call.runtime s t l before := by
  refine ⟨calls.statements, laws.lexical read, laws.types, laws.casts, ?_⟩
  intro st rt related live i x y operand term
  have atOperand := EntryValue.ofStatement (laws.eval related live) related calls.expressions
    (Usage.InStatement.operand operand)
  exact atOperand.preserves term

theorem singleton {s t : S} {before after : Scope}
    (sim : Sim view call.runtime.entry lhs rhs before after (.statement s) (.statement t)) :
    SpanRun.Replay view call.runtime.entry rhs before after
      (Run view call.runtime.entry lhs (.statement s)) [t] := by
  intro st rt out related run
  cases run with
  | early head => exact sim related head
  | step head tail => cases tail; exact sim related head

theorem marker {s : S} {before : Scope} {ys : List S} {a : Usize}
    (hit : EntryCases.Marker view s) :
    SpanRun.Replay view call.runtime.entry rhs before before
      (Run view call.runtime.entry lhs (.statement s)) (SpanRun.part ys a a) := by
  simp only [SpanRun.part, Nat.sub_self, List.take_zero]
  intro st rt out related run
  cases run
  have ⟨_, _, read, _⟩ := hit
  exact ⟨_, .bind read (Action.marker hit) ⟨.done, .done⟩, .next related⟩

theorem binding {s : S} {before after : Scope} {xs ys : Slice S} {a b : Usize}
    (mem : s ∈ xs.val) (one : EntryLifetime.One bindings readers.bindings view xs.val)
    (check : BodySpec.BindingCoverage functionsApi values transitions bindings codec namesApi sourceApi readers names key
      ys s before a after b)
    (ctx : BindReplay.Context functionsApi values bindings namesApi readers names key call scripts s ys before a) :
    SpanRun.Replay view call.runtime.entry rhs before after
      (Run view call.runtime.entry lhs (.statement s)) (SpanRun.part ys.val a b) := by
  intro st rt out related run
  obtain ⟨_, ⟨result, i, rfl, source⟩, same⟩ :=
    BindReplay.sound functionsApi values transitions bindings codec namesApi sourceApi readers names key
      call scripts check ctx related run
  have copy := source
  obtain ⟨_, _, _, _, binder, expr, _, _, _, _, _, found, _, _, install, _⟩ := copy
  obtain ⟨_, _, _, _, _, custom, kind, syntaxRead, _⟩ := expr
  obtain ⟨cmd, read, count⟩ := one mem custom kind syntaxRead
  have size : (shape cmd).2.2.val = 1 := by
    unfold Lifetime.blockCount at count
    split at count <;> first | exact count | contradiction
  refine ⟨_, .bind read (Action.binding source found) ?_, same⟩
  rw [size]
  exact install

theorem ordinary {s t : S} {before after : Scope}
    (other : ¬ EntryCases.Marker view s)
    (plain : ¬ EntryCases.Binding bindings readers.bindings s)
    (laws : Local functionsApi values namesApi readers names key call s t before)
    (calls : CheckedRun.Calls call)
    (walk : Walk view (.statement s t) before after)
    (leaf : ∀ cmd, (view).command s = .ok cmd → bodies cmd = []) :
    Sim view call.runtime.entry lhs rhs before after (.statement s) (.statement t) := by
  cases walk with
  | statement read target head children =>
    apply headSim (m := call.runtime) (fun hit => Action.normal other plain hit)
      read target head children.extends (ControlShape.childrenUsed children) (laws.point calls read)
    have empty := leaf _ read
    have none : ∀ {rs initial final}, Walk view (.children [] rs) initial final → rs = [] := by
      intro rs initial final h
      cases h
      rfl
    rw [empty] at children
    intro i
    rw [empty, none children]
    exact emptyBlockSim

end EntryTree
