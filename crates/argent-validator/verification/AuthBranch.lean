import AuthRunSpec
import EntryValue
import EntryScope
import SilArm

open Aeneas Aeneas.Std Validator ControlRun Statements
open check.values (Scope)
open FrameRun (State Related)
open BodySpec (BodyState Selectors)
open SpanRun (part)

namespace AuthRun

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
    {eff : Effects S E Authored SourceRoute V}

local notation "view" => Preservation.view functionsApi values namesApi readers.syntax readers.values names key
local notation "rhs" => right view call.runtime
local notation "lhs" => EntryTree.machine functionsApi values bindings namesApi readers names key call scripts
local notation "src" => Step sourceApi readers.source view lhs (call.runtime.ops.flag) eff
  (Service functionsApi values bindings namesApi readers names key call scripts eff)
local notation "testAt" => Branch functionsApi values transitions bindings codec namesApi sourceApi readers names key call eff
local notation "nextAt" => Node functionsApi values transitions bindings codec namesApi sourceApi readers names key call scripts eff
local notation "readyAt" => Ready functionsApi values transitions bindings codec namesApi sourceApi readers names key call scripts eff
local notation "checkedStep" => BodySpec.AuthoredStep functionsApi values transitions bindings codec namesApi sourceApi readers names key
local notation "checkedRoute" => BodySpec.RouteStep functionsApi values transitions bindings codec namesApi sourceApi readers names key
local notation "scoped" => BodySpec.ScopedAuthored functionsApi values transitions bindings codec namesApi sourceApi readers names key
local notation "Exec" => Run view call.runtime.entry rhs


variable {nested : Slice Authored → Slice S → BodyState → Prop}

/-- A replay of a scoped child leaves the original scope live. -/
def Blocks (nested : Slice Authored → Slice S → BodyState → Prop) : Prop :=
  ∀ {x body arm before after l r exit},
    sourceApi.authored readers.source x = .ok (.Block body) →
    nested body arm before → scoped body arm before after →
    Related before.1 l r → Exec (.block arm.val) r exit →
    ∃ result, src x l result ∧ Same before.1 result exit

theorem branch {depth : Nat} {x : Authored} {c : E} {y : Authored} {z : Option Authored}
    {t : S} {before after : BodyState} {l r exit}
    (entry : call.runtime.entry = true)
    (blocks : Blocks (functionsApi := functionsApi) (values := values) (transitions := transitions)
      (bindings := bindings) (codec := codec) (namesApi := namesApi) (sourceApi := sourceApi)
      (readers := readers) (names := names) (key := key) (call := call) (scripts := scripts) (eff := eff) nested)
    (read : sourceApi.authored readers.source x = .ok (.If c y z))
    (laws : testAt nested depth c y z t before)
    (checked : BodySpec.IfCoverage functionsApi values transitions bindings codec namesApi sourceApi readers names key
      c y z t before after)
    (aligned : Related before.1 l r)
    (run : Exec (.statement t) r exit) :
    ∃ result, src x l result ∧ Same before.1 result exit := by
  induction depth generalizing x c y z t before after l r exit with
  | zero => cases laws
  | succ depth ih =>
    obtain ⟨point, sub⟩ := laws
    obtain ⟨ts, fs, body, test, mid, cmd, yes, operand, term, first, rest⟩ := checked
    obtain ⟨thenCtx, elseCtx⟩ := sub cmd yes first
    obtain ⟨b, valid, hit, child⟩ := SilBranch.branch cmd operand run
    have evaluated := EntryValue.term term (point aligned valid) _ hit
    cases b with
    | true =>
      obtain ⟨result, source, same⟩ := blocks yes thenCtx first aligned child
      exact ⟨result, .yes read evaluated source, same⟩
    | false =>
      cases z <;> cases fs <;> try contradiction
      · cases SilBranch.empty entry aligned child
        exact ⟨_, .skip read evaluated, .next aligned⟩
      rename_i other arm
      change Exec (.block arm.val) r exit at child
      have restored := EntryScope.scopedAuthored first
      have current := restored.reindex.mp aligned
      have transfer : ∀ {result}, Same mid.1 result exit → Same before.1 result exit := by
        intro result same
        cases same with
        | returned => exact .returned
        | next frames => exact .next (restored.reindex.mpr frames)
      obtain ⟨ifBlock, ifChain⟩ := elseCtx rfl rfl
      rcases rest with ⟨_, shape, inner⟩ | ⟨_, _, _, u, shape, single, nestedCheck⟩
      · obtain ⟨result, source, same⟩ := blocks shape (ifBlock shape) inner current child
        exact ⟨_, .no read evaluated source, transfer same⟩
      · have chain := Body.authoredIfSound nestedCheck
        obtain ⟨_, _, _, _, _, innerCmd, _⟩ := chain
        rw [single] at child
        obtain ⟨_, actual, closeSame⟩ := SilBranch.elseIf entry current innerCmd child
        obtain ⟨_, source, same⟩ :=
          ih shape (ifChain shape single) (Body.authoredIfSound nestedCheck) current actual
        exact ⟨_, .no read evaluated source, transfer (closeSame same)⟩

end AuthRun
