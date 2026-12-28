import RouteBindingSpec
import SuffixScopeSpec

open Aeneas Aeneas.Std Validator ControlRun Statements
open EntryRun (Site)
open RouteStep (Invocation)
open FrameRun (State Related)

namespace EntryWindow

variable {a : Invocation} (c : Site a)

abbrev first := c.body.val.take c.cursor.val
abbrev rest := c.body.val.drop c.cursor.val

/-- Prefix operations need their own local interpreter laws. They run before
the suffix validity predicate applies. Their annotation records only a
visit on a normally completed prefix, independent of any guard conclusion. -/
def prefixModel : Model a.S a.E a.Ty a.V c.D :=
  { c.call.runtime with
    valid := fun s rt =>
      ∃ mid, Reaches c.view c.call.runtime (.sequence (first c)) c.initial (.next mid) s rt }

/-- These conditions are about the matched entry and the whole ordinary run.
The scoped predicate can always be chosen by SuffixScope.focus. Neither
reachability nor the initial relation assumes successful source execution. -/
structure Start : Prop where
  link : EntryRun.Linked c
  coverage : BodySpec.EntryCoverage c.functions c.values c.transitions c.bindings c.codec
    c.namesApi a.api c.readers c.names c.key c.xs c.entry c.cursor c.before c.after
  body : c.functions.astProgramInst.body c.readers.syntax c.entry = .ok c.body
  entry : c.call.runtime.entry = true
  calls : CheckedRun.Calls c.call
  visits : ∀ s rt, c.call.runtime.valid s rt ↔
    SuffixScope.Visited c.view c.call.runtime (first c) (rest c) c.initial c.final s rt
  prelude : ∀ {mid}, Run c.view c.call.runtime.entry (Plain c.view c.call.runtime)
      (.sequence (first c)) c.initial (.next mid) → Related c.before a.st mid
  ran : Run c.view c.call.runtime.entry (Plain c.view c.call.runtime)
    (.sequence c.body.val) c.initial (.next c.final)

/-- Keep every local interpreter obligation except the route evidence
replaced by the chosen policy. Only the checked suffix can request it. -/
def Body (p : AuthRun.Binding a.R a.V) : Prop :=
  ∀ {ys : Slice a.S} {ids}, ys.val = rest c →
    check.body.Selectors.new = .ok ids →
    ∃ depth, RouteBinding.Walk c p depth c.xs ys (some c.entry) (c.before, ids)

/-- A single source execution falls through and agrees at every
named binding with the final state of the given target execution. -/
def Replay (a : Invocation) (final : State Bytes a.V) : Prop :=
  ∃ post, SpanRun.Sequence (AuthRun.Step a.api a.q a.view a.sil a.flag a.effects a.serve)
    a.nodes a.st (.next post) ∧ ∀ label, post.frame.globals label = final.frame.globals label

/-- Derive the source replay without assuming a whole-body Live judgment.
The suffix uses the store supplied by the prefix of this execution. -/
def Sound : Prop :=
  ∀ {a : Invocation} {c : Site a} {p : AuthRun.Binding a.R a.V},
    Start c → Body c p → RouteBinding.Supplies c p (AuthRun.positions c.call a.effects) →
    Replay a c.final

end EntryWindow
