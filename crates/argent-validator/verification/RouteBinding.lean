import RouteBindingSpec

open Aeneas Aeneas.Std Validator
open RouteStep (Invocation)
open EntryRun (Site)
open BodySpec (BodyState)

namespace RouteBinding

variable {a : Invocation} {c : Site a} {p q : AuthRun.Binding a.R a.V}

private abbrev Arms (c : Site a) :=
  AuthRun.Branch c.functions c.values c.transitions c.bindings c.codec
    c.namesApi a.api c.readers c.names c.key c.call a.effects

private theorem arms {nest next : Slice a.X → Slice a.S → BodyState → Prop}
    (lift : ∀ {xs ys start}, nest xs ys start → next xs ys start)
    {depth cond yes no t before}
    (old : Arms c nest depth cond yes no t before) :
    Arms c next depth cond yes no t before := by
  induction depth generalizing cond yes no t before with
  | zero => cases old
  | succ n ih =>
    obtain ⟨test, branch⟩ := old
    refine ⟨test, ?_⟩
    intro ts fs body mid read block checked
    obtain ⟨child, other⟩ := branch read block checked
    refine ⟨lift child, ?_⟩
    intro x arm present matched
    obtain ⟨plain, nested⟩ := other present matched
    exact ⟨fun h => lift (plain h), fun h single => ih (nested h single)⟩

theorem sound : Sound := by
  intro a c p q supplies depth
  induction depth with
  | zero =>
    intro xs ys ep start old
    cases old
  | succ n ih =>
    intro xs ys ep start old
    obtain ⟨lifetime, nodes⟩ := old
    refine ⟨lifetime, ?_⟩
    intro x i before lo after hi reached atSource checked
    have node := nodes reached atSource checked
    refine ⟨node.embed, ?_, ?_, ?_, node.serve⟩
    · intro body t actual read atHead command
      exact ih (node.block read atHead command)
    · intro test yes no t read atHead
      obtain ⟨d, branch⟩ := node.branch read atHead
      exact ⟨d, arms (c := c) (fun h => ih h) branch⟩
    · intro external routes read
      obtain ⟨context, schedule, atRoute⟩ :=
        node.routes (external := external) (routes := routes) read
      refine ⟨context, schedule, ?_⟩
      intro r k ids pos plan visible result index found source selector checkedRoute
        operands l rt s head aligned valid
      obtain ⟨size, writes, prepared⟩ :=
        atRoute index found source selector checkedRoute operands head aligned valid
      exact ⟨size, writes, supplies context valid source aligned operands prepared⟩

end RouteBinding
