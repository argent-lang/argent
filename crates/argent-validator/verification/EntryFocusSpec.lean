import FirstConditionSpec
import EntryWindowSpec
import SpanFocusSpec

open Aeneas Aeneas.Std Validator Statements ControlRun
open EntryRun (Site)
open RouteStep (Invocation)
open FrameRun (State Related)

namespace EntryFocus

variable {a : Invocation} (c : Site a)

abbrev action := AuthRun.Step a.api a.q a.view a.sil a.flag a.effects a.serve

/-- In the replay of this entry, the first n source statements and first
lo retained statements bring us to the stores in which the next node
executes. Both remainders complete from those very stores. -/
def Trace (n : Nat) (lo : Usize) (l : State Usize a.V) (r : State Bytes a.V) : Prop :=
  ∃ mid post,
    Run c.view c.call.runtime.entry (Plain c.view c.call.runtime)
      (.sequence (EntryWindow.first c)) c.initial (.next mid) ∧
    Related c.before a.st mid ∧
    SpanRun.Sequence (action (a := a)) (c.xs.val.take n) a.st (.next l) ∧
    Run c.view c.call.runtime.entry (right c.view c.call.runtime)
      (.sequence ((EntryWindow.rest c).take lo.val)) mid (.next r) ∧
    SpanRun.Sequence (action (a := a)) (c.xs.val.drop n) l (.next post) ∧
    Run c.view c.call.runtime.entry (right c.view c.call.runtime)
      (.sequence ((EntryWindow.rest c).drop lo.val)) r (.next c.final) ∧
    ∀ label, post.frame.globals label = c.final.frame.globals label

def Reached (n : Nat) (node : a.X) : Prop :=
  ∃ ys : Slice a.S, ∃ i : Usize, ∃ before lo after hi depth l r,
    ys.val = EntryWindow.rest c ∧ i.val = n ∧
    BodySpec.AuthoredStep c.functions c.values c.transitions c.bindings c.codec
      c.namesApi a.api c.readers c.names c.key ys (some c.entry)
      node i before lo after hi ∧
    AuthRun.NodeWith c.functions c.values c.transitions c.bindings c.codec c.namesApi a.api
      c.readers c.names c.key c.call c.scripts a.effects (AuthRun.positions c.call a.effects)
      (fun ls rs start => RouteBinding.Walk c (AuthRun.positions c.call a.effects) depth ls rs none start)
      ys (some c.entry) node i before lo after hi ∧
    Related before.1 l r ∧ Trace c n lo l r

/-- A condition at any top-level position uses the current scope and
store, including the effects of earlier statements. -/
def Evaluated (n : Nat) (x : a.E) : Prop :=
  ∃ lo : Usize, ∃ scope l mid s y b, Trace c n lo l mid ∧
    (EntryWindow.rest c)[lo.val]? = some s ∧
    FrameRun.Related scope l mid ∧ c.call.runtime.valid s mid ∧
    c.view.operand s 0#usize = .ok (some y) ∧
    check.values.term.equivalent c.values.TermsInst c.namesApi c.readers.values
      c.names c.key scope x y = .ok true ∧
    EntryValue.Point c.values.TermsInst c.namesApi c.readers.values c.names c.key scope
      c.call.domain (a.effects.eval l) (c.call.runtime.dst s mid) x ∧
    c.call.runtime.dst s mid y (c.call.runtime.ops.flag b) ∧ FirstCondition.Arm c s mid b

structure Sound : Prop where
  position {a : Invocation} {c : Site a} {p : AuthRun.Binding a.R a.V} {n : Nat} {node} :
    EntryWindow.Start c → EntryWindow.Body c p →
    RouteBinding.Supplies c p (AuthRun.positions c.call a.effects) →
    c.xs.val[n]? = some node → Reached c n node
  condition {a : Invocation} {c : Site a} {n : Nat} {node x yes no} :
    Reached c n node → a.api.authored c.readers.source node = .ok (.If x yes no) →
    Evaluated c n x

end EntryFocus
