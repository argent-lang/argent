import EntryWindowSpec

open Aeneas Aeneas.Std Validator ControlRun Statements
open EntryRun (Site)
open RouteStep (Invocation)

namespace FirstNode

variable {a : Invocation} (c : Site a) (p : AuthRun.Binding a.R a.V)

/-- The first suffix position starts in the store left by the prelude.
The source statement determines the span. A marker can have width zero. -/
def Reached (x : a.X) : Prop :=
  ∃ ys : Slice a.S, ∃ ids after next depth mid,
    ys.val = EntryWindow.rest c ∧ check.body.Selectors.new = .ok ids ∧
    BodySpec.AuthoredStep c.functions c.values c.transitions c.bindings c.codec
      c.namesApi a.api c.readers c.names c.key ys (some c.entry)
      x 0#usize (c.before, ids) 0#usize after next ∧
    AuthRun.NodeWith c.functions c.values c.transitions c.bindings c.codec c.namesApi a.api
      c.readers c.names c.key c.call c.scripts a.effects p
      (fun ls rs start => RouteBinding.Walk c p depth ls rs none start)
      ys (some c.entry) x 0#usize (c.before, ids) 0#usize after next ∧
    FrameRun.Related c.before a.st mid ∧
    Run c.view c.call.runtime.entry (right c.view c.call.runtime)
      (.sequence ys.val) mid (.next c.final)

def Sound : Prop :=
  ∀ {a : Invocation} {c : Site a} {p : AuthRun.Binding a.R a.V} {x},
    EntryWindow.Start c → EntryWindow.Body c p → c.xs.val[0]? = some x → Reached c p x

end FirstNode
