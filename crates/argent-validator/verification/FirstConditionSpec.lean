import FirstNodeSpec

open Aeneas Aeneas.Std Validator ControlRun Statements
open EntryRun (Site)
open RouteStep (Invocation)
open FrameRun (State)

namespace FirstCondition

variable {a : Invocation} (c : Site a)

/-- A successful statement takes the branch selected by the Boolean
value at this point. A missing else arm executes an empty block. -/
def Arm (s : a.S) (mid : State Bytes a.V) (b : Bool) : Prop :=
  ∃ yes no post, c.view.command s = .ok (.If yes no) ∧
    Run c.view c.call.runtime.entry (right c.view c.call.runtime)
      (.block (if b then yes.val else (no.map fun t => t.val).getD [])) mid (.next post)

/-- The first authored condition gets its operand, scope, incoming store
and actual value from the checked entry and its whole execution. -/
def Evaluated (x : a.E) : Prop :=
  ∃ s mid y b, (EntryWindow.rest c)[0]? = some s ∧
    FrameRun.Related c.before a.st mid ∧ c.call.runtime.valid s mid ∧
    c.view.operand s 0#usize = .ok (some y) ∧
    check.values.term.equivalent c.values.TermsInst c.namesApi c.readers.values
      c.names c.key c.before x y = .ok true ∧
    EntryValue.Point c.values.TermsInst c.namesApi c.readers.values c.names c.key c.before
      c.call.domain (a.effects.eval a.st) (c.call.runtime.dst s mid) x ∧
    c.call.runtime.dst s mid y (c.call.runtime.ops.flag b) ∧ Arm c s mid b

def Sound : Prop :=
  ∀ {a : Invocation} {c : Site a} {p : AuthRun.Binding a.R a.V} {node x yes no},
    EntryWindow.Start c → EntryWindow.Body c p → c.xs.val[0]? = some node →
    a.api.authored c.readers.source node = .ok (.If x yes no) → Evaluated c x

end FirstCondition
