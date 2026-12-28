import RouteCountSpec
import RouteTicksSpec

open Aeneas Aeneas.Std Validator ControlRun TransitionsSpec
open check.transition (Syntax Location Range Matched)
open Statements (Bytes View)
open TermRun (Domain Eval)
open FrameRun (State Related)
open RouteSlot (Slot World)

open check.transition (Route)
open RoutePart (StoreAt)

namespace RouteExec

variable {A Ty S E K V T : Type} (api : Syntax A Ty S E) (a : A)
    (d : View S E K) (m : Model S E K V T) (dom : Domain V) (w : World V)
    (ops : RouteCall.Builtins V) (size : V → Option Nat)

/-- The successful execution of a checked output transition. The
singleton case uses the current span. A range uses the whole body
of its retained loop, with the same checked count and source array
for every iteration. -/
def Executed (route : Route) (ys : Slice S) (i : Nat) (visible : Bool)
    (result : Matched E) (st post : StoreAt V) : Prop :=
  match route.location with
  | .Single _ => RouteBody.Delivered api a m dom w ops route ys i none visible result st post
  | .Range r =>
    ∃ n : Nat, ∃ j body, ∃ step : Matched E,
      Loop api a r ys j body ∧ step.next.val = body.val.length ∧
      result.next.val = j + 1 ∧
      RouteCount.Counted m st size route.state result.source n ∧
      st.frame.globals (bytes r.count) = some (dom.num n) ∧ (n : Int) ≤ r.maximum.val ∧
      RouteTicks.Each api a d m dom w ops route body result.source visible step
        (bytes r.position) (List.range n) st post

/-- The output checker covers the same half-open interval on which
the Sil interpreter runs. An early return in that interval is impossible. -/
def Sound : Prop :=
  ∀ {A Ty S E K V T : Type} {api : Syntax A Ty S E} {a : A}
    {d : View S E K} {m : Model S E K V T} {dom : Domain V} {w : World V} {ops : RouteCall.Builtins V}
    {size : V → Option Nat} {ys : Slice S} {i : Usize} {route visible result st out},
    RouteBody.Context api a d m dom w ops →
    RouteLoop.Schedule dom m →
    RouteCount.Length api a m dom st size →
    check.transition.check api a route ys i visible = .ok (some result) →
    Run d m.entry (right d m) (.sequence (RouteGuard.code ys i.val result.next.val)) st out →
    ∃ post, out = .next post ∧ Executed api a d m dom w ops size route ys i.val visible result st post

end RouteExec
