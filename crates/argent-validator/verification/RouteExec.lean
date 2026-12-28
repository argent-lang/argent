import RouteExecSpec
import RouteCount
import RouteTicks
import Transitions

open Aeneas Aeneas.Std Validator ControlRun TransitionsSpec
open check.transition (Syntax Location Range Matched)
open Statements (Bytes View)
open TermRun (Domain Eval)
open FrameRun (State Related)
open RouteSlot (Slot World)

open check.transition (Route)
open RoutePart (StoreAt)

namespace RouteExec

theorem sound : Sound := by
  intro A Ty S E K V T api a d m dom w ops size ys i route visible result st out
    ctx schedule length accepted run
  have shape := Transitions.sound accepted
  cases location : route.location <;> simp only [Matches, Executed, location] at shape ⊢
  case Single => exact RouteBody.sound ctx shape run
  case Range r =>
    obtain ⟨j, body, step, count, head, item, full, last⟩ := shape
    obtain ⟨le, counting⟩ := RouteCount.sound ctx length count
    have codeEq : RouteGuard.code ys i.val result.next.val =
        RouteGuard.code ys i.val j ++ RouteGuard.code ys j (j+1) := by
      unfold RouteGuard.code
      rw [last, show j + 1 - i.val = j - i.val + (j + 1 - j) by omega,
        List.take_add, List.drop_drop, Nat.add_sub_of_le le]
    rw [codeEq] at run
    rcases SpanRun.split run with ⟨mid, first, loop⟩ | ⟨_, _, first⟩
    · obtain ⟨eq, matched⟩ := counting first
      cases eq
      obtain ⟨n, post, done, counted, bound, iterations⟩ :=
        RouteTicks.sound ctx schedule head item full loop
      exact ⟨post, done, n, j, body, step, head, full, last, matched n counted, counted, bound, iterations⟩
    · cases (counting first).1

end RouteExec
