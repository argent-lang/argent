import RouteTicksSpec
import RouteLoop
import RouteBody

open Aeneas Aeneas.Std Validator ControlRun TransitionsSpec
open check.transition (Syntax Location Range Matched)
open Statements (Bytes View)
open TermRun (Domain Eval)
open FrameRun (State Related)
open RouteSlot (Slot World)

open check.transition (Route)
open RoutePart (StoreAt)

namespace RouteTicks

variable {A Ty S E K V T : Type} {api : Syntax A Ty S E} {a : A}
    {d : View S E K} {m : Model S E K V T} {dom : Domain V} {w : World V}
local notation "Exec" => Run d m.entry (right d m)
variable {ops : RouteCall.Builtins V} {route : Route} {body : Slice S} {array : Option E}
    {visible : Bool} {step : Matched E} {label : Bytes}

theorem iteration {st : StoreAt V} {out}
    (ctx : RouteBody.Context api a d m dom w ops)
    (checked : Body api a route body 0 array visible step)
    (full : step.next.val = body.val.length)
    (run : Exec (.block body.val) st out) :
    ∃ labels post, Lifetime.Block d body.val labels ∧
      RouteBody.Delivered api a m dom w ops route body 0 array visible step st post ∧
      out = .next (FrameRun.leave labels st post) := by
  cases run with
  | block ending actions =>
    have all : RouteGuard.code body 0 step.next.val = body.val := by
      simp [RouteGuard.code, full]
    rw [← all] at actions
    obtain ⟨post, rfl, delivery⟩ := RouteBody.sound ctx checked actions
    rw [ctx.entry] at ending
    exact ⟨_, post, ending, delivery, rfl⟩

theorem each {s : S} {binder} {js : List Nat} {st : StoreAt V} {out}
    (ctx : RouteBody.Context api a d m dom w ops)
    (binderAt : d.binder s 0#usize = .ok (some binder))
    (checked : Body api a route body 0 array visible step)
    (full : step.next.val = body.val.length)
    (run : Exec (.loop s body.val (js.map (fun j : Nat => dom.num (j : Int)))) st out) :
    ∃ post, out = .next post ∧ Each api a d m dom w ops route body array visible step binder.name js st post := by
  induction js generalizing st with
  | nil =>
    cases run
    exact ⟨_, rfl, .done⟩
  | cons j js ih =>
    rw [List.map_cons] at run
    cases run with
    | stop _ executed =>
      obtain ⟨_, _, _, _, bad⟩ := iteration ctx checked full executed
      contradiction
    | iter install ending executed tail =>
      obtain ⟨labels, mid, names, delivered, closed⟩ := iteration ctx checked full executed
      cases closed
      rw [ctx.entry] at ending
      change ∃ b, d.binder s 0#usize = .ok (some b) ∧ _ at ending
      obtain ⟨other, atZero, rfl⟩ := ending
      cases Option.some.inj (Result.ok_injective (binderAt.symm.trans atZero))
      cases SilHead.loopBinding ctx.entry binderAt install
      obtain ⟨post, done, rest⟩ := ih tail
      exact ⟨post, done, .next names delivered rest⟩

theorem sound : Sound := by
  intro A Ty S E K V T api a d m dom w ops range ys body i route array visible step st out
    ctx schedule head checked full run
  obtain ⟨n, _, count, bound, _, ⟨_, atBinder, labelEq⟩, loop⟩ :=
    RouteLoop.scheduled ctx.views (fun valid => (ctx.live valid).slot) schedule head run
  obtain ⟨post, done, iterations⟩ := each ctx atBinder checked full loop
  rw [labelEq] at iterations
  exact ⟨n, post, done, count, bound, iterations⟩

/-- In particular, the index passed to the checked body is the actual
iteration number for every slot in the range. -/
theorem covers {st post : StoreAt V} {js : List Nat}
    (trace : Each api a d m dom w ops route body array visible step label js st post)
    {j : Nat} (mem : j ∈ js) :
    ∃ start finish, start.frame.globals label = some (dom.num j) ∧
      RouteBody.Delivered api a m dom w ops route body 0 array visible step start finish := by
  induction trace with
  | done => contradiction
  | next _ delivered _ ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_, _, by simp [bind, Store.put], delivered⟩
    · exact ih later

end RouteTicks
