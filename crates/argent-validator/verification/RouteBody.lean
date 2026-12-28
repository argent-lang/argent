import RouteBodySpec
import RoutePart
import RouteCall

open Aeneas Aeneas.Std Validator ControlRun TransitionsSpec
open check.transition (Syntax Location Range Matched)
open Statements (Bytes View)
open TermRun (Domain Eval)
open FrameRun (State Related)
open RouteSlot (Slot World)

open check.transition (Route Materialized)
open RouteGuard (Readers)
open RoutePart (StoreAt)

namespace RouteBody

variable {A Ty S E K V T : Type} {api : Syntax A Ty S E} {a : A}
    {d : View S E K} {m : Model S E K V T} {dom : Domain V} {w : World V}
local notation "Exec" => Run d m.entry (right d m)
variable {ops : RouteCall.Builtins V} {route : Route} {ys : Slice S} {i : Nat}
    {array : Option E} {visible : Bool} {result : Matched E} {st : StoreAt V} {out : Exit Bytes V}

theorem material {facts : Materialized} (ctx : Context api a d m dom w ops)
    (accepted : Materializes api a route facts ys i array visible result)
    (run : Exec (.sequence (RouteGuard.code ys i result.next.val)) st out) :
    ∃ post, out = .next post ∧ Built api a m dom w ops route facts ys i array visible result st post := by
  obtain ⟨empty, j, k, l, source, actual, wrapped, authored, layout, selected, invoke⟩ := accepted
  obtain ⟨ij, sourceRun⟩ := RoutePart.authored ctx.entry ctx.views authored
  obtain ⟨jk, layoutRun⟩ := RoutePart.layout ctx.entry ctx.views layout
  obtain ⟨kl, selectRun⟩ := RoutePart.selector ctx.entry ctx.views selected
  have last := invoke.1
  obtain ⟨first, bound, tail⟩ := RoutePart.split ij (by omega) sourceRun run
  obtain ⟨second, stored, rest⟩ := RoutePart.split jk (by omega) layoutRun tail
  obtain ⟨post, chosen, call⟩ := RoutePart.split kl (by omega) selectRun rest
  obtain ⟨done, effect⟩ := RouteCall.sound ctx.views (fun valid => (ctx.live valid).slot)
    ctx.builtins invoke call
  exact ⟨post, done, empty, j, k, l, source, actual, wrapped, first, second,
    ij, jk, kl, last, bound, stored, chosen, effect⟩

theorem sound : Sound := by
  intro A Ty S E K V T api a d m dom w ops ys i route array visible result st out ctx checked run
  have direct : ∀ {fixed}, ScriptGuard api a route.location ys i fixed result →
      out = .next st ∧ result.source = none ∧ (∃ s, m.valid s st) ∧
      RouteGuard.Locked dom w st.frame.globals route.location fixed := by
    intro fixed guard
    obtain ⟨done, lock⟩ := RouteGuard.sound ctx.views ctx.live guard run
    exact ⟨done, guard.2.1, lock⟩
  cases tag : route.output <;> simp only [Body, Delivered, tag] at checked ⊢
  case ExactSelf =>
    obtain ⟨done, empty, lock⟩ := direct checked
    exact ⟨st, done, empty, rfl, lock⟩
  case Foreign => exact material ctx checked run
  case Current actor =>
    cases strategy : Strategy route actor <;> rw [strategy] at checked
    case none =>
      obtain ⟨facts, matchFacts, accepted⟩ := checked
      obtain ⟨post, done, effect⟩ := material ctx accepted run
      exact ⟨post, done, facts, matchFacts, effect⟩
    case some kind =>
      cases kind with
      | ActiveInput =>
        obtain ⟨done, empty, lock⟩ := direct checked
        exact ⟨st, done, empty, rfl, lock⟩
      | Fixed =>
        obtain ⟨_, matchName, guard⟩ := checked
        obtain ⟨done, empty, lock⟩ := direct guard
        exact ⟨st, done, _, matchName, empty, rfl, lock⟩

end RouteBody
