import RouteCoverSpec
import RouteDemand
import RouteStore

open Aeneas Aeneas.Std Validator ControlRun TransitionsSpec
open check.transition (Syntax Location Range Matched)
open Statements (Bytes View)
open TermRun (Domain Eval)
open FrameRun (State Related)
open RouteSlot (Slot World)

open check.transition (Route)
open RoutePart (StoreAt)

open RouteDemand (Demand Check Holds Passes Positions start Direct)
open RouteStore (Kept Scratch)
open check.transition (Materialized)

namespace RouteCover

variable {A Ty S E K V T : Type} {api : Syntax A Ty S E} {a : A}
    {d : View S E K} {m : Model S E K V T} {dom : Domain V} {w : World V}

variable {ops : RouteCall.Builtins V} {scratch : Bytes → Prop} {route : Route} {ys : Slice S}
    {i : Nat} {array : Option E} {visible : Bool} {result : Matched E}
    {st post : StoreAt V} {claim : Check V} {index : Nat}

private theorem direct {fixed loc}
    (slot : Slot dom w st.frame.globals loc index)
    (agrees : Direct w st claim fixed)
    (lock : RouteGuard.Locked dom w st.frame.globals loc fixed) :
    ∃ coin, w.outputs[index]? = some coin ∧ Passes w ops coin claim := by
  obtain ⟨_, coin, current, atCoin, correct⟩ := lock
  cases RouteDemand.unique slot current
  refine ⟨coin, atCoin, ?_⟩
  cases fixed with
  | none =>
    change claim = .exact at agrees
    subst claim
    exact correct
  | some label =>
    obtain ⟨expected, rfl, read⟩ := agrees
    change st.frame.globals label = some (w.script coin.lockingScript) at correct
    exact w.script_inj (Option.some.inj (correct.symm.trans read))

private theorem material {facts}
    (slot : Slot dom w post.frame.globals route.location index)
    (agrees : Values api a m route facts st visible claim ys i array result)
    (built : RouteBody.Built api a m dom w ops route facts ys i array visible result st post) :
    ∃ coin, w.outputs[index]? = some coin ∧ Passes w ops coin claim := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, src, layout, selection, call⟩ := built
  obtain ⟨_, coin, _, ident, _, _, _, state, tail, live, atSlot, atCoin,
    proof, _, arg, _, value, evaluated, stateAt, checked⟩ := call
  cases RouteDemand.unique slot atSlot
  obtain ⟨accept, rfl, satisfied⟩ :=
    agrees src layout selection live proof arg value evaluated stateAt
  exact ⟨coin, atCoin, ident, state, tail, satisfied, checked⟩

theorem item
    (slot : Slot dom w post.frame.globals route.location index)
    (agrees : Item api a m w route st visible claim ys i array result)
    (delivery : RouteBody.Delivered api a m dom w ops route ys i array visible result st post) :
    ∃ coin, w.outputs[index]? = some coin ∧ Passes w ops coin claim := by
  cases tag : route.output <;> simp only [RouteBody.Delivered, Item, tag] at agrees delivery
  case ExactSelf =>
    obtain ⟨_, rfl, _, lock⟩ := delivery
    exact direct slot agrees lock
  case Foreign => exact material slot agrees delivery
  case Current actor =>
    cases strat : Strategy route actor <;> rw [strat] at agrees delivery
    case none =>
      obtain ⟨_, choice, built⟩ := delivery
      exact material slot (agrees _ choice) built
    case some script =>
      cases script with
      | ActiveInput =>
        obtain ⟨_, rfl, _, lock⟩ := delivery
        exact direct slot agrees lock
      | Fixed =>
        obtain ⟨_, choice, _, rfl, ⟨s, live⟩, lock⟩ := delivery
        exact direct slot (agrees _ choice s live) lock

theorem sound : Sound := by
  intro A Ty S E K V T api a d m dom w ops size route ys i visible result st post scratch demand
    ⟨writes, positions, items⟩ sized executed
  have kept := RouteStore.executed writes sized executed
  refine ⟨kept, ?_⟩
  intro j index atIndex
  have lt := (List.getElem?_eq_some_iff.mp atIndex).choose
  have instanceAt : ∃ first last body offset array step,
      Kept scratch (start dom st j route.location) first ∧
      (∀ label, route.location = .Single label → first = st) ∧
      Site api a route ys i result body offset array step ∧
      RouteBody.Delivered api a m dom w ops route body offset array visible step first last := by
    have bound := positions
    cases loc : route.location <;> simp only [RouteExec.Executed, Positions, loc] at executed bound
    case Single =>
      refine ⟨st, post, ys, i, none, result, ?_, fun _ _ => rfl, ?_, executed⟩
      · exact ⟨rfl, rfl, fun _ _ => rfl⟩
      · simp [Site, loc]
    case Range r =>
      obtain ⟨n, k, body, step, loop, full, last, _, count, _, trace⟩ := executed
      have eq : demand.indices.length = n :=
        Int.ofNat_inj.mp (dom.num_inj (Option.some.inj (bound.2.1.symm.trans count)))
      obtain ⟨l, r, before, hit⟩ := RouteStore.item writes sized trace
        (List.mem_range.mpr (lt.trans_eq eq))
      refine ⟨l, r, body, 0, result.source, step, before, by simp, ?_, hit⟩
      simp only [Site, loc]
      exact ⟨trivial, trivial, full, k, last, loop⟩
  obtain ⟨first, last, _, _, _, _, prior, once, site, delivery⟩ := instanceAt
  have current := RouteStore.delivered writes delivery
  have slot := RouteDemand.position (st := st) (g := last.frame.globals) positions atIndex
    (fun label h => (current.globals label h).trans (prior.globals label h))
  exact item slot (items lt prior once site) delivery

end RouteCover
