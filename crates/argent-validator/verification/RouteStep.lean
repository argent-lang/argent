import RouteStepSpec
import Terminal
import TracePaths
import AuthTrace
import IndexMap
import RouteCoin
import Lineage

open Aeneas Aeneas.Std Validator ControlRun Statements
open FrameRun (State)
open Lineage (Coin Tx Plan Hashes Presented Env)

namespace RouteStep

variable {h : Hashes} {p : Plan} {seen : Presented} {entries : Slice check.transport.Entry}
    {bindings : Nat → Assign.Bindings} {live : List Coin} {tx : Tx}

private theorem inside {α : Type} {xs : List α} {i : Nat} {x : α}
    (found : xs[i]? = some x) : i < xs.length :=
  (List.getElem?_eq_some_iff.mp found).elim fun bound _ => bound

/-- The trace is fixed before we choose an output. Recover the hit,
transport row, position within the demand and absolute ledger index. -/
theorem locate {input k : Nat} {a : Invocation} {coin : Coin} {post done hits}
    (spent : Evidence h p seen entries bindings live tx input a)
    (trace : AuthTrace.Sequence a.api a.q a.view a.sil a.flag a.effects a.serve
      a.nodes a.st (.next post) done hits)
    (atSlot : (tx.authorized input)[k]? = some coin) :
    ∃ hit ∈ hits, ∃ (r : Nat) (route : check.transport.Route) (j i : Nat),
      a.entry.routes.val[r]? = some route ∧ a.project hit.1 = .ok (.Ok route) ∧
      (a.effects.demand false hit.1 hit.2).indices[j]? = some i ∧
      a.effects.world.authorized a.effects.world.active k = some i ∧
      a.effects.world.outputs[i]? = some coin := by
  obtain ⟨g, j, slots, atGroup, member⟩ :=
    (SlotPartition.sound spent.partition).atSlot k (inside atSlot)
  obtain ⟨hit, reached, resolves⟩ :=
    Terminal.sound spent.terminal trace g (inside atGroup)
  obtain ⟨r, route, atRoute, projected⟩ :=
    TracePaths.sound spent.readers spent.inventory trace hit reached
  obtain ⟨i, ordinal, atCoin⟩ := spent.ledger (spent.spent.symm ▸ atSlot)
  have checked := spent.partition
  rw [← spent.spent] at checked
  have bound := IndexMap.sound spent.ledger checked spent.indices hit.1 hit.2
    (resolves.symm ▸ atGroup) member
  have atIndex := bound.trans ordinal
  exact ⟨hit, reached, r, route, j, i, atRoute, projected, atIndex, ordinal, atCoin⟩

/-- Start at a ledger slot, recover its declaration and find a route
in the executed arm. Its index and transport entry refer to that same
coin even for a range following other outputs. -/
theorem slot {input k : Nat} {a : Invocation} {coin : Coin}
    (coverage : RouteOutput.Covers h p entries bindings)
    (spent : Evidence h p seen entries bindings live tx input a) (executed : Ran a)
    (atSlot : (tx.authorized input)[k]? = some coin) :
    ∃ code : Lineage.Output, code.Checked h p a.entry.caller.val ∧
      code.Passes h p seen a.env a.entry.caller.val a.effects.world.input coin := by
  obtain ⟨_, run⟩ := executed
  obtain ⟨_, hits, trace, holds⟩ := AuthTrace.sound run
  obtain ⟨hit, reached, r, route, j, _, atRoute, projected, atIndex, _, atCoin⟩ :=
    locate spent trace atSlot
  obtain ⟨values, fixed, data⟩ :=
    spent.operands trace hit reached route projected j (inside atIndex)
  obtain ⟨code, projection, _⟩ := coverage a.e a.entry spent.entryAt r route atRoute values fixed
  have row : RouteCoin.Row a.codec h p a.env a.entry (bindings a.e) r
      ((a.effects.demand false hit.1 hit.2).expect j) :=
    ⟨route, values, code, atRoute, fixed, projection, data code projection⟩
  exact RouteCoin.sound coverage spent.entryAt spent.primitive row (holds hit reached) atIndex atCoin

theorem sound : Sound := by
  intro h p seen entries bindings live tx coverage substrate spends
  suffices step : Lineage.TypedStep h p seen live tx from
    ⟨step, fun binding compatible before => step.preserves binding compatible before⟩
  refine ⟨substrate, ?_⟩
  intro input consumed
  rcases spends input consumed with ⟨empty, coin, member, same, actor, env, active⟩ | ⟨a, ran, exe⟩
  · refine ⟨coin, member, same, actor, env, active, ?_⟩
    simp [empty]
  · exact ⟨_, ran.member, ran.spent, _, _, ran.active, fun _ _ pos => slot coverage ran exe pos⟩

end RouteStep
