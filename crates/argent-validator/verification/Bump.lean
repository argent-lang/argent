import BumpSpec
import EntryLet
import InlineReturn
import Displaced

open Aeneas Aeneas.Std Validator
open RouteStep (Invocation)
open EntryRun (Site)

namespace Bump

theorem initializer {a : Invocation} {c : Site a} {final h p owner tx decl rhs} {k : Nat} {coin}
    (linked : EntryRun.Linked c) (body : Body c decl rhs)
    (replay : InlineTrace.Replay a final h p owner tx)
    (paid : (tx.authorized a.effects.world.input.outpoint)[k]? = some coin) :
    ∃ value bytes, c.call.runtime.src decl a.st rhs value ∧ a.codec.encode value bytes ∧
      coin.lockingScript = h.lock ((p.frame owner).redeem bytes) := by
  obtain ⟨marker, label, arg, nodes, first, plain, declaration, lookup⟩ := body
  obtain ⟨mid, state, bytes, run, read, encode, lock⟩ := InlineReturn.sound replay nodes paid
  cases run with
  | step mark tail =>
    cases EntryLet.sound.marker linked first plain mark
    cases tail with
    | step bind done =>
      cases done
      obtain ⟨value, evaluated, installed⟩ := EntryLet.sound.installed linked declaration bind
      cases Option.some.inj (installed.symm.trans (lookup _ _ read))
      exact ⟨_, bytes, evaluated, encode, lock⟩

theorem sound : Sound := by
  refine ⟨initializer, ?_⟩
  intro a c final h p owner decl rhs count amount record decoy successor input t
    linked body source current delta replay
  obtain ⟨_, _, _, singleton, _, atOne, _, _⟩ := Displaced.sound input successor [decoy] []
  have paid : ((LedgerProjection.project t).authorized input.outpoint)[0]? = some successor := by
    rw [singleton]
    rfl
  obtain ⟨value, bytes, evaluated, encoded, lock⟩ := initializer linked body replay paid
  obtain ⟨x, y, countAt, amountAt, rfl⟩ := source.add value evaluated
  have left := c.call.domain.num_inj (Option.some.inj (countAt.symm.trans current))
  have right := c.call.domain.num_inj (Option.some.inj (amountAt.symm.trans delta))
  subst x y
  have packed := source.encode 9 (by decide) bytes encoded
  rw [packed] at lock
  exact ⟨atOne, lock⟩

theorem fromEntry : FromEntry := by
  intro b h p seen runs e entries resolved k handles scripts decoy successor decl rhs count amount record
    tx d site frame matched typed body counter current delta
  have replay := matched.replay
  rw [ExitReplay.Replay, typed] at replay
  have linked : EntryRun.Linked site := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have actual := (sound.displaced (decoy := decoy) (successor := successor)
    linked body counter current delta replay).2
  refine ⟨actual, ?_⟩
  intro different wrong
  exact different (wrong.symm.trans actual)

end Bump
