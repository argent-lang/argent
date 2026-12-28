import PeerScheduleSpec
import PeerSite
import SilFor
import NoWriteRun

open Aeneas Aeneas.Std Validator Statements ControlRun

namespace PeerSchedule

private abbrev plainModel {S E Ty V T : Type} (m : Model S E Ty V T) : Model S E Ty V T :=
  { m with valid := fun _ _ => True }

theorem sound : Sound := by
  intro b k d resolved xs r g active total mine covenant ops laws checked empty run sil m v ticks
  obtain ⟨next, loop, start, stop, max, body, position, count, index, state, lookup, guard,
    found, _, loopRead, _, countName, startRead, stopRead, maxRead, _, indexName,
    binding, atGuard, stateName, auth, offset⟩ := checked.loop
  cases Result.ok_injective (countName.symm.trans checked.countName)
  let pos := g.countAt.val + 3 + next.val
  rw [checked.suffix, List.getElem?_drop] at found
  obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp found
  have split : k.body.val = k.body.val.take pos ++ loop :: k.body.val.drop (pos + 1) := by
    conv_lhs => rw [← List.take_append_drop pos k.body.val]
    rw [List.drop_eq_getElem_cons inside, eq]
  unfold PathRun.Runs at run
  rw [split] at run
  have later : g.boundAt.val < pos := by have := checked.later; unfold pos; omega
  rcases SpanRun.split run with ⟨mid, pref, more⟩ | ⟨_, impossible, _⟩
  · obtain ⟨ready, live⟩ := PeerSite.bound ops checked.covenant checked.call checked.active
      later empty pref
    have stored := checked.live (cursor := pos) (by unfold pos; omega) pref
    cases more with
    | step head tail =>
      obtain ⟨cmd, lo, hi, cap, binder, binderAt, spelling⟩ := laws.loop loopRead
      obtain ⟨_, _, _, _, first, last, maximum, schedule, action, execution⟩ :=
        SilHead.scheduledAction (m := plainModel m) cmd lo hi cap head
      have read := ops.guards.identifier stopRead last
      simp only [FrameRun.targetLocation, ready.1, LayoutRun.targetSlot, Store.read] at read
      rw [laws.integer startRead first, checked.first, laws.integer maxRead maximum] at schedule
      obtain ⟨n, value, _, _, planned⟩ := laws.schedule.ticks schedule
      have same := d.call.domain.num_inj (value.symm.trans (Option.some.inj (read.symm.trans stored)))
      rw [same, Int.toNat_natCast] at planned
      rw [planned] at execution action
      refine ⟨loop, body, index, state, lookup, guard, binder, mid, _, indexName,
        stateName, binding, atGuard, auth, spelling.symm ▸ offset, binderAt, ready, execution, ?_⟩
      intro s before reached
      have site := Reaches.loop (m := m) cmd action reached
      constructor
      · rw [split]
        exact PeerSite.earlier pref (.first site tail)
      · have kept := checked.covenant.2 pos loop found later.ne'
        have point := Reaches.first site .empty
        exact (NoWriteRun.reached ops.readers.noWrite (xs := [loop])
          (by simpa using kept) point).trans live
  · cases impossible

end PeerSchedule
