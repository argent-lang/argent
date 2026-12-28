import SourceSlotsSpec
import GroupOrder
import IndexMap

open Aeneas Aeneas.Std
open FrameRun (State)

namespace SourceSlots

variable {S E X R V : Type}

theorem canonical_source (eff : AuthRun.Effects S E X R V)
    (group : R → Nat) (count length range : Nat) :
    Source (canonical eff group count length range) group count length range := by
  intro x st inside
  simp [canonical, inside]

theorem sound : Sound := by
  intro S E X R V eff group count length range groups source agreement
  obtain ⟨_, size, atSlots, _⟩ := GroupOrder.sound agreement
  refine ⟨?_, size⟩
  intro x st selected atGroup
  have inside : group x < length :=
    (List.getElem_of_getElem? atGroup).elim (fun bound _ => by simpa only [size] using bound)
  have same := atSlots (group x) inside
  rw [atGroup] at same
  rw [Option.some.inj same]
  exact source x st inside

/-- The first authorized output can occupy transaction position one. -/
theorem displaced {eff : AuthRun.Effects S E X R V} {group : R → Nat}
    {x : R} {st : State Usize V} (first : group x = 0)
    (found : eff.world.authorized eff.world.active 0 = some 1) :
    ((canonical eff group 1 1 1).demand false x st).indices = [1] := by
  rw [canonical_source eff group 1 1 1 x st (by simp [first])]
  change IndexMap.indices eff.world (slots 1 1 1 (group x)) = [1]
  simp [slots, first, IndexMap.indices, found]

end SourceSlots
