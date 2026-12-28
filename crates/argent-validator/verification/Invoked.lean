import InvokedSpec
import CheckedPaths
import PathRun
import EntryOutputs

open Aeneas Aeneas.Std Validator
open Selection (Build)

namespace Invoked

theorem locate {b : Build} {t : Target b}
    (appChecked : CheckedPaths.Selected b) (chosen : Selected t) :
    ∃ entries resolved k, Origin t entries resolved k := by
  obtain ⟨app, label, funcs, read, inside, atActor, compiled, list, atIndex, flag⟩ := chosen
  obtain ⟨_, readAgain, allActors⟩ := appChecked
  cases Result.ok_injective (read.symm.trans readAgain)
  obtain ⟨_, _, _, entries, _, _, actor, target, declared, _, _, _, matched⟩ :=
    allActors t.actor inside
  cases Option.some.inj (Result.ok_injective (atActor.symm.trans actor))
  cases Result.ok_injective (compiled.symm.trans target)
  obtain ⟨_, entryName, resolved, k, source, named, both, checked, _, sameDecl⟩ :=
    CheckedPaths.lookup matched list atIndex flag
  rw [← sameDecl] at source
  obtain ⟨_, _, _, slot, _, owner, authored, gate, _⟩ := both
  cases Result.ok_injective (owner.symm.trans checked.owner)
  cases Option.some.inj (slot.symm.trans checked.source)
  cases Option.some.inj (Result.ok_injective (authored.symm.trans checked.authored))
  exact ⟨entries, resolved, k, declared, ⟨entryName, source, named.2.2⟩, checked, gate⟩

theorem sound : Sound := by
  intro b readers accepted unique t chosen
  obtain ⟨entries, resolved, k, origin⟩ :=
    locate (CheckedPaths.sound readers accepted unique) chosen
  refine ⟨entries, resolved, k, origin, ?_⟩
  intro d tx laws ledger run
  obtain ⟨start, outputs⟩ := PathRun.sound origin.checked laws ledger run
  obtain ⟨groups, checked, length, indices, _, replay⟩ :=
    EntryOutputs.sound start outputs laws.body
  exact ⟨replay, groups, checked, length, indices⟩

end Invoked
