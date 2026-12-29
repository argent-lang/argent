import EntryPathSpec
import Spawn
import TerminalGate
import NoWrite
import Current
import Observed
import ExpansionCursor

open Aeneas Aeneas.Std Validator

namespace EntryPath

theorem sound : Sound := by
  intro b id contract entries families expansions resolved target readers compiled declared both
  obtain ⟨index, decl, authored, atDecl, lookup, owner, xs, gate, joined⟩ := both
  obtain ⟨_, pre, bodyFacts, cursor, authoredAgain, preludeRead, factsRead, front, back⟩ := joined
  cases Option.some.inj (Result.ok_injective (xs.symm.trans authoredAgain))
  obtain ⟨_, _, _, body, _, ends, _, source, retained, _, _, _, _, sections⟩ := front
  obtain ⟨_, _, _, _, _, ownerAgain, declarations, sourceAt, again, _⟩ := source
  cases Result.ok_injective (owner.symm.trans ownerAgain)
  cases Result.ok_injective (declared.symm.trans declarations)
  cases Option.some.inj (atDecl.symm.trans sourceAt)
  cases Option.some.inj (Result.ok_injective (xs.symm.trans again))
  obtain ⟨before, after, scope, same, coverage, ⟨code, read, noReturn⟩, terminal⟩ := back
  cases Result.ok_injective (read.symm.trans retained)
  have outputs := gate.outputs
  unfold check.outputs.check at outputs
  rw [readers.program, retained, bind_ok] at outputs
  have current := sections.outputs
  rw [readers.current] at current
  obtain ⟨_, _, boundary, _, _⟩ := Spawn.matchAt_sound sections.spawnOk
  have locals := sections.locals
  rw [readers.current] at locals
  have inputs := (Current.inputsSound _ _ _ _ _ _ sections.inputs).advances
  have observations := (Observed.sound _ _ _ _ _ _ _ sections.observations).1
  have expansion : ends.afterObservations.val ≤ ends.afterExpansions.val := by
    rw [ExpansionCursor.sound sections.expansions]
    exact Nat.le_add_right _ _
  have outputEnd := (Current.outputsSound _ _ _ _ _ _ current).advances
  have ordered := inputs.trans (observations.trans (expansion.trans (outputEnd.trans boundary)))
  exact ⟨⟨index, decl, authored, pre, bodyFacts, body, ends.afterExpansions,
    ends.afterOutputs, cursor, before, after⟩, atDecl, lookup, owner, xs,
    preludeRead, factsRead, retained, same.trans retained, outputs, current,
    boundary, ⟨contract, _, _, compiled, locals, sections.localAliases, ordered⟩,
    (by
      intro other found
      cases Result.ok_injective (compiled.symm.trans found)
      exact sections.incoming),
    NoWrite.bodySafe noReturn, fun handles read => TerminalGate.sound (terminal handles read),
    scope, coverage⟩

end EntryPath
