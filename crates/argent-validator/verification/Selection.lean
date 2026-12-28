import SelectionSpec
import GateIdentity
import Gate
import Complete

open Aeneas Aeneas.Std Validator

namespace Selection

theorem sound : Sound := by
  intro b readers accepted
  obtain ⟨_, app, read, actors⟩ := Gate.programVerification b.gate b.dispatch b.bounds
    b.routes b.contracts b.reader b.model b.compiled accepted.gate
  obtain ⟨_, readAgain, coverage⟩ :=
    Complete.sound readers.owner readers.body accepted.complete
  cases Result.ok_injective (read.symm.trans readAgain)
  refine ⟨app, read, ?_⟩
  intro i inside
  obtain ⟨id, label, contract, entries, actor, compiled, _, declared, header, gate⟩ := actors i inside
  obtain ⟨_, _, _, actor', compiled', full⟩ := coverage i inside
  cases Option.some.inj (Result.ok_injective (actor.symm.trans actor'))
  cases Result.ok_injective (compiled.symm.trans compiled')
  obtain ⟨_, expansions, families, declared', expand, family, covered⟩ := full
  cases Result.ok_injective (declared.symm.trans declared')
  refine ⟨id, label, contract, entries, families, expansions, actor, compiled, declared,
    header, family, expand, ?_⟩
  intro j member
  obtain ⟨decl, atDecl, both⟩ := covered j member
  have verified := gate j member
  unfold Complete.EntryCovered at both
  have agreement := readers.program
  unfold Build.api at agreement
  rw [← agreement] at both
  obtain ⟨resolved, target, authored, resolvedAt, sameId, source, checks, joined,
    labelName, funcs, pos, key, list, _, unique⟩ := GateIdentity.sound verified atDecl both
  rw [readers.program] at key list unique
  exact ⟨decl, resolved, target, authored, labelName, funcs, pos.val, atDecl, resolvedAt,
    sameId, source, key, list, unique, checks, joined⟩

end Selection
