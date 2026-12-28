import CheckedPathsSpec
import EntryPath
import SelectedEntries

open Aeneas Aeneas.Std Validator

namespace CheckedPaths

theorem sound : Sound := by
  intro b readers accepted unique
  obtain ⟨app, appRead, selected⟩ := SelectedEntries.sound readers accepted unique
  refine ⟨app, appRead, ?_⟩
  intro i inside
  obtain ⟨id, label, contract, entries, families, expansions, actorRead, contractRead, entriesRead,
    header, familiesRead, expansionsRead, retained, funcs, positions, paired⟩ := selected i inside
  refine ⟨id, label, contract, entries, families, expansions, actorRead, contractRead, entriesRead,
    header, familiesRead, expansionsRead, retained, funcs, positions, ?_⟩
  intro j
  obtain ⟨label, target, resolved, sourceName, named, lookup, owner, both⟩ := paired j
  exact ⟨label, target, resolved, sourceName, named, lookup, owner, both,
    EntryPath.sound readers contractRead entriesRead both⟩

/-- Recover the checked cut for the actual invoked target at a flagged
position, with its exact source slot and declaration. -/
theorem lookup {b : Selection.Build} {id contract entries families expansions}
    {retained : Slice b.F} {j : Nat} {target : b.F}
    (matching : MatchWith b (Path b) id contract entries families expansions)
    (funcsRead : b.api.funcs b.reader contract = .ok retained)
    (atTarget : retained.val[j]? = some target)
    (flag : b.api.entrypoint b.reader target = .ok true) :
    ∃ (i : Fin entries.val.length) (label : Slice U8) (resolved : b.Resolved) (k : EntryPath.Cut b),
      b.api.SourceInst.entry_name b.reader (entries.val.get i) = .ok label ∧
      CompleteSpec.NamedAt (b.api.entrypoint b.reader) (b.api.func_name b.reader)
        retained label j target ∧
      SelectedEntries.Both b id contract entries families expansions resolved target ∧
      EntryPath.Checked id entries resolved target k ∧
      k.index = EntryBijection.sourceIndex entries i ∧ k.decl = entries.val.get i := by
  obtain ⟨actual, read, positions, paired⟩ := matching
  have sameFuncs := Result.ok_injective (read.symm.trans funcsRead)
  subst actual
  obtain ⟨live, getTarget⟩ := List.getElem?_eq_some_iff.mp atTarget
  let position : EntryBijection.Flagged (b.api.entrypoint b.reader) retained :=
    ⟨⟨j, live⟩, by simpa only [List.get_eq_getElem, getTarget] using flag⟩
  obtain ⟨i, atPosition⟩ := positions.surjective position
  have pair := paired i
  rw [atPosition] at pair
  obtain ⟨label, matched, resolved, sourceName, named, _, owner, both, k, path⟩ := pair
  have sameTarget : matched = target := Option.some.inj (named.1.symm.trans atTarget)
  subst matched
  have sameIndex := (Prod.mk.inj (Result.ok_injective (path.owner.symm.trans owner))).2
  have sameDecl : k.decl = entries.val.get i := by
    have readDecl := path.source
    have indexVal : (EntryBijection.sourceIndex entries i).val = i.val := by
      simp [EntryBijection.sourceIndex]
    rw [sameIndex, indexVal, List.getElem?_eq_getElem i.isLt] at readDecl
    exact (Option.some.inj readDecl).symm
  exact ⟨i, label, resolved, k, sourceName, named, both, path, sameIndex, sameDecl⟩

end CheckedPaths
