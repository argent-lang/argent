import SelectedEntriesSpec
import Selection
import EntryBijection

open Aeneas Aeneas.Std Validator

namespace SelectedEntries

theorem sound : Sound := by
  intro b readers accepted unique
  obtain ⟨app, appRead, selected⟩ := Selection.sound readers accepted
  refine ⟨app, appRead, ?_⟩
  intro i inside
  obtain ⟨id, label, contract, entries, families, expansions, actorRead, contractRead, entriesRead,
    header, familiesRead, expansionsRead, paired⟩ := selected i inside
  refine ⟨id, label, contract, entries, families, expansions, actorRead, contractRead, entriesRead,
    header, familiesRead, expansionsRead, ?_⟩
  refine EntryBijection.sound ?_ (unique appRead inside actorRead entriesRead) ?_
  · simpa only [readers.program] using header.2
  · intro j entryInside
    obtain ⟨decl, resolved, target, authored, entryName, funcs, position, sourceAt, resolvedAt,
      entryId, authoredAt, nameRead, funcsRead, targetAt, checks, joined⟩ := paired j entryInside
    exact ⟨decl, sourceAt, entryName, funcs, position, target, resolved, nameRead, funcsRead,
      targetAt, resolvedAt, entryId, j, decl, authored, sourceAt, resolvedAt, entryId, authoredAt,
      checks, joined⟩

end SelectedEntries
