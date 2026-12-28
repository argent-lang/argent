import DynamicExitSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)

namespace DynamicExit

private theorem resolve {b : Build} {t : Invoked.Target b} {entries resolved k}
    (unique : SelectedEntries.SourceNamesUnique b)
    (selected : Invoked.Selected t) (matched : Invoked.Origin t entries resolved k)
    (dynamic : Declares t) :
    b.api.SourceInst.kind b.reader k.decl = .ok .Leader ∧
      ∃ handle, b.api.SourceInst.emits b.reader k.decl = .ok (.Dynamic handle) := by
  obtain ⟨_, _, _, app, bound, actor, _⟩ := selected
  obtain ⟨other, decl, label, handle, declarations, member, called, named, kind, emits⟩ := dynamic
  simp only [matched.declarations, Result.ok.injEq, core.result.Result.Ok.injEq] at declarations
  subst other
  obtain ⟨_, source, fn⟩ := matched.names
  cases Result.ok_injective (fn.symm.trans called)
  obtain ⟨i, first⟩ := List.mem_iff_get.mp (List.mem_of_getElem? matched.checked.source)
  obtain ⟨j, second⟩ := List.mem_iff_get.mp member
  rw [← first] at source
  rw [← second] at named
  have same := unique app bound actor matched.declarations source named
  have eq : k.decl = decl := first.symm.trans (same ▸ second)
  rw [eq]
  exact ⟨kind, handle, emits⟩

theorem sound : Sound := by
  intro b h p seen tx runs unique selected checked
  constructor
  · rintro ⟨i, coin, input, spent, read, dynamic⟩
    obtain ⟨e, entries, resolved, k, matched⟩ := checked spent
    cases Option.some.inj (read.symm.trans matched.selected)
    obtain ⟨kind, _, emits⟩ := resolve unique (selected spent read) matched.origin dynamic
    refine ⟨i, coin, _, entries, resolved, k, spent, matched, ?_⟩
    rcases matched.exit with handoff | ⟨_, casesOfExit⟩
    · exact handoff
    · simp [kind, emits] at casesOfExit
  · rintro ⟨i, coin, e, entries, resolved, k, spent, matched, leader, handle, _, _, emits, _⟩
    obtain ⟨label, source, fn⟩ := matched.origin.names
    exact ⟨i, coin, e, spent, matched.selected, entries, k.decl, label, handle,
      matched.origin.declarations, List.mem_of_getElem? matched.origin.checked.source,
      fn, source, leader, emits⟩

end DynamicExit
