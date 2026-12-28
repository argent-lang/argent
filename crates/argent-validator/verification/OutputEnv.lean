import OutputEnvSpec
import PreludeLet
import CurrentValue
import GroupOrder
import IndexMap
import Current

open Aeneas Aeneas.Std Validator Statements ControlRun
open check.current (Handle)
open check.transition (Location)
open FrameRun (State)
open TransitionsSpec (bytes)

namespace OutputEnv

private theorem sameName {stem suffix left right}
    (first : Current.Generated stem suffix left)
    (second : Current.Generated stem suffix right) : left = right := by
  have same := first.trans second.symm
  ext i
  simp [same]

private theorem less {α : Type} {xs : List α} {i : Nat} {x : α}
    (found : xs[i]? = some x) : i < xs.length :=
  (List.getElem?_eq_some_iff.mp found).elim fun bound _ => bound

theorem sound : Sound := by
  intro A S E Ty V T sil a d m dom w cur body start stop cursor count groups initial final
    views entry laws checked before scans matchesOrder available run rt site g handle loc scratch atDecl names
  obtain ⟨range, lo, hi, layout, _, ordered, tail⟩ :=
    Current.outputsSound sil a cur body start stop checked
  have ends : hi ≤ stop.val := by
    unfold Current.OutputTail at tail
    cases kind : cur.kind <;> simp [kind] at tail
    · split at tail <;> omega
    · omega
  obtain ⟨checkedGroups, _, positions, capacity⟩ := GroupOrder.sound (matchesOrder range layout)
  have atGroup := positions g (less atDecl)
  obtain ⟨pos, endPos, _, ltEnd, endsBy, actual, atActual, found⟩ :=
    ordered.cover (Nat.zero_le g) (less atDecl)
  cases Option.some.inj (atActual.symm.trans atDecl)
  have beforeCursor : pos < cursor := by omega
  have scan := scans handle (List.mem_of_getElem? atDecl)
  cases tag : handle.range <;> cases loc <;>
    simp only [Names, tag, Current.OutputMember] at names found
  case none.Single id =>
    obtain ⟨correctLabel, privateName⟩ := names
    obtain ⟨label, generated, _, singleton⟩ := found
    cases sameName correctLabel generated
    obtain ⟨_, _, binding⟩ := scan _ (by simpa [tag] using correctLabel)
    have decl : Current.Binding sil a body pos (bytes id) .Int _ := singleton
    obtain ⟨_, _, _, _, _, indexed, read, _, _, valid, eval, _, _, installed⟩ :=
      PreludeLet.sound views entry beforeCursor decl (PreludeLet.stable decl binding).2 run
    rw [← PreludeLet.later views beforeCursor decl binding site] at installed
    obtain ⟨k, i, ordinal, value, position⟩ :=
      CurrentValue.singleton laws singleton indexed read valid eval
    have distinct : g ≠ range := by
      intro same
      have hasBounds := layout.2 g handle atDecl
      simp [same, tag] at hasBounds
    have slot : groups[g]? = some [k] := by
      rw [atGroup]
      unfold CurrentValue.Position at position
      by_cases front : g < range
      · have le : ¬ g > range := by omega
        simp only [le, front, ↓reduceIte] at position ⊢
        rw [position]
      · have back : g > range := by omega
        simp only [back, front, distinct, ↓reduceIte] at position ⊢
        congr 2
        omega
    exact ⟨_, slot, privateName, i, by simp [IndexMap.indices, ordinal], value ▸ installed⟩
  case some.Range limits r =>
    obtain ⟨correctLabel, owner, offset, privateName⟩ := names
    obtain ⟨same, label, generated, _, bounds⟩ := found
    cases sameName correctLabel generated
    obtain ⟨_, _, binding⟩ := scan _ (by simpa [tag] using correctLabel)
    obtain ⟨_, _, _, _, _, indexed, read, _, _, valid, eval, _, _, installed⟩ :=
      PreludeLet.sound views entry beforeCursor bounds.1 (PreludeLet.stable bounds.1 binding).2 run
    rw [← PreludeLet.later views beforeCursor bounds.1 binding site] at installed
    have value := CurrentValue.bounds laws bounds indexed read valid eval
    subst range
    simp only [lt_self_iff_false, ↓reduceIte] at atGroup
    have mapped := IndexMap.member available checkedGroups atGroup
    refine ⟨_, atGroup, privateName, ?_, ?_⟩
    · rw [installed, value, mapped.size, List.length_range']
      have fits := capacity (less atDecl)
      congr 2
      omega
    · rw [owner]
      intro j i atIndex
      have inside := less atIndex
      rw [mapped.size, List.length_range'] at inside
      have atSlot : (List.range' g (count - (cur.outputs.val.length - 1)))[j]? = some (g + j) := by
        rw [List.getElem?_eq_getElem (by simpa using inside), List.getElem_range', Nat.one_mul]
      exact ⟨g + j, by omega, (mapped.atSlot atSlot).symm.trans atIndex⟩

end OutputEnv
