import OutputScansSpec
import Current
import ScanSlots

open Aeneas Aeneas.Std Validator ReaderProof
open check.current (Handle)

namespace OutputScans

private theorem binding {A S E : Type} {sil : ast.Sil A S E} {a : A}
    {body : Slice S} {stem : alloc.vec.Vec U8} {suffix : String} {left right : Slice U8}
    (first : Current.Generated stem suffix left)
    (second : Current.Generated stem suffix right)
    (read : ∃ pos init, ast.binding sil a body left .Int = .ok (some (pos, init))) :
    ∃ pos init, ast.binding sil a body right .Int = .ok (some (pos, init)) := by
  have same : left = right := by
    ext i
    simp [first.trans second.symm]
  exact same ▸ read

private theorem singleton {A Entry Input Output Auth Route S E : Type}
    {api : ast.Source A Entry Input Output Auth Route S E} {a : A}
    {body : Slice S} {handles : Slice Output} {decls : List Handle}
    {i j : Nat} {decl : Handle} {label : Slice U8} {fromEnd : Bool} {slot : outputs.Slot}
    (names : Names api a handles decls)
    (atDecl : decls[i]? = some decl)
    (found : ScanSlots.Read (ScanSlots.outputReader api) { a, body, handles }
      handles.len fromEnd j slot)
    (position : (if fromEnd then handles.len.val - 1 - j else j) = i)
    (generated : Current.Generated decl.name "_output_idx" label) :
    ∃ pos init, ast.binding api.SilInst a body label .Int = .ok (some (pos, init)) := by
  obtain ⟨index, indexed, hit⟩ := found
  obtain ⟨node, stem, suffix, kind, localName, pos, init, atNode, output, ascii, built, read, _⟩ :=
    ScanSlots.outputBinding hit
  rw [indexed, position] at atNode
  have agrees := names.2 i decl node atDecl atNode stem kind output
  exact binding (Current.generatedShape ascii built agrees) generated ⟨pos, init, read⟩

theorem fixed : Fixed := by
  intro A Entry Input Output Auth Route S E api a entry body handles decls slots
    emitted accepted names layout decl member label generated
  obtain ⟨i, atDecl⟩ := List.mem_iff_getElem?.mp member
  have inside := (List.getElem?_eq_some_iff.mp atDecl).1
  have single := layout.2 i decl atDecl
  simp only [ite_eq_right (Nat.ne_of_lt inside), id_eq] at single
  simp only [single, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at generated
  unfold check.outputs.slots at accepted
  simp only [emitted, bind_ok] at accepted
  obtain ⟨readSlots, collected, accepted⟩ := bindOk accepted
  split at accepted
  · simp at accepted
  · rename_i same
    have equal := bne_eq_false_iff_eq.mp (Bool.eq_false_of_not_eq_true same)
    have full : readSlots.val.length = handles.len.val := congrArg UScalar.val equal
    have reads : i < handles.len.val := by simpa [names.1] using inside
    obtain ⟨_, _, read⟩ := ScanSlots.sound full collected i reads
    exact singleton names atDecl read rfl generated

theorem mixed : Mixed := by
  intro A Entry Input Output Auth Route S E api a body handles decls range
    accepted names layout count decl member label generated
  obtain ⟨i, atDecl⟩ := List.mem_iff_getElem?.mp member
  have inside := (List.getElem?_eq_some_iff.mp atDecl).1
  by_cases atRange : i = range.val
  · subst i
    have rangeDecl := layout.2 range.val decl atDecl
    rw [ite_eq_left rfl] at rangeDecl
    obtain ⟨limits, tag, _, _⟩ := rangeDecl
    change decl.range = some limits at tag
    obtain ⟨label', pos, init, built, read⟩ := count decl atDecl
    exact binding built (by simpa [tag] using generated) ⟨pos, init, read⟩
  have tag : decl.range = none := by simpa [atRange] using layout.2 i decl atDecl
  have built : Current.Generated decl.name "_output_idx" label := by
    simpa [tag] using generated
  obtain ⟨after, front, back, size, frontRead, backRead, frontSize, backSize, _, _⟩ := accepted
  by_cases before : i < range.val
  · obtain ⟨_, _, read⟩ := ScanSlots.sound frontSize frontRead i before
    exact singleton names atDecl read rfl built
  · have withinHandles : i < handles.len.val := by simpa [names.1] using inside
    have withinBack : handles.len.val - 1 - i < after.val := by omega
    have backAt : handles.len.val - 1 - (handles.len.val - 1 - i) = i := by omega
    obtain ⟨_, _, read⟩ := ScanSlots.sound backSize backRead _ withinBack
    exact singleton names atDecl read backAt built

end OutputScans
