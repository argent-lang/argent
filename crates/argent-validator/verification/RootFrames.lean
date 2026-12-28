import RootFramesSpec
import ReaderFrames
import Lineage

open Aeneas Aeneas.Std Validator
open Validator.check.frames
open Lineage (Actor Plan)

namespace RootFrames

private theorem fits {p : Plan} {a : Actor} {cf : CompiledFrame} {f : frames.Frame}
    (matchAt : Matches p a cf) (span : ReaderFrames.Represents cf f)
    (s : Lineage.Bytes) (width : s.length = p.width a) :
    Frames.Fits f (bytes ((p.frame a).redeem s)) := by
  obtain ⟨code, start, stop, inside⟩ := span
  have size : (bytes s).length = cf.len.val := by
    simp [bytes, width, matchAt.width]
  have assembled : bytes ((p.frame a).redeem s) =
      cf.bytecode.val.take cf.offset.val ++ bytes s ++
        cf.bytecode.val.drop (cf.offset.val + cf.len.val) := by
    rw [← matchAt.pre, ← matchAt.post]
    simp [Lineage.Frame.redeem, bytes]
  have preLength : (cf.bytecode.val.take cf.offset.val).length = cf.offset.val := by
    rw [List.length_take, Nat.min_eq_left (by omega)]
  unfold Frames.Fits
  rw [assembled, code, start, stop]
  constructor
  · rw [List.length_append, List.length_append, preLength, size, List.length_drop]
    omega
  · intro j outside
    rcases outside with before | after
    · rw [List.getElem?_append_left (by rw [List.length_append, preLength]; omega),
        List.getElem?_append_left (by omega), List.getElem?_take_of_lt before]
    · rw [List.getElem?_append_right (by rw [List.length_append, preLength, size]; omega),
        List.getElem?_drop, List.length_append, preLength, size, Nat.add_sub_of_le after]

private theorem atSlot {p : Plan} {count : Usize} {raw : Usize → Option CompiledFrame}
    {slot : Actor → Usize} {fs : Slice frames.Frame} (localApp : Local p count raw slot)
    (length : fs.val.length = count.val) (proj : ReaderFrames.Projects raw fs.val)
    {a : Actor} (member : a ∈ p.actors) {s : Lineage.Bytes} (width : s.length = p.width a) :
    ∃ bound : (slot a).val < fs.val.length,
      Frames.Fits fs.val[(slot a).val] (bytes ((p.frame a).redeem s)) := by
  obtain ⟨valid, cf, actual, matched⟩ := localApp.lookup a member
  have lt : (slot a).val < fs.val.length := length.symm ▸ valid
  obtain ⟨_, f, found, indexed, span⟩ := proj (slot a) lt
  cases Option.some.inj (found.symm.trans actual)
  rw [List.getElem?_eq_getElem lt, Option.some.injEq] at indexed
  subst f
  exact ⟨lt, fits matched span s width⟩

theorem sound : Sound := by
  intro R reader data p count raw slot counted lookup localApp accepted
  have checked := ReaderFrames.sound reader data count raw counted lookup
  rw [accepted, WP.spec_ok] at checked
  obtain ⟨fs, size, proj, unique⟩ := checked
  suffices sep : Lineage.Unambiguous p from ⟨sep, sep.compatible⟩
  intro a inA b inB s t widthA widthB same
  obtain ⟨ia, fitsA⟩ := atSlot (fs := fs) localApp size proj inA widthA
  obtain ⟨ib, fitsB⟩ := atSlot (fs := fs) localApp size proj inB widthB
  rw [same] at fitsA
  rcases Nat.lt_trichotomy (slot a).val (slot b).val with lt | eq | gt
  · exact False.elim (unique _ _ ia ib lt _ fitsA fitsB)
  · exact localApp.distinct a inA b inB (UScalar.eq_of_val_eq eq)
  · exact False.elim (unique _ _ ib ia gt _ fitsB fitsA)

end RootFrames
