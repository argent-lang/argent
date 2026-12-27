import Frames
import FrameSpan

open Aeneas Aeneas.Std Aeneas.Std.WP Validator.check.frames

namespace ReaderFrames

variable {R : Type} (reader : FrameReader R) (data : R)
variable (count : Usize) (raw : Usize → Option CompiledFrame)

private theorem readLoop
    (lookup : ∀ i : Usize, i.val < count.val → reader.compiled_frame data i = .ok (raw i))
    (i : Usize) (acc : alloc.vec.Vec Validator.frames.Frame)
    (size : acc.val.length = i.val) (bounds : i.val ≤ count.val)
    (projected : Projects raw acc.val) (n : Nat) (remaining : count.val - i.val = n) :
    read_frames_loop reader data acc count i ⦃ result => match result with
      | .Ok frames => frames.val.length = count.val ∧ Projects raw frames.val
      | .Err error => ReadFailure count raw error ⦄ := by
  induction n generalizing i acc with
  | zero =>
    have done : ¬ i < count := by
      change ¬ i.val < count.val
      omega
    rw [read_frames_loop.eq_1, ite_eq_right done, spec_ok]
    exact ⟨by omega, projected⟩
  | succ n ih =>
    have lt : i.val < count.val := by omega
    rw [read_frames_loop.eq_1, ite_eq_left (show i < count from lt), lookup i lt, bind_ok]
    cases h : raw i with
    | none =>
      rw [spec_ok]
      exact ⟨lt, h⟩
    | some cf =>
      apply spec_bind (FrameSpan.checkedSpanEnd cf.bytecode.len cf.offset cf.len)
      intro stop valid
      cases stop with
      | none =>
        rw [spec_ok]
        exact ⟨lt, cf, h, rfl, rfl, rfl, valid⟩
      | some stop =>
        have max : count.val ≤ Usize.max := by scalar_tac
        let frame : Validator.frames.Frame := ⟨cf.bytecode, cf.offset, stop⟩
        apply spec_bind (alloc.vec.Vec.push_spec acc frame (by omega))
        intro next hNext
        have room : i.val + (1#usize).val ≤ Usize.max := by simp; omega
        apply spec_bind (Usize.add_spec room)
        intro j hj
        simp at hj
        have nextSize : next.val.length = j.val := by simp [hNext, size, hj]
        apply ih j next nextSize (by omega) _ (by omega)
        intro k hk
        rw [hNext, List.length_append] at hk
        simp only [List.length_singleton] at hk
        by_cases old : k.val < acc.val.length
        · obtain ⟨compiled, seen, read, atIndex, repr⟩ := projected k old
          exact ⟨compiled, seen, read, by simpa [hNext, List.getElem?_append_left old] using atIndex, repr⟩
        · have sameIndex : k.val = i.val := by omega
          have same : k = i := by scalar_tac
          subst k
          exact ⟨cf, frame, h, by simp [hNext, ← size], rfl, rfl, valid.1, valid.2.1⟩

private theorem readAll
    (counted : reader.actor_count data = .ok count)
    (lookup : ∀ i : Usize, i.val < count.val → reader.compiled_frame data i = .ok (raw i)) :
    read_frames reader data ⦃ result => match result with
      | .Ok frames => frames.val.length = count.val ∧ Projects raw frames.val
      | .Err error => ReadFailure count raw error ⦄ := by
  rw [read_frames, counted, bind_ok]
  apply readLoop reader data count raw lookup 0#usize _ (by rfl) (Nat.zero_le _) _ _ rfl
  intro i hi
  change i.val < 0 at hi
  omega

private theorem frameLengths (frame : Validator.frames.Frame)
    (start : frame.state_start.val ≤ frame.state_end.val)
    (stop : frame.state_end.val ≤ frame.bytecode.val.length) :
    core.convert.IntoFrom.into TemplateFrameLengths.Insts.CoreConvertFromShared0Frame frame
      ⦃ lengths => LengthsOf frame lengths ⦄ := by
  unfold core.convert.IntoFrom.into
  change TemplateFrameLengths.Insts.CoreConvertFromShared0Frame.from frame ⦃ lengths =>
    LengthsOf frame lengths ⦄
  unfold TemplateFrameLengths.Insts.CoreConvertFromShared0Frame.from
  apply spec_bind (Usize.sub_spec start)
  intro state hState
  apply spec_bind (Usize.sub_spec (show frame.state_end.val ≤ frame.bytecode.len.val from stop))
  intro suffix hSuffix
  rw [spec_ok]
  exact ⟨rfl, hState.1, hSuffix.1, rfl⟩

private theorem validAt (vec : alloc.vec.Vec Validator.frames.Frame)
    (projected : Projects raw vec.val) (i : Usize) (hi : i.val < vec.val.length) :
    vec.val[i.val].state_start.val ≤ vec.val[i.val].state_end.val ∧
      vec.val[i.val].state_end.val ≤ vec.val[i.val].bytecode.val.length := by
  obtain ⟨cf, frame, _, atIndex, bytes, start, stop, bound⟩ := projected i hi
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at atIndex
  rw [atIndex, bytes, start]
  exact ⟨by omega, bound⟩

/-- The reader must report the complete actor count and the raw contract at
each in-bounds position. Under that contract, the production check returns
normally, using the same uniqueness criterion as `Frames.app`. -/
theorem sound
    (counted : reader.actor_count data = .ok count)
    (lookup : ∀ i : Usize, i.val < count.val → reader.compiled_frame data i = .ok (raw i)) :
    verify reader data ⦃ result => Outcome count raw result ⦄ := by
  unfold verify
  apply spec_bind (readAll reader data count raw counted lookup)
  intro result read
  cases result with
  | Err error =>
    rw [spec_ok]
    cases error
    case MissingContract | InvalidStateSpan => exact read
    case Ambiguous => exact False.elim read
  | Ok vec =>
    obtain ⟨size, projected⟩ := read
    apply spec_bind (Frames.app (alloc.vec.Vec.deref vec))
    intro conflict scanned
    cases conflict with
    | none =>
      rw [spec_ok]
      refine ⟨alloc.vec.Vec.deref vec, ?_, ?_, scanned⟩
      · simpa [alloc.vec.Vec.deref] using size
      · simpa [alloc.vec.Vec.deref] using projected
    | some pair =>
      obtain ⟨i, j⟩ := pair
      have hj : j.val < vec.val.length := by
        simpa [alloc.vec.Vec.deref] using scanned.2
      have hi : i.val < vec.val.length := Nat.lt_trans scanned.1 hj
      simp only [alloc.vec.Vec.index_slice_index]
      apply spec_bind (alloc.vec.Vec.index_usize_spec vec i hi)
      intro a ha
      subst a
      obtain ⟨startI, endI⟩ := validAt raw vec projected i hi
      apply spec_bind (frameLengths _ startI endI)
      intro first hFirst
      apply spec_bind (alloc.vec.Vec.index_usize_spec vec j hj)
      intro b hb
      subst b
      obtain ⟨startJ, endJ⟩ := validAt raw vec projected j hj
      apply spec_bind (frameLengths _ startJ endJ)
      intro second hSecond
      rw [spec_ok]
      refine ⟨alloc.vec.Vec.deref vec, ?_, ?_, scanned.1, size ▸ hj,
        vec.val[i.val], vec.val[j.val], ?_, ?_, hFirst, hSecond⟩
      · simpa [alloc.vec.Vec.deref] using size
      · simpa [alloc.vec.Vec.deref] using projected
      · simp [alloc.vec.Vec.deref, hi]
      · simp [alloc.vec.Vec.deref, hj]

end ReaderFrames
