import Validator

open Aeneas Aeneas.Std Aeneas.Std.WP Validator.check.frames

namespace FrameSpan

/-- Checking raw span fields always returns normally. A rejected span exceeds
the supplied bytecode length. An accepted span ends at the mathematical sum
of its offset and length, within both the bytecode and the machine range. -/
theorem checkedSpanEnd (bytecodeLen offset len : Usize) :
    checked_span_end bytecodeLen offset len ⦃ result => match result with
      | none => bytecodeLen.val < offset.val + len.val
      | some stop => stop.val = offset.val + len.val ∧
          stop.val ≤ bytecodeLen.val ∧ offset.val + len.val ≤ Usize.max ⦄ := by
  unfold checked_span_end
  split
  · rename_i outside
    have h : bytecodeLen.val < offset.val := outside
    rw [spec_ok]
    omega
  · rename_i inside
    have h : offset.val ≤ bytecodeLen.val := Nat.le_of_not_gt inside
    apply spec_bind (Usize.sub_spec h)
    intro available hAvailable
    split
    · rename_i tooLong
      have hLength : available.val < len.val := tooLong
      rw [spec_ok]
      omega
    · rename_i fits
      have hLength : len.val ≤ available.val := Nat.le_of_not_gt fits
      have withinBytecode : offset.val + len.val ≤ bytecodeLen.val := by omega
      have bytecodeBound : bytecodeLen.val ≤ Usize.max := by scalar_tac
      have noOverflow : offset.val + len.val ≤ Usize.max := by omega
      apply spec_bind (Usize.add_spec noOverflow)
      intro stop hStop
      rw [spec_ok]
      exact ⟨hStop, hStop ▸ withinBytecode, noOverflow⟩

/-- The validator passes the length of the slice supplied by the reader.
The offset and length may be any raw machine values. -/
theorem acceptedSpan (bytecode : Slice U8) (offset len : Usize) :
    checked_span_end bytecode.len offset len ⦃ result => ∀ stop,
      result = some stop → offset.val ≤ stop.val ∧
        stop.val = offset.val + len.val ∧ stop.val ≤ bytecode.val.length ⦄ := by
  apply spec_mono (checkedSpanEnd bytecode.len offset len)
  intro result validity stop accepted
  subst result
  obtain ⟨hStop, hBound, _⟩ := validity
  exact ⟨by omega, hStop, hBound⟩

end FrameSpan
