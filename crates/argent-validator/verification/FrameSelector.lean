import FrameSelectorSpec

open Aeneas Aeneas.Std Validator

namespace FrameSelector

private theorem leading {x y l r : List U8} (eq : x ++ l = y ++ r)
    (width : x.length = y.length) : x = y := by
  have cut := congrArg (List.take x.length) eq
  rw [List.take_left, width, List.take_left] at cut
  exact cut

theorem sound : Sound := by
  rintro V wire caller server script bus args result
    ⟨op, left, lhs, _, _, size⟩ ⟨other, right, rhs, _, _, width⟩
    ⟨offset, data, _, read, _⟩ ⟨_, ⟨tail, frame⟩, _, rest, selected⟩
  simp only [Array.val_to_slice] at selected
  have both : caller.push_header.val ++ (caller.method_id.val ++
      (data ++ script.drop (caller.push_header.val.length + offset.val))) =
      server.push_header.val ++ (server.method_id.val ++ (rest ++ tail)) := by
    have cut := List.take_append_drop (caller.push_header.val.length + offset.val) script
    rw [read] at cut
    rw [selected] at frame
    simpa only [List.append_assoc] using cut.trans frame
  have same : op = other := by
    have first := both
    rw [lhs, rhs, List.cons_append, List.cons_append] at first
    exact (List.cons.inj first).1
  subst other
  have header := leading both (by rw [lhs, rhs, List.length_cons, List.length_cons, size, width])
  rw [header] at both
  exact ⟨header, leading (List.append_cancel_left both) (by rw [Array.length_eq, Array.length_eq])⟩

end FrameSelector
