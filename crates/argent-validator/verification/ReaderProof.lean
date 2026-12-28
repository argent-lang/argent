import Validator

/-!
Small proof steps shared by the AST readers. Inverting a successful bind
gives the value returned by the first operation and shows that the following
operation succeeded on that same value. The other helpers turn successful
operations on extracted Rust slices into facts about their contents.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP
namespace ReaderProof

theorem bindOk {m : Result α} {f : α → Result β} {y : β}
    (h : Aeneas.Std.bind m f = .ok y) : ∃ x, m = .ok x ∧ f x = .ok y := by
  cases m <;> simp_all

theorem specReturn {m : Result α} {p : α → Prop} (h : m ⦃ x => p x ⦄) :
    ∃ x, m = .ok x ∧ p x := by
  cases m <;> simp_all

theorem byteEq (left right : Slice U8)
    (h : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 left right = .ok true) :
    left = right := by
  have spec := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 left right
    (fun _ _ => by simp [spec_ok])
  rw [h] at spec
  exact ((spec_ok _).mp spec).mp rfl

theorem sliceIndex {α : Type*} {s : Slice α} {i : Usize} {x : α}
    (read : Slice.index_usize s i = .ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at read
  change (match s.val[i.val]? with
    | none => Result.fail .arrayOutOfBounds
    | some value => Result.ok value) = .ok x at read
  split at read <;> simp_all

end ReaderProof
