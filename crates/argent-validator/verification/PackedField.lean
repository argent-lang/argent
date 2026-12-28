import PackedFieldSpec
import ReaderProof

open Aeneas Aeneas.Std Aeneas.Std.WP Validator ReaderBind ReaderProof

namespace PackedField

variable {A S E : Type*} {sil : ast.Sil A S E} {a : A}

theorem sameBytes {left right : Slice U8}
    (run : check.helpers.same_bytes left right = .ok true) : left = right :=
  byteEq left right run

theorem unarySound {e arg : E} {bytes : Slice U8} {callee : String}
    (ascii : bytes.val = opcode callee)
    (run : ast.unary sil a e bytes = .ok (some arg)) : UnaryCall sil a e callee arg := by
  unfold ast.unary at run
  obtain ⟨view, read, run⟩ := bindOk run
  cases view <;> try solve | simp at run
  case Call actual args =>
    obtain ⟨same, compared, run⟩ := bindOk run
    cases same <;> simp only [Bool.false_eq_true, ite_false, ite_true, Result.ok.injEq, reduceCtorEq] at run
    split at run
    · have len : args.val.length = 1 := by scalar_tac
      obtain ⟨returned, indexed, result⟩ := bindOk run
      obtain rfl := Option.some.inj (Result.ok_injective result)
      have first : args.val[0]? = some returned := sliceIndex indexed
      rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at first
      exact ⟨actual, args, read, by rw [byteEq actual bytes compared, ascii],
        (List.eq_getElem_of_length_eq_one args.val len).trans (by rw [first])⟩
    · simp at run

private theorem compareType (left right : Slice U8) :
    check.helpers.same_bytes left right = .ok (decide (left.val = right.val)) := by
  obtain ⟨b, returned, eq⟩ := specReturn
    (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 left right
      (fun _ _ => by simp [spec_ok]))
  have iff : left = right ↔ left.val = right.val :=
    ⟨congrArg Slice.val, Slice.ext _ _⟩
  unfold check.helpers.same_bytes
  cases b <;> simp_all

private theorem mergeTests {p q : Prop} [Decidable p] [Decidable q] (yes no : α) :
    (if p then yes else if q then yes else no) = if p ∨ q then yes else no := by
  by_cases hp : p <;> simp [hp]

/-- Recover exactly the cast or pair of casts prescribed by the storage type. -/
theorem unpackCastSound {e value : E} {field : check.helpers.StorageField}
    (run : check.helpers.unpack_cast sil a e field = .ok (some value)) :
    Encoding sil a field e value := by
  unfold check.helpers.unpack_cast at run
  unfold Encoding
  cases dim : field.dimension <;> simp only [dim] at run
  case Dynamic => simp at run
  case Fixed =>
    simp only [lift, bind_ok, compareType, decide_eq_true_eq] at run
    split at run
    · exact ⟨by assumption, unarySound rfl run⟩
    · simp at run
  case Scalar =>
    dsimp only
    simp only [lift, bind_ok, compareType, decide_eq_true_eq, mergeTests] at run
    split at run
    · rw [ite_eq_left (by assumption)]
      exact unarySound rfl run
    rw [ite_eq_right (by assumption)]
    split at run
    · rw [ite_eq_left (by assumption)]
      obtain ⟨inner, outer, run⟩ := bindOk run
      cases inner with
      | none => simp at run
      | some int => exact ⟨int, unarySound rfl outer, unarySound rfl run⟩
    rw [ite_eq_right (by assumption)]
    split at run
    · rw [ite_eq_left (by assumption)]
      obtain ⟨inner, outer, run⟩ := bindOk run
      cases inner with
      | none => simp at run
      | some int => exact ⟨int, unarySound rfl outer, unarySound rfl run⟩
    rw [ite_eq_right (by assumption)]
    split at run
    · refine ⟨?_, unarySound rfl run⟩
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
      assumption
    · simp at run

private theorem named {e : E} {label : Slice U8} (run : ast.named sil a e label = .ok true) :
    sil.expr a e = .ok (.Ident label) := by
  unfold ast.named at run
  obtain ⟨view, read, run⟩ := bindOk run
  cases view <;> try solve | simp at run
  case Ident actual =>
    obtain ⟨same, compared, run⟩ := bindOk run
    cases same
    · simp at run
    · exact (byteEq actual label compared) ▸ read

/-- At cursor i the remaining expression projects the first i components.
Even at cursor zero the loop must read the root identifier. -/
private theorem projectionPrefix {e : E} {path : Slice (alloc.vec.Vec U8)} {i : Usize}
    (run : check.helpers.projection_loop sil a e path i = .ok true) :
    Projection sil a ((path.val.take (max i.val 1)).map alloc.vec.Vec.val) e := by
  rw [check.helpers.projection_loop.eq_1] at run
  split at run
  · rename_i more
    change 1 < i.val at more
    obtain ⟨j, step, run⟩ := bindOk run
    have dec := UScalar.sub_equiv i 1#usize
    rw [step] at dec
    have sub : i.val = j.val + 1 := dec.2.1
    obtain ⟨view, read, run⟩ := bindOk run
    cases view <;> try solve | simp at run
    case Field source label =>
      obtain ⟨component, atJ, run⟩ := bindOk run
      obtain ⟨same, checked, run⟩ := bindOk run
      cases same <;> simp only [Bool.false_eq_true, ite_false, ite_true, Result.ok.injEq] at run
      have prior := projectionPrefix run
      rw [max_eq_left (by omega : 1 ≤ j.val)] at prior
      rw [sameBytes checked] at read
      rw [max_eq_left (by omega : 1 ≤ i.val), sub, List.take_add_one, sliceIndex atJ]
      simpa [alloc.vec.Vec.deref] using Projection.field prior read
  · rename_i last
    change ¬ 1 < i.val at last
    obtain ⟨root, atZero, run⟩ := bindOk run
    have first : path.val[0]? = some root := sliceIndex atZero
    rw [max_eq_right (by omega : i.val ≤ 1), List.take_add_one, first]
    simpa [alloc.vec.Vec.deref] using Projection.root (named run)
termination_by i.val
decreasing_by omega

theorem projectionSound {e : E} {path : Slice (alloc.vec.Vec U8)}
    (run : check.helpers.projection sil a e path = .ok true) :
    Projection sil a (path.val.map alloc.vec.Vec.val) e := by
  unfold check.helpers.projection at run
  simpa [List.take_of_length_le] using projectionPrefix run

end PackedField
