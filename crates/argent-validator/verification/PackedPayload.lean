import PackedPayloadSpec
import PackedField
import ReaderProof

open Aeneas Aeneas.Std Validator ReaderProof Lean.Order PackedField

namespace PackedPayload

private theorem byteClone (v : alloc.vec.Vec U8) :
    (core.clone.CloneallocvecVec core.clone.CloneU8).clone v = .ok v := by
  obtain ⟨copy, run, h⟩ := specReturn
    (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 v.slice (fun _ _ => rfl))
  exact run.trans (congrArg Result.ok (by cases v; cases copy; simp_all))

private theorem extendedPath {path : Slice (alloc.vec.Vec U8)} {label : Slice U8}
    {copy out : alloc.vec.Vec (alloc.vec.Vec U8)} {segment : alloc.vec.Vec U8}
    (copied : alloc.slice.Slice.to_vec (core.clone.CloneallocvecVec core.clone.CloneU8) path = .ok copy)
    (named : alloc.slice.Slice.to_vec core.clone.CloneU8 label = .ok segment)
    (pushed : copy.push segment = .ok out) :
    out.deref.val.map alloc.vec.Vec.val = path.val.map alloc.vec.Vec.val ++ [label.val] := by
  obtain ⟨_, run, rfl⟩ := specReturn
    (alloc.slice.Slice.to_vec_spec (core.clone.CloneallocvecVec core.clone.CloneU8) path
      (fun v _ => byteClone v))
  cases Result.ok_injective (run.symm.trans copied)
  obtain ⟨_, run, rfl⟩ := specReturn (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 label (fun _ _ => rfl))
  cases Result.ok_injective (run.symm.trans named)
  unfold alloc.vec.Vec.push at pushed
  dsimp only at pushed
  split at pushed
  · obtain rfl := Result.ok_injective pushed
    simp [alloc.vec.Vec.deref, alloc.vec.Vec.val, alloc.vec.Vec.from, List.concat_eq_append]
  · simp at pushed

private theorem previous {n last : Usize} (run : (n - 1#usize : Result Usize) = .ok last) :
    last.val + 1 = n.val := by
  have h := UScalar.sub_equiv n 1#usize
  rw [run] at h
  exact h.2.1.symm

section
unseal Result

private theorem trueAdmissible (P : Prop) :
    admissible (fun m : Result Bool => m = .ok true → P) := by
  intro chain ordered each returned
  exact each _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem ordered returned) rfl

end

private theorem acceptsThree {X Y Z : Type*} (post : X → Y → Z → Prop) :
    admissible (fun f : X → Y → Z → Result Bool =>
      ∀ x y z, f x y z = .ok true → post x y z) :=
  admissible_pi_apply _ fun _ => admissible_pi_apply _ fun _ =>
    admissible_pi_apply _ fun _ => trueAdmissible _

private theorem acceptsFour {W X Y Z : Type*} (post : W → X → Y → Z → Prop) :
    admissible (fun f : W → X → Y → Z → Result Bool =>
      ∀ w x y z, f w x y z = .ok true → post w x y z) :=
  admissible_pi_apply _ fun w => acceptsThree (post w)

variable {A S E D State : Type*} {sil : ast.Sil A S E}
  {layout : check.helpers.DigestLayout D State} {a : A} {d : D}

/-- Success of the production checker yields a finite packing derivation,
including every nested expansion and every position in each layout. -/
theorem digestPayloadSound {state : State} {e : E} {path : Slice (alloc.vec.Vec U8)}
    (run : check.helpers.digest_payload sil layout a d state e path = .ok true) :
    Hash sil layout a d state (path.val.map alloc.vec.Vec.val) e := by
  let part := fun (st : State) (i : Usize) (x : E) (p : Slice (alloc.vec.Vec U8)) =>
    Part sil layout a d st (p.val.map alloc.vec.Vec.val) i x
  let hash := fun (st : State) (x : E) (p : Slice (alloc.vec.Vec U8)) =>
    Hash sil layout a d st (p.val.map alloc.vec.Vec.val) x
  let parts := fun (st : State) (last : Usize) (x : E) (p : Slice (alloc.vec.Vec U8)) =>
    Parts sil layout a d st (p.val.map alloc.vec.Vec.val) (last.val + 1) x
  have sound : ∀ st x p, check.helpers.digest_payload sil layout a d st x p = .ok true →
      hash st x p := by
    apply check.helpers.digest_payload.fixpoint_induct sil layout a d
      (fun f => ∀ st i x p, f st i x p = .ok true → part st i x p)
      (fun f => ∀ st x p, f st x p = .ok true → hash st x p)
      (fun f => ∀ st i x p, f st i x p = .ok true → parts st i x p)
    · exact acceptsFour part
    · exact acceptsThree hash
    · exact acceptsFour parts
    · intro f nested st i x p h
      obtain ⟨_ | field, fieldRead, h⟩ := bindOk h
      · simp at h
      obtain ⟨_ | value, encoded, h⟩ := bindOk h
      · simp at h
      obtain ⟨_ | expansion, expanded, h⟩ := bindOk h
      · simp at h
      cases expansion with
      | none =>
        obtain ⟨view, read, h⟩ := bindOk h
        cases view <;> try (solve | simp at h)
        case Field source label =>
          cases virtual : field.virtual_slot <;> simp [virtual] at h
          obtain ⟨test, compared, projected⟩ := bindOk h
          cases test
          · simp at projected
          obtain rfl := byteEq label field.name compared
          exact .direct fieldRead (unpackCastSound encoded) expanded
            virtual read (projectionSound projected)
      | some child =>
        obtain ⟨copy, copied, h⟩ := bindOk h
        obtain ⟨segment, named, h⟩ := bindOk h
        obtain ⟨out, pushed, h⟩ := bindOk h
        refine Part.expanded fieldRead (unpackCastSound encoded) expanded ?_
        rw [← extendedPath copied named pushed]
        exact nested child value out.deref h
    · intro f packed st x p h
      simp only [lift, bind_ok] at h
      obtain ⟨_ | cast, hashed, h⟩ := bindOk h
      · simp at h
      obtain ⟨_ | bytes, converted, h⟩ := bindOk h
      · simp at h
      obtain ⟨_ | count, size, h⟩ := bindOk h
      · simp at h
      refine Hash.hash size (unarySound rfl hashed) (unarySound rfl converted) ?_
      by_cases zero : count = 0#usize
      · subst count
        simp only [↓reduceIte] at h
        obtain ⟨view, read, h⟩ := bindOk h
        cases view <;> try (solve | simp at h)
        case Array ty values =>
          cases ty <;> try (solve | simp at h)
          case FixedBytes width =>
            dsimp only at h
            split at h
            · rename_i empty
              have zero : width = 0#usize := UScalar.eq_of_val_eq empty
              subst width
              exact .empty read (by simpa [core.slice.Slice.is_empty] using h)
            · simp at h
      · simp only [zero, ↓reduceIte] at h
        obtain ⟨last, sub, h⟩ := bindOk h
        rw [← previous sub]
        exact packed st last bytes p h
    · intro f g field earlier st i x p h
      by_cases first : i = 0#usize
      · subst i
        simp only [↓reduceIte] at h
        exact Parts.one (field st 0#usize x p h)
      simp only [first, ↓reduceIte] at h
      obtain ⟨view, read, h⟩ := bindOk h
      cases view <;> try (solve | simp at h)
      case Binary op left right =>
        cases op <;> try (solve | simp at h)
        case Add =>
          obtain ⟨test, checked, h⟩ := bindOk h
          cases test
          · simp at h
          simp only [↓reduceIte] at h
          obtain ⟨last, sub, h⟩ := bindOk h
          have prior := previous sub
          refine Parts.snoc (i := i) (by omega) read ?_ (field st i right p checked)
          rw [← prior]
          exact earlier st last left p h
  exact sound state e path run

end PackedPayload
