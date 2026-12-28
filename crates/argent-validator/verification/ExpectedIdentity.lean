import ExpectedIdentitySpec
import ReaderProof

open Aeneas Aeneas.Std Aeneas.Std.WP Validator ReaderProof
open check.identity (Identity)

namespace ExpectedIdentity

private theorem appendBytes {base : alloc.vec.Vec U8} {suffix : Slice U8}
    {out : alloc.vec.Vec U8}
    (read : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 base suffix = .ok out) :
    out.val = base.val ++ suffix.val := by
  unfold alloc.vec.Vec.extend_from_slice at read
  split at read
  · obtain ⟨copy, cloned, result⟩ := bindOk read
    obtain ⟨_, returned, same, _⟩ := specReturn
      (List.clone_spec (clone := core.clone.CloneU8.clone) (l := suffix.val) (fun _ _ => rfl))
    have bytes : copy.val = suffix.val :=
      (congrArg Subtype.val (Result.ok_injective (cloned.symm.trans returned))).trans same
    cases Result.ok_injective result
    simp [alloc.vec.Vec.from_val, bytes]
  · simp at read

private theorem generatedName {stem : alloc.vec.Vec U8} {suffix : Slice U8}
    {label : alloc.vec.Vec U8} {spelling : String}
    (bytes : suffix.val = Current.bytes spelling)
    (generated : ast.generated stem.deref suffix = .ok label) :
    Current.Generated stem spelling label.deref := by
  simp only [ast.generated, lift, bind_ok] at generated
  obtain ⟨prefixBytes, copied, generated⟩ := bindOk generated
  obtain ⟨_, returned, same⟩ := specReturn (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 _ (fun _ _ => rfl))
  have prefixValue : prefixBytes.val = Current.bytes "gen__" := by
    rw [Result.ok_injective (copied.symm.trans returned)]
    exact congrArg Slice.val same.symm
  obtain ⟨base, appended, generated⟩ := bindOk generated
  have value : label.val = Current.bytes "gen__" ++ stem.val ++ Current.bytes spelling := by
    rw [appendBytes generated, appendBytes appended, prefixValue, bytes]
    simp only [alloc.vec.Vec.deref, Slice.from_val]
  simpa [Current.Generated, alloc.vec.Vec.deref, Slice.from_val] using value

theorem sound : Sound := by
  intro M Id Err Decl Entry view model entry ordinal identity faithful accepted
  unfold Identity.expected at accepted
  obtain ⟨⟨owner, index⟩, atEntry, accepted⟩ := bindOk accepted
  obtain ⟨target, atTarget, accepted⟩ := bindOk accepted
  cases target with
  | none => simp at accepted
  | some target =>
    obtain ⟨actorName, atName, accepted⟩ := bindOk accepted
    cases actorName with
    | none => simp at accepted
    | some actorName =>
      obtain ⟨layout, atLayout, accepted⟩ := bindOk accepted
      cases layout with
      | Err _ => simp at accepted
      | Ok fields =>
        dsimp only at accepted
        refine ⟨owner, index, target, actorName, fields, atEntry, atTarget, atName, atLayout, ?_⟩
        have other (compared : view.corecmpOrdInst.eqInst.partialEqInst.eq target owner = .ok false) :
            target ≠ owner := fun same => Bool.false_ne_true ((faithful compared).mpr same)
        by_cases empty : fields = 0#usize
        · rw [ite_eq_left empty] at accepted
          obtain ⟨same, compared, accepted⟩ := bindOk accepted
          cases same with
          | false =>
            simp only [Bool.false_eq_true, ite_false, lift, bind_ok] at accepted
            obtain ⟨stem, builtStem, accepted⟩ := bindOk accepted
            obtain ⟨label, builtAlias, accepted⟩ := bindOk accepted
            cases Option.some.inj (Result.ok_injective accepted)
            exact ⟨other compared, empty, stem, builtStem, generatedName rfl builtAlias⟩
          | true =>
            cases Option.some.inj (Result.ok_injective accepted)
            exact ⟨(faithful compared).mp rfl, empty⟩
        · rw [ite_eq_right empty] at accepted
          obtain ⟨same, compared, accepted⟩ := bindOk accepted
          cases same with
          | false =>
            simp only [Bool.false_eq_true, ite_false] at accepted
            obtain ⟨stem, builtStem, accepted⟩ := bindOk accepted
            cases Option.some.inj (Result.ok_injective accepted)
            exact ⟨empty, builtStem, .inl (other compared)⟩
          | true =>
            simp only [ite_true] at accepted
            obtain ⟨app, appRead, accepted⟩ := bindOk accepted
            have self := (faithful compared).mp rfl
            by_cases alone : app.actor_count = 1#usize
            · rw [ite_eq_left alone] at accepted
              cases Option.some.inj (Result.ok_injective accepted)
              exact ⟨self, empty, app, appRead, alone⟩
            · rw [ite_eq_right alone] at accepted
              obtain ⟨stem, builtStem, accepted⟩ := bindOk accepted
              cases Option.some.inj (Result.ok_injective accepted)
              exact ⟨empty, builtStem, .inr ⟨app, self, appRead, alone⟩⟩

end ExpectedIdentity
