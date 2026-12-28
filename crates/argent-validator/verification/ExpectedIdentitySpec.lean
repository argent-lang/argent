import CurrentSpec

open Aeneas Aeneas.Std Validator
open check.identity (Identity)

namespace ExpectedIdentity

variable {M Id Err Decl Entry : Type} (view : check.Model M Id Err Decl Entry)

/-- A successful comparison reports equality of the actual declaration IDs. -/
def IdEquality : Prop :=
  ∀ {left right same},
    view.corecmpOrdInst.eqInst.partialEqInst.eq left right = .ok same →
    (same = true ↔ left = right)

/-- The storage layout and the actor selected by the entry's consume determine
the guard form. A fixed script carries its full generated name. A template
guard carries the stem used to generate its template and length names. -/
def Shape (model : M) (owner target : Id) (actorName : Slice U8) (fields : Usize) : Identity → Prop
  | .FixedSelf => target = owner ∧ fields = 0#usize
  | .Fixed label => target ≠ owner ∧ fields = 0#usize ∧
    ∃ stem, check.fixed_stem view model actorName = .ok stem ∧
      Current.Generated stem "_fixed_spk" label.deref
  | .Singleton => target = owner ∧ fields ≠ 0#usize ∧
    ∃ app, view.app model = .ok app ∧ app.actor_count = 1#usize
  | .Template stem => fields ≠ 0#usize ∧ view.actor_suffix model actorName = .ok stem ∧
    (target ≠ owner ∨ ∃ app, target = owner ∧
      view.app model = .ok app ∧ app.actor_count ≠ 1#usize)

/-- The identity used by the retained input guard belongs to this entry's
selected consume, using its original owner and entry index. -/
def Sound : Prop :=
  ∀ {M Id Err Decl Entry : Type} {view : check.Model M Id Err Decl Entry}
    {model entry ordinal identity},
    IdEquality view →
    Identity.expected view model entry ordinal = .ok (some identity) →
    ∃ owner index target actorName fields,
      view.entry_id model entry = .ok (owner, index) ∧
      view.consume_target model owner index ordinal = .ok (some target) ∧
      view.actor_name model target = .ok (some actorName) ∧
      view.physical_fields model target = .ok (.Ok fields) ∧
      Shape view model owner target actorName fields identity

end ExpectedIdentity
