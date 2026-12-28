import StatementInfoSpec
import DeclareRun

open Aeneas Aeneas.Std Validator Statements
open Validator.check.values (Site Scope)

namespace StatementInfo

variable {S E Ty T : Type} {d : View S E Ty} {s t : S}
  {srcType : Site → Ty → T} {dstType : Ty → T} {count : Nat}

/-- A successful optional read determines both presence and payload. -/
private theorem optional {X Y Z : Type} {rel : X → Y → Prop} {left : X → Z → Prop}
    {right : Y → Z → Prop} {l : Result (Option X)} {r : Result (Option Y)} {out : Option Z}
    (checked : Optional rel l r) (read : Optional right r (.ok out))
    (map : ∀ x y z, rel x y → right y z → left x z) :
    Optional left l (.ok out) := by
  rcases checked with ⟨absent, rfl⟩ | ⟨x, y, found, rfl, paired⟩
  · rcases read with ⟨_, empty⟩ | ⟨_, _, bad, _⟩
    · exact .inl ⟨absent, empty⟩
    · cases Result.ok_injective bad
  · rcases read with ⟨bad, _⟩ | ⟨actual, z, returned, value, seen⟩
    · cases Result.ok_injective bad
    · cases Option.some.inj (Result.ok_injective returned)
      exact .inr ⟨x, z, found, value, map _ _ _ paired seen⟩

private theorem modifiers {labels : List Bytes}
    (checked : Modifiers d s t) (read : ModifierList d t labels) : ModifierList d s labels := by
  obtain ⟨stop, left, right, pairs⟩ := checked
  obtain ⟨limit, length, absent, items⟩ := read
  have equal : stop = limit := by
    apply UScalar.eq_of_val_eq
    rcases Nat.lt_trichotomy stop.val limit.val with lt | eq | gt
    · obtain ⟨_, _, someAt⟩ := items stop lt
      cases Result.ok_injective (right.symm.trans someAt)
    · exact eq
    · obtain ⟨_, _, someAt⟩ := pairs limit gt
      cases Result.ok_injective (absent.symm.trans someAt)
  subst limit
  refine ⟨stop, length, left, ?_⟩
  intro i bound
  obtain ⟨actual, atLabel, observed⟩ := items i bound
  obtain ⟨expected, first, second⟩ := pairs i bound
  cases Option.some.inj (Result.ok_injective (observed.symm.trans second))
  exact ⟨_, atLabel, first⟩

private theorem signature {fields : List (Bytes × Option T)}
    (types : ∀ {l site r}, d.type l site r → srcType site l = dstType r)
    (checked : DeclareRun.Metadata d s t 0 count)
    (read : Signature d (fun _ => dstType) t count fields) :
    Signature d srcType s count fields := by
  refine ⟨read.1, ?_⟩
  intro i bound
  obtain ⟨index, binder, ty, rfl, observed, entry, annotation⟩ := read.2 i bound
  obtain ⟨l, r, lhs, rhs, label, paired⟩ := checked.2 index (Nat.zero_le _) bound
  cases Option.some.inj (Result.ok_injective (observed.symm.trans rhs))
  refine ⟨index, l, ty, rfl, lhs, by rwa [label], ?_⟩
  exact optional paired annotation fun _ _ _ related found => (types related).trans found

/-- Transfer the retained statement's complete metadata to the source. -/
theorem transfer {before after : Scope} {info : Info T}
    (types : ∀ {l site r}, d.type l site r → srcType site l = dstType r)
    (mods : Modifiers d s t) (calls : Calls d s t) (structures : Structures d s t)
    (decls : Declarations d s t 0 count before after)
    (read : Target d dstType t count info) : Source d srcType s count info := by
  refine ⟨?_, ?_, modifiers mods read.modifiers, signature types (DeclareRun.metadata decls) read.binders⟩
  · exact optional calls read.call fun _ _ _ checked same => same ▸ checked
  · exact optional structures read.structureName fun _ _ _ checked same => same ▸ checked

end StatementInfo
