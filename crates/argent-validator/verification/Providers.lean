import ProvidersSpec
import ReaderProof

open Aeneas Aeneas.Std Aeneas.Std.WP Validator ReaderProof
open check.transport check.prelude.templates

namespace Providers

@[local simp] private theorem derefVal (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

private theorem rejectedBool (h : Result.ok false = Result.ok true) : False :=
  Bool.noConfusion (Result.ok_injective h)

private theorem rejectedOption {x : α} (h : Result.ok none = Result.ok (some x)) : False := by
  cases Result.ok_injective h

local macro "reject " h:ident : tactic =>
  `(tactic| (first | exact (rejectedBool $h).elim | exact (rejectedOption $h).elim))

private theorem bytesCompared {left right : Slice U8} {b : Bool}
    (compared : check.transport.same left right = .ok b) : b = true ↔ left.val = right.val := by
  have spec := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 left right
    (fun _ _ => by simp [spec_ok])
  change core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 left right = .ok b at compared
  rw [compared] at spec
  simpa only [Slice.eq_iff] using (spec_ok _).mp spec

private theorem vecEq {x y : alloc.vec.Vec α} (h : x.val = y.val) : x = y := by
  exact alloc.vec.Vec.ext x y h

private theorem vecIndex {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  change (match v.val[i.val]? with
    | none => Result.fail .arrayOutOfBounds
    | some value => Result.ok value) = .ok x at h
  split at h <;> simp_all

private theorem getActor {app : App} {id : Usize} {row : Option Actor}
    (h : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Actor)
      (alloc.vec.Vec.deref app.actors) id = .ok row) :
    app.actors.val[id.val]? = row := by
  unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice at h
  have got : (alloc.vec.Vec.deref app.actors).val[id.val]? = row := Result.ok_injective h
  simpa using got

private theorem advance {i next : Usize} (h : (i + 1#usize : Result Usize) = .ok next) :
    next.val = i.val + 1 := by
  have spec := UScalar.add_equiv i 1#usize
  rw [h] at spec
  simpa using spec.2.1

private theorem widthProduct {slots width : Usize}
    (h : (slots * providers.TEMPLATE_WIDTH : Result Usize) = .ok width) :
    width.val = slots.val * 32 := by
  have spec := UScalar.mul_equiv slots providers.TEMPLATE_WIDTH
  change UScalar.mul slots providers.TEMPLATE_WIDTH = .ok width at h
  rw [h] at spec
  simpa [providers.TEMPLATE_WIDTH] using spec.2.1

private def FirstFrom (rows : List α) (predicate : α → Prop) (start i : Nat) (row : α) : Prop :=
  start ≤ i ∧ rows[i]? = some row ∧ predicate row ∧
    ∀ j, start ≤ j → j < i → ∀ other, rows[j]? = some other → ¬ predicate other

private theorem firstHere {rows : List α} {predicate : α → Prop} {i : Nat} {row : α}
    (atRow : rows[i]? = some row) (matched : predicate row) :
    FirstFrom rows predicate i i row :=
  ⟨Nat.le_refl _, atRow, matched, fun _ lo hi => (Nat.not_lt_of_ge lo hi).elim⟩

private theorem firstLater {rows : List α} {predicate : α → Prop} {i j : Nat} {row later : α}
    (atRow : rows[i]? = some row) (missed : ¬ predicate row)
    (found : FirstFrom rows predicate (i + 1) j later) :
    FirstFrom rows predicate i j later := by
  refine ⟨Nat.le_trans (Nat.le_succ i) found.1, found.2.1, found.2.2.1, ?_⟩
  intro k lo hi other atOther
  by_cases here : k = i
  · subst k
    rw [atRow, Option.some.injEq] at atOther
    subst other
    exact missed
  · exact found.2.2.2 k (by omega) hi other atOther

private theorem firstFromZero {rows : List α} {predicate : α → Prop} {i : Nat} {row : α}
    (found : FirstFrom rows predicate 0 i row) : First rows predicate i row :=
  ⟨found.2.1, found.2.2.1, fun j hi => found.2.2.2 j (Nat.zero_le j) hi⟩

private theorem physicalLoop (input : Actor) (key : Slice U8) (i : Usize)
    (result : Option PhysicalField)
    (h : providers.physical_loop input key i = .ok result) :
    match result with
    | some field => ∃ j, FirstFrom input.fields.val (fun f => f.name.val = key.val) i.val j field
    | none => ∀ (j : Nat) (field : PhysicalField), i.val ≤ j →
      input.fields.val[j]? = some field → field.name.val ≠ key.val := by
  rw [providers.physical_loop.eq_1] at h
  split at h
  · rename_i inside
    change i.val < input.fields.val.length at inside
    obtain ⟨field, indexed, h⟩ := bindOk h
    obtain ⟨b, compared, h⟩ := bindOk h
    have atField := vecIndex indexed
    have same := bytesCompared compared
    simp only [derefVal] at same
    cases b with
    | true =>
      simp only [↓reduceIte, Result.ok.injEq] at h
      subst result
      exact ⟨i.val, firstHere atField (same.mp rfl)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨next, stepped, h⟩ := bindOk h
      have step := advance stepped
      have missed : field.name.val ≠ key.val := fun eq => Bool.noConfusion (same.mpr eq)
      have rest := physicalLoop input key next result h
      rw [step] at rest
      cases result with
      | some actual =>
        obtain ⟨j, found⟩ := rest
        exact ⟨j, firstLater atField missed found⟩
      | none =>
        intro j other lo atOther
        by_cases here : j = i.val
        · rw [here, atField, Option.some.injEq] at atOther
          subst other
          exact missed
        · exact rest j other (by omega) atOther
  · rename_i outside
    change ¬ i.val < input.fields.val.length at outside
    have : result = none := (Result.ok_injective h).symm
    subst result
    intro j field lo indexed
    exact (Nat.not_lt_of_ge (show input.fields.val.length ≤ j by omega)
      (List.getElem?_eq_some_iff.mp indexed).choose).elim
termination_by input.fields.val.length - i.val

private theorem physicalSome {input : Actor} {key : Slice U8} {field : PhysicalField}
    (h : providers.physical input key = .ok (some field)) :
    ∃ i, First input.fields.val (fun f => f.name.val = key.val) i field := by
  obtain ⟨i, found⟩ := physicalLoop input key 0#usize (some field) h
  exact ⟨i, firstFromZero found⟩

private theorem physicalNone {input : Actor} {key : Slice U8}
    (h : providers.physical input key = .ok none) : NoPhysical input key := by
  intro j field indexed
  exact physicalLoop input key 0#usize none h j field (Nat.zero_le _) indexed

private theorem familyLoop (families : alloc.vec.Vec Family) (id : Slice U8) (i : Usize)
    (family : Family) (h : providers.family_loop families id i = .ok (some family)) :
    ∃ j, FirstFrom families.val (fun f => f.id.val = id.val) i.val j family := by
  rw [providers.family_loop.eq_1] at h
  split at h
  · rename_i inside
    change i.val < families.val.length at inside
    obtain ⟨row, indexed, h⟩ := bindOk h
    obtain ⟨b, compared, h⟩ := bindOk h
    have atRow := vecIndex indexed
    have same := bytesCompared compared
    simp only [derefVal] at same
    cases b with
    | true =>
      simp only [↓reduceIte, Result.ok.injEq, Option.some.injEq] at h
      subst family
      exact ⟨i.val, firstHere atRow (same.mp rfl)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨next, stepped, h⟩ := bindOk h
      have step := advance stepped
      obtain ⟨j, found⟩ := familyLoop families id next family h
      rw [step] at found
      exact ⟨j, firstLater atRow (fun eq => Bool.noConfusion (same.mpr eq)) found⟩
  · reject h
termination_by families.val.length - i.val

/-- Successful resolution identifies the first declared family owned by this app. -/
theorem family_sound {app : App} {owner id : Slice U8} {family : Family}
    (h : providers.family app owner id = .ok (some family)) :
    owner.val = app.name.val ∧
      ∃ i, First app.families.val (fun f => f.id.val = id.val) i family := by
  unfold providers.family at h
  obtain ⟨b, compared, h⟩ := bindOk h
  split at h
  · rename_i yes
    obtain ⟨i, found⟩ := familyLoop app.families id 0#usize family h
    have owned := (bytesCompared compared).mp yes
    simp only [derefVal] at owned
    exact ⟨owned, i, firstFromZero found⟩
  · reject h

theorem commitment_sound {app : App} {input : Actor} {family : Family} {key : Slice U8}
    (h : providers.commitment app input family key = .ok true) :
    ∃ i, CommitmentAt app input family key i := by
  unfold providers.commitment at h
  obtain ⟨_, compared, h⟩ := bindOk h
  split at h
  · rename_i yes
    have keyEq := (bytesCompared compared).mp yes
    simp only [derefVal] at keyEq
    obtain ⟨physical, located, h⟩ := bindOk h
    cases physical with
    | none => reject h
    | some field =>
      cases role : field.role <;> simp only [role] at h <;> try reject h
      case Commitment owner id =>
        obtain ⟨_, owned, h⟩ := bindOk h
        split at h <;> try reject h
        rename_i ownedYes
        obtain ⟨_, identified, h⟩ := bindOk h
        split at h <;> try reject h
        rename_i identifiedYes
        have ownerEq : owner = app.name := vecEq (by simpa using (bytesCompared owned).mp ownedYes)
        have idEq : id = family.id := vecEq (by simpa using (bytesCompared identified).mp identifiedYes)
        obtain ⟨i, first⟩ := physicalSome located
        exact ⟨i, keyEq.symm, field, first, by simpa [ownerEq, idEq] using role⟩
  · reject h

private theorem slotPrefixLoop (app : App) (actors : Slice Usize)
    (slots : alloc.vec.Vec (alloc.vec.Vec U8)) (i : Usize)
    (h : providers.slot_prefix_loop app actors slots i = .ok true) :
    ∀ (j : Nat) (id : Usize), i.val ≤ j → actors.val[j]? = some id →
      ∃ actor, app.actors.val[id.val]? = some actor ∧ slots.val[j]? = some actor.name := by
  rw [providers.slot_prefix_loop.eq_1] at h
  split at h
  · rename_i inside
    change i.val < actors.val.length at inside
    obtain ⟨id, indexed, h⟩ := bindOk h
    obtain ⟨located, got, h⟩ := bindOk h
    cases located with
    | none => reject h
    | some actor =>
      obtain ⟨key, indexedSlot, h⟩ := bindOk h
      obtain ⟨_, compared, h⟩ := bindOk h
      split at h
      · rename_i yes
        obtain ⟨next, stepped, h⟩ := bindOk h
        have step := advance stepped
        intro j other lo atOther
        by_cases here : j = i.val
        · subst j
          rw [sliceIndex indexed, Option.some.injEq] at atOther
          subst other
          have same : actor.name = key := vecEq (by simpa using (bytesCompared compared).mp yes)
          exact ⟨actor, getActor got, same ▸ vecIndex indexedSlot⟩
        · exact slotPrefixLoop app actors slots next h j other (by omega) atOther
      · reject h
  · rename_i outside
    change ¬ i.val < actors.val.length at outside
    intro j id lo indexed
    have inside := (List.getElem?_eq_some_iff.mp indexed).choose
    omega
termination_by actors.val.length - i.val

theorem slot_prefix_sound {app : App} {actors : Slice Usize} {family : Family}
    (h : providers.slot_prefix app actors family = .ok true) :
    SlotPrefix app family actors.val := by
  unfold providers.slot_prefix at h
  dsimp only at h
  split at h
  · reject h
  · rename_i within
    have bound : actors.val.length ≤ family.slots.val.length := Nat.le_of_not_gt within
    exact ⟨bound, fun j id => slotPrefixLoop app actors family.slots 0#usize h j id (Nat.zero_le j)⟩

theorem table_order_sound {app : App} {actors : Slice Usize} {family : Family}
    (h : providers.table_order app actors family = .ok true) :
    TableOrder app family actors.val := by
  unfold providers.table_order at h
  dsimp only at h
  split at h
  · rename_i sameLength
    exact ⟨by simpa using congrArg UScalar.val sameLength, slot_prefix_sound h⟩
  · reject h

private theorem tableLoop (app : App) (entry : Entry) (input : Actor) (family : Family)
    (i : Usize)
    (h : providers.table_loop app entry input family.id family.state family.table.name
      family.table.initializer family.commitment family.members family.slots i = .ok true) :
    ∃ j opening k, FirstFrom entry.openings.val (fun o => o.family = family.id) i.val j opening ∧
      opening.width.val = family.slots.val.length * 32 ∧
      CommitmentAt app input family (alloc.vec.Vec.deref family.commitment.name) k := by
  rw [providers.table_loop.eq_1] at h
  split at h
  · rename_i inside
    change i.val < entry.openings.val.length at inside
    obtain ⟨opening, indexed, h⟩ := bindOk h
    obtain ⟨_, compared, h⟩ := bindOk h
    have atOpening := vecIndex indexed
    have same := bytesCompared compared
    simp only [derefVal] at same
    split at h
    · rename_i yes
      obtain ⟨slots, _, h⟩ := bindOk h
      dsimp only at h
      split at h <;> try reject h
      rename_i count
      obtain ⟨width, multiplied, h⟩ := bindOk h
      split at h <;> try reject h
      rename_i exactWidth
      have countEq : slots.val = family.slots.val.length := by
        simpa using congrArg UScalar.val count
      have widthEq : opening.width.val = family.slots.val.length * 32 :=
        (congrArg UScalar.val exactWidth).trans ((widthProduct multiplied).trans (by rw [countEq]))
      obtain ⟨k, found⟩ := commitment_sound h
      exact ⟨i.val, opening, k, firstHere atOpening (vecEq (same.mp yes)), widthEq, found⟩
    · rename_i missed
      obtain ⟨next, stepped, h⟩ := bindOk h
      have step := advance stepped
      obtain ⟨j, later, k, first, width, found⟩ := tableLoop app entry input family next h
      rw [step] at first
      have different : opening.family ≠ family.id :=
        fun eq => missed (same.mpr (congrArg alloc.vec.Vec.val eq))
      exact ⟨j, later, k, firstLater atOpening different first, width, found⟩
  · reject h
termination_by entry.openings.val.length - i.val

/-- Either the exact physical table field or a complete opening backed by
the exact physical commitment supplies the requested table. -/
theorem table_sound {app : App} {entry : Entry} {input : Actor} {family : Family} {key : Slice U8}
    (h : providers.table app entry input family key = .ok true) :
    ∃ read, TableRead.Checked app entry input family key read := by
  unfold providers.table at h
  obtain ⟨_, compared, h⟩ := bindOk h
  split at h
  · rename_i yes
    have keyEq : key.val = family.table.name.val := by simpa using ((bytesCompared compared).mp yes).symm
    obtain ⟨physical, located, h⟩ := bindOk h
    cases physical with
    | none =>
      obtain ⟨j, opening, k, first, width, stored⟩ := tableLoop app entry input family 0#usize h
      exact ⟨.opening k j opening.width.val, keyEq, physicalNone located,
        opening, firstFromZero first, rfl, width, stored⟩
    | some field =>
      cases role : field.role <;> simp only [role] at h <;> try reject h
      case Table owner id actors =>
        obtain ⟨_, owned, h⟩ := bindOk h
        split at h <;> try reject h
        rename_i ownedYes
        obtain ⟨_, identified, h⟩ := bindOk h
        split at h <;> try reject h
        rename_i identifiedYes
        obtain ⟨_, ordered, h⟩ := bindOk h
        split at h <;> try reject h
        rename_i orderedYes
        rw [orderedYes] at ordered
        have ownerEq : owner = app.name := vecEq (by simpa using (bytesCompared owned).mp ownedYes)
        have idEq : id = family.id := vecEq (by simpa using (bytesCompared identified).mp identifiedYes)
        obtain ⟨i, first⟩ := physicalSome located
        have order := table_order_sound ordered
        simp only [derefVal] at order
        exact ⟨.field i, keyEq, actors, ⟨field, first, by simpa [ownerEq, idEq] using role⟩, order⟩
  · reject h

private theorem availableTableLoop (app : App) (entry : Entry) (input : Actor) (key : Slice U8)
    (i : Usize) (family : Family)
    (h : providers.available_table_loop app entry input key i = .ok (some family)) :
    ∃ (j : Nat), app.families.val[j]? = some family ∧
      ∃ read, TableRead.Checked app entry input family key read := by
  rw [providers.available_table_loop.eq_1] at h
  split at h
  · rename_i inside
    change i.val < app.families.val.length at inside
    obtain ⟨candidate, indexed, h⟩ := bindOk h
    obtain ⟨_, checked, h⟩ := bindOk h
    split at h
    · rename_i yes
      rw [yes] at checked
      have eq := Option.some.inj (Result.ok_injective h)
      subst candidate
      exact ⟨i.val, vecIndex indexed, table_sound checked⟩
    · obtain ⟨next, stepped, h⟩ := bindOk h
      have step := advance stepped
      exact availableTableLoop app entry input key next family h
  · reject h
termination_by app.families.val.length - i.val

theorem available_table_sound {app : App} {entry : Entry} {input : Actor} {key : Slice U8} {family : Family}
    (h : providers.available_table app entry input key = .ok (some family)) :
    ∃ (i : Nat), app.families.val[i]? = some family ∧
      ∃ read, TableRead.Checked app entry input family key read :=
  availableTableLoop app entry input key 0#usize family h

private def SlotBinding (app : App) (entry : Entry) (input : Actor) (key : Slice U8)
    (actorName : alloc.vec.Vec U8) (start : Nat) : Prop :=
  ∃ (bindingPos : Nat) (index : Usize) (read : TableRead) (binding : Template) (slot : Slot) (familyPos : Nat) (family : Family),
    FirstFrom entry.templates.val (fun b => b.local.val = key.val ∧ b.actor = actorName)
      start bindingPos binding ∧
    binding.slot = some slot ∧
    First app.families.val (fun f => f.id = slot.family) familyPos family ∧
    slot.offset.val = index.val * 32 ∧
    family.slots.val[index.val]? = some actorName ∧
    read.Checked app entry input family (alloc.vec.Vec.deref family.table.name)

private theorem templateLoop (app : App) (entry : Entry) (input : Actor) (key : Slice U8)
    (actorName : alloc.vec.Vec U8) (i : Usize)
    (h : providers.template_loop app.name app.families app.actors entry input key actorName i = .ok true) :
    SlotBinding app entry input key actorName i.val := by
  rw [providers.template_loop.eq_1] at h
  split at h
  · rename_i inside
    change i.val < entry.templates.val.length at inside
    obtain ⟨binding, indexed, h⟩ := bindOk h
    obtain ⟨_, comparedKey, h⟩ := bindOk h
    have atBinding := vecIndex indexed
    have sameKey := bytesCompared comparedKey
    simp only [derefVal] at sameKey
    split at h
    · rename_i keyYes
      obtain ⟨_, comparedActor, h⟩ := bindOk h
      have sameActor := bytesCompared comparedActor
      simp only [derefVal] at sameActor
      split at h
      · rename_i actorYes
        cases slotPresent : binding.slot with
        | none =>
          simp only [slotPresent] at h
          reject h
        | some slot =>
          simp only [slotPresent] at h
          obtain ⟨familyFound, resolved, h⟩ := bindOk h
          cases familyFound with
          | none => reject h
          | some family =>
            obtain ⟨index, _, h⟩ := bindOk h
            obtain ⟨offset, multiplied, h⟩ := bindOk h
            split at h <;> try reject h
            rename_i aligned
            split at h <;> try reject h
            obtain ⟨slotActor, indexedSlot, h⟩ := bindOk h
            obtain ⟨_, comparedSlot, h⟩ := bindOk h
            split at h <;> try reject h
            rename_i slotYes
            have matched : slotActor = actorName :=
              vecEq (by simpa using (bytesCompared comparedSlot).mp slotYes)
            obtain ⟨_, familyPos, atFamily⟩ := family_sound resolved
            simp only [derefVal] at atFamily
            have familyFirst : First app.families.val (fun f => f.id = slot.family) familyPos family :=
              ⟨atFamily.1, vecEq atFamily.2.1,
                fun j hi other atOther eq => atFamily.2.2 j hi other atOther (congrArg alloc.vec.Vec.val eq)⟩
            obtain ⟨read, checked⟩ := table_sound h
            exact ⟨i.val, index, read, binding, slot, familyPos, family,
              firstHere atBinding ⟨sameKey.mp keyYes, vecEq (sameActor.mp actorYes)⟩,
              slotPresent, familyFirst, (congrArg UScalar.val aligned).trans (widthProduct multiplied),
              matched ▸ vecIndex indexedSlot, checked⟩
      · rename_i actorNo
        have missed : ¬ (binding.local.val = key.val ∧ binding.actor = actorName) :=
          fun eq => actorNo (sameActor.mpr (congrArg alloc.vec.Vec.val eq.2))
        obtain ⟨next, stepped, h⟩ := bindOk h
        have step := advance stepped
        have rest := templateLoop app entry input key actorName next h
        rw [step] at rest
        obtain ⟨j, index, read, later, slot, familyPos, family, first, evidence⟩ := rest
        exact ⟨j, index, read, later, slot, familyPos, family, firstLater atBinding missed first, evidence⟩
    · rename_i keyNo
      have missed : ¬ (binding.local.val = key.val ∧ binding.actor = actorName) :=
        fun eq => keyNo (sameKey.mpr eq.1)
      obtain ⟨next, stepped, h⟩ := bindOk h
      have step := advance stepped
      have rest := templateLoop app entry input key actorName next h
      rw [step] at rest
      obtain ⟨j, index, read, later, slot, familyPos, family, first, evidence⟩ := rest
      exact ⟨j, index, read, later, slot, familyPos, family, firstLater atBinding missed first, evidence⟩
  · reject h
termination_by entry.templates.val.length - i.val

/-- The actor's template comes from a physical field or from the exact
checked slot of an available table. -/
theorem template_sound {app : App} {entry : Entry} {input : Actor} {id : Usize} {key : Slice U8}
    (h : providers.template app entry input id key = .ok true) :
    ∃ read, TemplateRead.Checked app entry input id key read := by
  unfold providers.template at h
  obtain ⟨locatedActor, got, h⟩ := bindOk h
  cases locatedActor with
  | none => reject h
  | some actor =>
    obtain ⟨_, compared, h⟩ := bindOk h
    split at h
    · rename_i yes
      have keyEq : key.val = actor.template.val := by simpa using ((bytesCompared compared).mp yes).symm
      obtain ⟨physical, located, h⟩ := bindOk h
      cases physical with
      | none =>
        obtain ⟨j, index, read, binding, slot, familyPos, family, first, evidence⟩ :=
          templateLoop app entry input key actor.name 0#usize h
        exact ⟨.slot j index.val read, actor, getActor got, keyEq, physicalNone located,
          binding, slot, familyPos, family, firstFromZero first, evidence⟩
      | some field =>
        cases role : field.role <;> simp only [role] at h <;> try reject h
        case Template actual =>
          split at h <;> try reject h
          rename_i same
          obtain ⟨i, first⟩ := physicalSome located
          exact ⟨.field i, actor, getActor got, keyEq, field, first, by simpa [same] using role⟩
    · reject h

private theorem actorIdLoop (actors : Slice Actor) (key : Slice U8) (i id : Usize)
    (h : providers.actor_id_loop actors key i = .ok (some id)) :
    ∃ actor, FirstFrom actors.val (fun a => a.name.val = key.val) i.val id.val actor := by
  rw [providers.actor_id_loop.eq_1] at h
  split at h
  · rename_i inside
    change i.val < actors.val.length at inside
    obtain ⟨actor, indexed, h⟩ := bindOk h
    obtain ⟨_, compared, h⟩ := bindOk h
    have same := bytesCompared compared
    simp only [derefVal] at same
    split at h
    · rename_i yes
      have eq := Option.some.inj (Result.ok_injective h)
      subst id
      exact ⟨actor, firstHere (sliceIndex indexed) (same.mp yes)⟩
    · rename_i no
      obtain ⟨next, stepped, h⟩ := bindOk h
      have step := advance stepped
      obtain ⟨later, found⟩ := actorIdLoop actors key next id h
      rw [step] at found
      exact ⟨later, firstLater (sliceIndex indexed) (fun eq => no (same.mpr eq)) found⟩
  · reject h
termination_by actors.val.length - i.val

theorem actor_id_sound {actors : Slice Actor} {key : Slice U8} {id : Usize}
    (h : providers.actor_id actors key = .ok (some id)) :
    ∃ actor, First actors.val (fun a => a.name.val = key.val) id.val actor := by
  obtain ⟨actor, found⟩ := actorIdLoop actors key 0#usize id h
  exact ⟨actor, firstFromZero found⟩

private theorem orderedTemplatesLoop (app : App) (entry : Entry) (input : Actor)
    (slots : alloc.vec.Vec (alloc.vec.Vec U8)) (names : Slice (alloc.vec.Vec U8)) (i : Usize)
    (h : providers.ordered_templates_loop app entry input slots names i = .ok true) :
    ∀ (j : Nat) (key : alloc.vec.Vec U8), i.val ≤ j → names.val[j]? = some key →
      ∃ (id : Usize) (actor : Actor) (read : TemplateRead), app.actors.val[id.val]? = some actor ∧
        slots.val[j]? = some actor.name ∧
        TemplateRead.Checked app entry input id (alloc.vec.Vec.deref key) read := by
  rw [providers.ordered_templates_loop.eq_1] at h
  split at h
  · rename_i inside
    change i.val < names.val.length at inside
    obtain ⟨actorName, indexedSlot, h⟩ := bindOk h
    obtain ⟨located, resolved, h⟩ := bindOk h
    cases located with
    | none => reject h
    | some id =>
      obtain ⟨key, indexed, h⟩ := bindOk h
      obtain ⟨_, checked, h⟩ := bindOk h
      split at h
      · rename_i yes
        rw [yes] at checked
        obtain ⟨next, stepped, h⟩ := bindOk h
        have step := advance stepped
        intro j other lo atOther
        by_cases here : j = i.val
        · subst j
          rw [sliceIndex indexed, Option.some.injEq] at atOther
          subst other
          obtain ⟨actor, first⟩ := actor_id_sound resolved
          have same : actor.name = actorName := vecEq (by simpa using first.2.1)
          obtain ⟨read, available⟩ := template_sound checked
          refine ⟨id, actor, read, ?_, same ▸ vecIndex indexedSlot, available⟩
          simpa only [derefVal] using first.1
        · exact orderedTemplatesLoop app entry input slots names next h j other (by omega) atOther
      · reject h
  · rename_i outside
    change ¬ i.val < names.val.length at outside
    intro j key lo indexed
    have inside := (List.getElem?_eq_some_iff.mp indexed).choose
    omega
termination_by names.val.length - i.val

theorem ordered_templates_sound {app : App} {entry : Entry} {input : Actor} {family : Family}
    {names : Slice (alloc.vec.Vec U8)}
    (h : providers.ordered_templates app entry input family names = .ok true) :
    OrderedTemplates app entry input family names.val := by
  unfold providers.ordered_templates at h
  dsimp only at h
  split at h
  · reject h
  · rename_i sameLength
    exact ⟨by simpa using sameLength,
      fun j key => orderedTemplatesLoop app entry input family.slots names 0#usize h j key (Nat.zero_le j)⟩

/-- Resolve a proved slot read against the actor IDs of the same family.
The identity comes from the root's name resolution. -/
theorem TableOrder.actor_at {app : App} {family : Family} {members : List Usize}
    (resolved : TableOrder app family members) (unique : UniqueActorNames app)
    {i : Nat} {id : Usize} {actor : Actor}
    (got : app.actors.val[id.val]? = some actor) (atSlot : family.slots.val[i]? = some actor.name) :
    members[i]? = some id := by
  have inside := (List.getElem?_eq_some_iff.mp atSlot).choose
  have room : i < members.length := by rw [resolved.1]; exact inside
  have member : members[i]? = some members[i] := List.getElem?_eq_getElem room
  obtain ⟨other, gotOther, atOther⟩ := resolved.2.2 i members[i] member
  have same := Option.some.inj (atOther.symm.trans atSlot)
  rwa [unique members[i] id other actor gotOther got same] at member

/-- A selector's actual variant IDs are a prefix of the family's resolved
actor IDs, as required by the selected target in Lineage. -/
theorem SlotPrefix.resolved {app : App} {family : Family} {actors members : List Usize}
    (initial : SlotPrefix app family actors) (resolved : TableOrder app family members)
    (unique : UniqueActorNames app) {i : Nat} {id : Usize}
    (atVariant : actors[i]? = some id) : members[i]? = some id := by
  obtain ⟨_, got, atSlot⟩ := initial.2 i id atVariant
  exact resolved.actor_at unique got atSlot

/-- A physical table's actor IDs agree with the resolved family in full. -/
theorem TableOrder.resolved {app : App} {family : Family} {actors members : List Usize}
    (actual : TableOrder app family actors) (canonical : TableOrder app family members)
    (unique : UniqueActorNames app) : actors = members := by
  apply List.ext_getElem (actual.1.trans canonical.1.symm)
  intro i ha hm
  have member := actual.2.resolved canonical unique (List.getElem?_eq_getElem ha)
  rw [List.getElem?_eq_getElem hm] at member
  exact (Option.some.inj member).symm

/-- The table and ordinal of a template slot identify the same resolved
actor used by the Lineage plan. -/
theorem TemplateRead.slot_member {app : App} {entry : Entry} {input : Actor}
    {id : Usize} {key : Slice U8} {binding i : Nat} {table : TableRead}
    {members : Family → List Usize}
    (checked : TemplateRead.Checked app entry input id key (.slot binding i table))
    (resolved : ∀ (pos : Nat) family, app.families.val[pos]? = some family →
      TableOrder app family (members family))
    (unique : UniqueActorNames app) :
    ∃ family, table.Checked app entry input family (alloc.vec.Vec.deref family.table.name) ∧
      (members family)[i]? = some id := by
  obtain ⟨_, got, _, _, _, _, pos, family, _, _, declared, _, atSlot, read⟩ := checked
  exact ⟨family, read, (resolved pos family declared.1).actor_at unique got atSlot⟩

/-- An assembly supplies a list of actual reads, aligned with the resolved
family at every position. Projecting each read into Lineage yields the
pointwise obligations of `Lineage.Assembles`. -/
theorem OrderedTemplates.reads {app : App} {entry : Entry} {input : Actor} {family : Family}
    {keys : List (alloc.vec.Vec U8)} {members : List Usize}
    (ordered : OrderedTemplates app entry input family keys)
    (resolved : TableOrder app family members) (unique : UniqueActorNames app) :
    ∃ reads : List TemplateRead, reads.length = members.length ∧
      ∀ (i : Nat) key id, keys[i]? = some key → members[i]? = some id →
        ∃ read, reads[i]? = some read ∧
          read.Checked app entry input id (alloc.vec.Vec.deref key) := by
  have lengths := ordered.1.trans resolved.1.symm
  have each (i : Nat) (hi : i < keys.length) :
      ∃ read, TemplateRead.Checked app entry input (members[i]'(by omega))
        (alloc.vec.Vec.deref keys[i]) read := by
    obtain ⟨id, actor, read, got, slot, checked⟩ :=
      ordered.2 i keys[i] (List.getElem?_eq_getElem hi)
    have member := resolved.actor_at unique got slot
    rw [List.getElem?_eq_getElem (by omega : i < members.length)] at member
    exact ⟨read, (Option.some.inj member) ▸ checked⟩
  classical
  let reads := keys.mapFinIdx fun i _ hi => (each i hi).choose
  refine ⟨reads, by simpa [reads] using lengths, ?_⟩
  intro i key id atKey atMember
  obtain ⟨hi, keyEq⟩ := List.getElem?_eq_some_iff.mp atKey
  obtain ⟨_, idEq⟩ := List.getElem?_eq_some_iff.mp atMember
  subst key
  subst id
  have inside : i < reads.length := by simpa [reads] using hi
  refine ⟨(each i hi).choose, ?_, (each i hi).choose_spec⟩
  rw [List.getElem?_eq_getElem inside]
  simp [reads]

theorem Request.sound {app : App} {entry : Entry} {input : Actor} {request : Request}
    (accepted : request.Accepted app entry input) : request.Checked app entry input := by
  cases request
  · exact commitment_sound accepted
  · exact table_sound accepted
  · exact template_sound accepted
  · exact ordered_templates_sound accepted
  · exact available_table_sound accepted
  · exact slot_prefix_sound accepted

/-- Compose the traversal and the extraction of a route's provider call
with the local provider proof. The input witness is the actual caller row.
The projection proves only the call's success equation. Physical and
prefix witnesses follow here from the provider's implementation. -/
theorem sound {app : App} {entries : Slice Entry} {entry : Entry} {route : Route}
    {e r : Nat} {request : Request}
    (accepted : check.transport.check app entries = .ok (.Ok ()))
    (atEntry : entries.val[e]? = some entry) (atRoute : entry.routes.val[r]? = some route)
    (walk : check.transport.check app entries = .ok (.Ok ()) →
      entries.val[e]? = some entry → entry.routes.val[r]? = some route →
        check.transport.edge app entry route = .ok true)
    (project : check.transport.edge app entry route = .ok true →
      ∃ input, app.actors.val[entry.caller.val]? = some input ∧
        request.Accepted app entry input) :
    ∃ input, app.actors.val[entry.caller.val]? = some input ∧ request.Checked app entry input := by
  obtain ⟨input, caller, used⟩ := project (walk accepted atEntry atRoute)
  exact ⟨input, caller, Request.sound used⟩

end Providers

namespace Providers.Tests

private def empty : alloc.vec.Vec U8 := .from [] (by simp)
private def committed : alloc.vec.Vec U8 := .from [1#u8] (by scalar_tac)
private def templateKey : alloc.vec.Vec U8 := .from [2#u8] (by scalar_tac)
private def digestField : PhysicalField := ⟨committed, empty, .Commitment empty empty⟩
private def family : Family := ⟨empty, empty, ⟨empty, empty⟩, ⟨committed, empty⟩,
  .from [] (by simp), .from [empty] (by scalar_tac)⟩
private def input : Actor := ⟨empty, templateKey, .from [digestField] (by scalar_tac)⟩
private def app : App := ⟨empty, .from [family] (by scalar_tac), .from [input] (by scalar_tac)⟩
private def entry (width offset : Usize) : Entry :=
  ⟨0#usize, .from [⟨empty, width⟩] (by scalar_tac),
    .from [⟨empty, empty, templateKey, some ⟨empty, offset⟩⟩] (by scalar_tac), .from [] (by simp)⟩

private theorem sameSelf (key : Slice U8) : check.transport.same key key = .ok true := by
  have spec := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 key key
    (fun _ _ => by simp [spec_ok])
  obtain ⟨b, compared, correct⟩ := specReturn spec
  rw [correct.mpr rfl] at compared
  exact compared

private theorem sameDistinct {left right : Slice U8} (ne : left.val ≠ right.val) :
    check.transport.same left right = .ok false := by
  have spec := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 left right
    (fun _ _ => by simp [spec_ok])
  obtain ⟨b, compared, correct⟩ := specReturn spec
  cases b
  · exact compared
  · exact (ne (congrArg Slice.val (correct.mp (by trivial)))).elim

private theorem stepZero : (0#usize + 1#usize : Result Usize) = .ok 1#usize := by
  obtain ⟨_, added, result⟩ := specReturn (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
  have eq : _ = 1#usize := UScalar.eq_of_val_eq (by simpa using result)
  rwa [eq] at added

private theorem mulOne : (1#usize * providers.TEMPLATE_WIDTH : Result Usize) = .ok 32#usize := by
  obtain ⟨_, multiplied, result⟩ := specReturn
    (Usize.mul_spec (x := 1#usize) (y := providers.TEMPLATE_WIDTH) (by simp [providers.TEMPLATE_WIDTH]; scalar_tac))
  have eq : _ = 32#usize := UScalar.eq_of_val_eq (by simpa [providers.TEMPLATE_WIDTH] using result)
  rwa [eq] at multiplied

private theorem divWidth : (32#usize / providers.TEMPLATE_WIDTH : Result Usize) = .ok 1#usize := by
  obtain ⟨_, divided, result⟩ := UScalar.div_spec 32#usize (y := providers.TEMPLATE_WIDTH) (by simp [providers.TEMPLATE_WIDTH])
  have eq : _ = 1#usize := UScalar.eq_of_val_eq (by simpa [providers.TEMPLATE_WIDTH] using result)
  rwa [eq] at divided

private theorem smallQuotient (value : Usize) (small : value.val < 32) :
    (value / providers.TEMPLATE_WIDTH : Result Usize) = .ok 0#usize := by
  obtain ⟨_, divided, result⟩ := UScalar.div_spec value (y := providers.TEMPLATE_WIDTH)
    (by simp [providers.TEMPLATE_WIDTH])
  have zero : _ = 0#usize := UScalar.eq_of_val_eq
    (by simpa [providers.TEMPLATE_WIDTH, Nat.div_eq_of_lt small] using result)
  rwa [zero] at divided

private theorem fieldAbsent (key : alloc.vec.Vec U8)
    (unequal : (alloc.vec.Vec.deref committed).val ≠ (alloc.vec.Vec.deref key).val) :
    providers.physical input (alloc.vec.Vec.deref key) = .ok none := by
  unfold providers.physical
  rw [providers.physical_loop.eq_1]
  have compared := sameDistinct unequal
  simp [input, digestField, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, compared, stepZero]
  rw [providers.physical_loop.eq_1]
  simp

private theorem tablePhysical : providers.physical input (alloc.vec.Vec.deref empty) = .ok none :=
  fieldAbsent empty (by simp [committed, empty, alloc.vec.Vec.deref])

private theorem commitmentPhysical : providers.physical input (alloc.vec.Vec.deref committed) =
    .ok (some digestField) := by
  unfold providers.physical
  rw [providers.physical_loop.eq_1]
  simp [input, digestField, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, sameSelf]

private theorem committedOk : providers.commitment app input family (alloc.vec.Vec.deref committed) = .ok true := by
  simp [providers.commitment, family, app, sameSelf, commitmentPhysical, digestField]

private theorem opened : providers.table app (entry 32#usize 0#usize) input family (alloc.vec.Vec.deref empty) = .ok true := by
  unfold providers.table
  simp [family, sameSelf, tablePhysical]
  rw [providers.table_loop.eq_1]
  simp [entry, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, sameSelf, mulOne, divWidth]
  rw [ite_eq_left (by rfl : 1#usize = _)]
  exact committedOk

example : providers.table app (entry 31#usize 0#usize) input family (alloc.vec.Vec.deref empty) = .ok false := by
  unfold providers.table
  simp [family, sameSelf, tablePhysical]
  rw [providers.table_loop.eq_1]
  simp [entry, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, sameSelf,
    smallQuotient _ (by decide : (31#usize : Usize).val < 32)]

private theorem gotInput :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Actor)
      (alloc.vec.Vec.deref app.actors) 0#usize = .ok (some input) := by
  simp [app, core.slice.Slice.get, alloc.vec.Vec.deref]

private theorem noTemplateField : providers.physical input (alloc.vec.Vec.deref templateKey) = .ok none :=
  fieldAbsent templateKey (by simp [committed, templateKey, alloc.vec.Vec.deref])

private theorem resolvedFamily :
    providers.family app (alloc.vec.Vec.deref empty) (alloc.vec.Vec.deref empty) =
      .ok (some family) := by
  simp only [providers.family, show app.name = empty from rfl, sameSelf, bind_ok, ↓reduceIte]
  rw [providers.family_loop.eq_1]
  simp [app, family, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, sameSelf]

private theorem mulZero : (0#usize * providers.TEMPLATE_WIDTH : Result Usize) = .ok 0#usize := by
  obtain ⟨_, multiplied, result⟩ := specReturn
    (Usize.mul_spec (x := 0#usize) (y := providers.TEMPLATE_WIDTH) (by simp))
  have zero : _ = 0#usize := UScalar.eq_of_val_eq (by simpa using result)
  rwa [zero] at multiplied

private theorem appEta : App.mk empty app.families app.actors = app := rfl

private theorem templateAtZero :
    providers.template app (entry 32#usize 0#usize) input 0#usize
      (alloc.vec.Vec.deref templateKey) = .ok true := by
  simp only [providers.template, gotInput, bind_ok, show input.template = templateKey from rfl,
    sameSelf, ↓reduceIte, noTemplateField]
  rw [providers.template_loop.eq_1]
  simp [entry, show input.name = empty from rfl, show app.name = empty from rfl,
    alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, sameSelf, appEta, resolvedFamily,
    smallQuotient _ (by decide : (0#usize : Usize).val < 32), mulZero]
  simp [family, sameSelf]
  exact opened

example :
    providers.template app (entry 32#usize 1#usize) input 0#usize
      (alloc.vec.Vec.deref templateKey) = .ok false := by
  simp only [providers.template, gotInput, bind_ok, show input.template = templateKey from rfl,
    sameSelf, ↓reduceIte, noTemplateField]
  rw [providers.template_loop.eq_1]
  simp [entry, show input.name = empty from rfl, show app.name = empty from rfl,
    alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, sameSelf, appEta, resolvedFamily,
    smallQuotient _ (by decide : (1#usize : Usize).val < 32), mulZero]

/-- The accepted operand keeps its place in the assembled family. -/
example :
    OrderedTemplates app (entry 32#usize 0#usize) input family [templateKey] := by
  have found : providers.actor_id (alloc.vec.Vec.deref app.actors) (alloc.vec.Vec.deref empty) =
      .ok (some 0#usize) := by
    unfold providers.actor_id
    rw [providers.actor_id_loop.eq_1]
    simp [app, input, alloc.vec.Vec.deref, Slice.index_usize, sameSelf]
  let keys : Slice (alloc.vec.Vec U8) := .from [templateKey] (by scalar_tac)
  apply ordered_templates_sound (names := keys)
  unfold providers.ordered_templates
  dsimp only
  have lengths : Slice.len keys = alloc.vec.Vec.len family.slots := rfl
  rw [show (Slice.len keys != alloc.vec.Vec.len family.slots) = false by simp [lengths]]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [providers.ordered_templates_loop.eq_1]
  simp [keys, family, Slice.index_usize, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize,
    found, templateAtZero, stepZero]
  rw [providers.ordered_templates_loop.eq_1]
  simp

end Providers.Tests
