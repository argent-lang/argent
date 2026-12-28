import Fixed
import FixedSpec

open Aeneas Aeneas.Std Aeneas.Std.WP Validator ReaderProof

namespace FixedProgram

open Validator.check.fixed (Actor Verified)

variable {A Func Contract Entry Input Output Auth Route S E M Id Err EntryModel Compiled P : Type*}
variable (reader : ast.Program A Func Contract Entry Input Output Auth Route S E)
  (api : check.Model M Id Err Entry EntryModel)
  (contracts : check.Contracts Compiled Contract Id Err)
  (productsAPI : check.fixed.Products P)
  (a : A) (model : M) (compiled : Compiled) (products : P)

/-- Under the model's equality contract, two IDs selecting the same slot
are the same source actor ID. Apply this to the two slot witnesses in
FixedUse to identify its artifact target with the resolved peer. -/
theorem FirstId.sameId {M Id Err Entry EntryModel : Type}
    {api : check.Model M Id Err Entry EntryModel}
    {targets : Slice (Actor Id)} {slot : Usize} {left right : Id}
    (faithful : Roles.SoundIdEquality api)
    (one : FirstId api.corecmpOrdInst.eqInst targets left slot)
    (two : FirstId api.corecmpOrdInst.eqInst targets right slot) :
    left = right := by
  obtain ⟨actor, read, leftCompared⟩ := one.1
  obtain ⟨other, otherRead, rightCompared⟩ := two.1
  have same := Option.some.inj (read.symm.trans otherRead)
  subst other
  exact (faithful _ _ leftCompared).symm.trans (faithful _ _ rightCompared)

/-! ## Searches and construction of the target table -/

private theorem increment {i j : Usize} (h : (i + 1#usize) = Result.ok j) :
    j.val = i.val + 1 := by
  have arithmetic := UScalar.add_equiv i (1#usize)
  rw [h] at arithmetic
  simpa using arithmetic.2.1

private theorem post {m : Result α} {x : α} {q : α → Prop}
    (h : m = .ok x) (specification : spec m q) : q x := by
  simpa only [h, spec_ok] using specification

private theorem insideOf {xs : Slice α} {i : Usize} {x : α}
    (h : xs.val[i.val]? = some x) : i < xs.len :=
  (List.getElem?_eq_some_iff.mp h).choose

private theorem sameRead {x y : α} {m : Result α} (hx : m = .ok x) (hy : m = .ok y) :
    x = y := Result.ok_injective (hx.symm.trans hy)

private theorem coverRange {State : Type*} (stop : Usize) (accepted : State → Usize → Prop)
    (covered : Usize → Prop)
    (step : ∀ state i, i < stop → accepted state i →
      covered i ∧ ∃ (nextState : State) (next : Usize), next.val = i.val + 1 ∧ accepted nextState next)
    (state : State) (i k : Usize) (le : i ≤ k) (lt : k < stop)
    (ok : accepted state i) : covered k := by
  have here : i < stop := by scalar_tac
  obtain ⟨current, nextState, next, advance, rest⟩ := step state i here ok
  by_cases same : i = k
  · exact same ▸ current
  · exact coverRange stop accepted covered step nextState next k (by scalar_tac) lt rest
termination_by stop.val - i.val
decreasing_by scalar_tac

private theorem lastNamedLoop (targets : Slice (Actor Id)) (key : Slice U8) (i : Usize)
    (inside : i ≤ targets.len) (found : Option Usize)
    (h : check.fixed.by_constant_loop targets key i = .ok found) :
    match found with
    | none => ∀ (j : Usize) actor, j < i → targets.val[j.val]? = some actor →
        actor.constant.deref ≠ key
    | some k => k < i ∧ ∃ actor, targets.val[k.val]? = some actor ∧ actor.constant.deref = key ∧
        ∀ (j : Usize) other, k < j → j < i → targets.val[j.val]? = some other →
          other.constant.deref ≠ key := by
  rw [check.fixed.by_constant_loop.eq_def] at h
  split at h
  · rename_i positive
    obtain ⟨prev, sub, h⟩ := bindOk h
    have prevVal := post sub (Usize.sub_spec (show (0 : Nat) + 1 ≤ i.val by scalar_tac))
    obtain ⟨actor, read, h⟩ := bindOk h
    have atPrev := sliceIndex read
    obtain ⟨equal, compared, h⟩ := bindOk h
    cases equal with
    | false =>
      have unequal : actor.constant.deref ≠ key := by
        intro eq
        rw [eq] at compared
        have spec := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 key key
          (fun _ _ => by simp [spec_ok])
        have contradiction := (post compared spec).mpr rfl
        cases contradiction
      simp only [Bool.false_eq_true, ite_false] at h
      have rest := lastNamedLoop targets key prev (by scalar_tac) found h
      cases found with
      | none =>
        intro j other hj atJ
        by_cases eq : j = prev
        · subst j
          rw [atPrev] at atJ
          exact (Option.some.inj atJ) ▸ unequal
        · exact rest j other (by scalar_tac) atJ
      | some k =>
        obtain ⟨lower, matchActor, atK, matchingName, later⟩ := rest
        refine ⟨by scalar_tac, matchActor, atK, matchingName, ?_⟩
        intro j other after hj atJ
        by_cases eq : j = prev
        · subst j
          rw [atPrev] at atJ
          exact (Option.some.inj atJ) ▸ unequal
        · exact later j other after (by scalar_tac) atJ
    | true =>
      simp only [ite_true, Result.ok.injEq] at h
      subst found
      refine ⟨by scalar_tac, actor, atPrev, (byteEq _ _ compared).symm, ?_⟩
      intro j _ after hj _
      scalar_tac
  · rename_i done
    have eq := Result.ok_injective h
    subst found
    intro j _ earlier _
    scalar_tac
termination_by i.val
decreasing_by scalar_tac

private theorem lastNamed (targets : Slice (Actor Id)) (key : Slice U8) (found : Option Usize)
    (h : check.fixed.by_constant targets key = .ok found) :
    match found with
    | none => ∀ (j : Usize) actor, targets.val[j.val]? = some actor → actor.constant.deref ≠ key
    | some k => ∃ actor, LastNamed targets key k actor := by
  have result := lastNamedLoop targets key targets.len (by scalar_tac) found h
  cases found with
  | none => exact fun j actor h => result j actor (insideOf h) h
  | some k =>
    obtain ⟨_, actor, atK, matchingName, later⟩ := result
    exact ⟨actor, atK, matchingName, fun j other after h => later j other after (insideOf h) h⟩

private theorem firstIdLoop (copy : core.marker.Copy Id) (eq : core.cmp.Eq Id)
    (targets : Slice (Actor Id)) (id : Id) (i slot : Usize)
    (h : check.fixed.by_id_loop copy eq targets id i = .ok (some slot)) :
    i ≤ slot ∧ (∃ actor, targets.val[slot.val]? = some actor ∧
      eq.partialEqInst.eq actor.id id = .ok true) ∧
    ∀ (j : Usize) other, i ≤ j → j < slot → targets.val[j.val]? = some other →
      eq.partialEqInst.eq other.id id = .ok false := by
  rw [check.fixed.by_id_loop.eq_def] at h
  dsimp only at h
  split at h
  · rename_i inside
    obtain ⟨actor, read, h⟩ := bindOk h
    obtain ⟨equal, compared, h⟩ := bindOk h
    cases equal with
    | true =>
      simp only [ite_true, Result.ok.injEq, Option.some.injEq] at h
      subst slot
      exact ⟨by scalar_tac, ⟨actor, sliceIndex read, compared⟩,
        fun j _ le lt _ => by scalar_tac⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h
      obtain ⟨next, add, rest⟩ := bindOk h
      have advance := increment add
      obtain ⟨lower, matched, earlier⟩ := firstIdLoop copy eq targets id next slot rest
      refine ⟨by scalar_tac, matched, ?_⟩
      intro j other lowerJ upperJ atJ
      by_cases same : j = i
      · subst j
        rw [sliceIndex read] at atJ
        exact (Option.some.inj atJ) ▸ compared
      · exact earlier j other (by scalar_tac) upperJ atJ
  · simp at h
termination_by targets.len.val - i.val
decreasing_by scalar_tac

private theorem firstId (copy : core.marker.Copy Id) (eq : core.cmp.Eq Id)
    (targets : Slice (Actor Id)) (id : Id) (slot : Usize)
    (h : check.fixed.by_id copy eq targets id = .ok (some slot)) :
    FirstId eq targets id slot := by
  obtain ⟨_, found, earlier⟩ := firstIdLoop copy eq targets id 0#usize slot h
  exact ⟨found, fun j other upper read => earlier j other (by scalar_tac) upper read⟩

private theorem uniqueTarget {targets : Slice (Actor Id)} {key : Slice U8}
    {i j : Usize} {actor other : Actor Id}
    (one : LastNamed targets key i actor) (two : LastNamed targets key j other) : i = j := by
  by_contra different
  rcases lt_or_gt_of_ne different with before | after
  · exact one.2.2 j other before two.1 two.2.1
  · exact two.2.2 i actor after one.1 one.2.1

private theorem uniqueSlot {eq : core.cmp.Eq Id} {targets : Slice (Actor Id)} {id : Id}
    {i j : Usize} (one : FirstId eq targets id i) (two : FirstId eq targets id j) : i = j := by
  by_contra different
  rcases lt_or_gt_of_ne different with before | after
  · obtain ⟨actor, read, compared⟩ := one.1
    have impossible := sameRead compared (two.2 i actor before read)
    cases impossible
  · obtain ⟨actor, read, compared⟩ := two.1
    have impossible := sameRead compared (one.2 j actor after read)
    cases impossible

private theorem readActorsLoop (count i : Usize) (actors out : alloc.vec.Vec (Actor Id))
    (len : actors.val.length = i.val) (within : i ≤ count)
    (prefixNames : ∀ (j : Usize) actor, actors.val[j.val]? = some actor →
      ActorNames api productsAPI model products j actor)
    (h : check.fixed.read_actors_loop api productsAPI model products count actors i =
      .ok (.Ok out)) :
    out.deref.len = count ∧ ∀ (j : Usize) actor, out.val[j.val]? = some actor →
      ActorNames api productsAPI model products j actor := by
  rw [check.fixed.read_actors_loop.eq_def] at h
  split at h
  · rename_i inside
    obtain ⟨selected, actorRead, h⟩ := bindOk h
    rcases selected with _ | ⟨id, label⟩
    · simp at h
    dsimp only at h
    obtain ⟨spelling, bytesRead, h⟩ := bindOk h
    obtain ⟨stem, stemRead, h⟩ := bindOk h
    simp only [lift, bind_ok] at h
    obtain ⟨constant, keyRead, h⟩ := bindOk h
    obtain ⟨localName, localRead, h⟩ := bindOk h
    obtain ⟨next, pushed, h⟩ := bindOk h
    obtain ⟨succ, added, rest⟩ := bindOk h
    have advance := increment added
    have pushedList := post pushed (alloc.vec.Vec.push_spec actors ⟨id, constant, localName⟩
      (by rw [len]; scalar_tac))
    apply readActorsLoop count succ next out (by rw [pushedList, advance, List.length_append]; simp [len])
      (by scalar_tac) _ rest
    intro j actor atJ
    rw [pushedList, List.getElem?_append] at atJ
    split at atJ
    · exact prefixNames j actor atJ
    · rename_i past
      have bound := (List.getElem?_eq_some_iff.mp atJ).choose
      have jEq : j = i := by
        apply UScalar.eq_of_val_eq
        simp only [List.length_singleton] at bound
        omega
      subst j
      simp [len] at atJ
      subst actor
      exact ⟨label, spelling, stem, actorRead, bytesRead, stemRead, keyRead, localRead⟩
  · rename_i done
    have eq : actors = out := by simpa only [Result.ok.injEq, core.result.Result.Ok.injEq] using h
    subst out
    refine ⟨?_, prefixNames⟩
    apply UScalar.eq_of_val_eq
    simp only [Slice.len_val, Slice.length, alloc.vec.Vec.deref, Slice.from_val]
    rw [len]
    scalar_tac
termination_by count.val - i.val
decreasing_by scalar_tac

private theorem readActors (out : alloc.vec.Vec (Actor Id))
    (h : check.fixed.read_actors api productsAPI model products = .ok (.Ok out)) :
    ∃ app, api.app model = .ok app ∧ out.deref.len = app.actor_count ∧
      ∀ (j : Usize) actor, out.val[j.val]? = some actor →
        ActorNames api productsAPI model products j actor := by
  unfold check.fixed.read_actors at h
  obtain ⟨app, read, h⟩ := bindOk h
  refine ⟨app, read, ?_⟩
  exact readActorsLoop api productsAPI model products app.actor_count 0#usize _ _ rfl
    (by scalar_tac) (by intro j actor impossible; change ([] : List (Actor Id))[j.val]? = some actor at impossible; simp at impossible) h

/-! ## Per-owner constant table -/

private theorem emptyTableLoop (count i : Usize) (table out : alloc.vec.Vec (Option Verified))
    (len : table.val = List.replicate i.val none) (within : i ≤ count)
    (h : check.fixed.empty_verified_loop count table i = .ok out) :
    out.val = List.replicate count.val none := by
  rw [check.fixed.empty_verified_loop.eq_def] at h
  split at h
  · rename_i inside
    obtain ⟨next, pushed, h⟩ := bindOk h
    obtain ⟨succ, added, rest⟩ := bindOk h
    have advance := increment added
    have pushedList := post pushed (alloc.vec.Vec.push_spec table none (by
      rw [len, List.length_replicate]
      scalar_tac))
    exact emptyTableLoop count succ next out (by rw [pushedList, len, advance, List.replicate_succ'])
      (by scalar_tac) rest
  · rename_i done
    rw [← Result.ok_injective h, len]
    have eq : i.val = count.val := by scalar_tac
    rw [eq]
termination_by count.val - i.val
decreasing_by scalar_tac

private abbrev Table := Slice (Option Verified)

private def Active (table : Table) (owner slot : Usize) (record : Verified) : Prop :=
  table.val[slot.val]? = some (some record) ∧ record.owner = owner

private def Tags (table : Table) (allowed : Usize → Prop) : Prop :=
  ∀ (slot : Usize) record, table.val[slot.val]? = some (some record) → allowed record.owner

private theorem verifiedAt {table : Table} {owner slot : Usize} {result : Option Verified}
    (h : check.fixed.verified_at table slot owner = .ok result) :
    ∃ stored, table.val[slot.val]? = some stored ∧
      ∀ record, result = some record ↔ Active table owner slot record := by
  unfold check.fixed.verified_at at h
  obtain ⟨stored, read, rest⟩ := bindOk h
  have atSlot := sliceIndex read
  refine ⟨stored, atSlot, ?_⟩
  cases stored with
  | none =>
    have eq := Result.ok_injective rest
    subst result
    simp [Active, atSlot]
  | some old =>
    by_cases same : old.owner = owner
    · simp only [same, ite_true, Result.ok.injEq] at rest
      subst result
      intro record
      simp only [Active, atSlot, Option.some.injEq]
      exact ⟨fun eq => ⟨eq, eq ▸ same⟩, And.left⟩
    · simp only [same, ite_false, Result.ok.injEq] at rest
      subst result
      intro record
      simpa only [Active, atSlot, Option.some.injEq, reduceCtorEq, false_iff] using
        (show ¬ (old = record ∧ record.owner = owner) from fun ⟨eq, own⟩ => same (eq.symm ▸ own))

private theorem agreeOnName {targets : Slice (Actor Id)} {key : Slice U8}
    {i j slot₁ slot₂ : Usize} {actor₁ actor₂ : Actor Id}
    (one : LastNamed targets key i actor₁)
    (two : LastNamed targets key j actor₂)
    (id₁ : FirstId api.corecmpOrdInst.eqInst targets actor₁.id slot₁)
    (id₂ : FirstId api.corecmpOrdInst.eqInst targets actor₂.id slot₂) :
    i = j ∧ slot₁ = slot₂ := by
  have same := uniqueTarget one two
  subst j
  have sameActor := Option.some.inj (one.1.symm.trans two.1)
  subst actor₂
  exact ⟨rfl, uniqueSlot id₁ id₂⟩

private theorem agreeOnOrdinal {targets : Slice (Actor Id)} {contract : Contract}
    {ordinal slot₁ slot₂ target₁ target₂ : Usize} {ty₁ ty₂ : ast.Ty}
    (one : ConstantAt reader api productsAPI a model products targets contract ordinal slot₁ target₁ ty₁)
    (two : ConstantAt reader api productsAPI a model products targets contract ordinal slot₂ target₂ ty₂) :
    slot₁ = slot₂ ∧ target₁ = target₂ ∧ ty₁ = ty₂ := by
  obtain ⟨key₁, value₁, actor₁, _, read₁, named₁, id₁, _, _⟩ := one
  obtain ⟨key₂, value₂, actor₂, _, read₂, named₂, id₂, _, _⟩ := two
  have same := Option.some.inj (sameRead read₁ read₂)
  cases same
  obtain ⟨target, slot⟩ := agreeOnName api named₁ named₂ id₁ id₂
  exact ⟨slot, target, rfl⟩

private theorem noUnmatchedHit {targets : Slice (Actor Id)} {contract : Contract}
    {ordinal slot target : Usize} {key : Slice U8} {ty otherTy : ast.Ty} {value : E}
    (read : reader.constant a contract ordinal = .ok (some (key, ty, value)))
    (absent : NoName targets key)
    (hit : ConstantAt reader api productsAPI a model products targets contract ordinal slot target otherTy) :
    False := by
  obtain ⟨otherKey, _, actor, _, otherRead, named, _, _, _⟩ := hit
  have same := Option.some.inj (sameRead read otherRead)
  cases same
  exact absent target actor named.1 named.2.1

/-- For the current owner, table slots and the matching declarations in the
scanned prefix correspond in both directions. Each slot comes from one
ordinal. This invariant is reset when the owner advances. -/
private structure Prefix (targets : Slice (Actor Id)) (contract : Contract)
    (owner stop : Usize) (table : Table) : Prop where
  read : ∀ i : Usize, i < stop →
    ConstantRead reader api productsAPI a model products targets contract i
  retained : ∀ (i slot target : Usize) ty, i < stop →
    ConstantAt reader api productsAPI a model products targets contract i slot target ty →
    Active table owner slot ⟨owner, target, ty⟩
  supplied : ∀ slot record, Active table owner slot record →
    ∃ i, i < stop ∧
      ConstantAt reader api productsAPI a model products targets contract i slot record.target record.ty
  unique : ∀ (i j slot target₁ target₂ : Usize) ty₁ ty₂, i < stop → j < stop →
    ConstantAt reader api productsAPI a model products targets contract i slot target₁ ty₁ →
    ConstantAt reader api productsAPI a model products targets contract j slot target₂ ty₂ →
    i = j

private theorem startPrefix (targets : Slice (Actor Id)) (contract : Contract)
    (owner : Usize) (table : Table) (old : Tags table (· < owner)) :
    Prefix reader api productsAPI a model products targets contract owner 0#usize table := by
  constructor
  · intro i h
    scalar_tac
  · intro i _ _ _ h
    scalar_tac
  · intro slot record h
    have before := old slot record h.1
    rw [h.2] at before
    exact False.elim (lt_irrefl _ before)
  · intro i _ _ _ _ _ _ h
    scalar_tac

private theorem advancePrefix {targets : Slice (Actor Id)} {contract : Contract}
    {owner i next : Usize} {old new : Table}
    (advance : next.val = i.val + 1)
    (scanned : Prefix reader api productsAPI a model products targets contract owner i old)
    (read : ConstantRead reader api productsAPI a model products targets contract i)
    (active : ∀ slot record, Active new owner slot record ↔
      Active old owner slot record ∨
        record.owner = owner ∧ ConstantAt reader api productsAPI a model products targets contract
          i slot record.target record.ty)
    (fresh : ∀ slot record target ty, Active old owner slot record →
      ConstantAt reader api productsAPI a model products targets contract i slot target ty → False) :
    Prefix reader api productsAPI a model products targets contract owner next new := by
  constructor
  · intro j lower
    by_cases same : j = i
    · exact same ▸ read
    · exact scanned.read j (by scalar_tac)
  · intro j slot target ty lower hit
    apply (active slot ⟨owner, target, ty⟩).mpr
    by_cases same : j = i
    · exact Or.inr ⟨rfl, same ▸ hit⟩
    · exact Or.inl (scanned.retained j slot target ty (by scalar_tac) hit)
  · intro slot record current
    rcases (active slot record).mp current with earlier | ⟨_, hit⟩
    · obtain ⟨j, before, hit⟩ := scanned.supplied slot record earlier
      exact ⟨j, by scalar_tac, hit⟩
    · exact ⟨i, by scalar_tac, hit⟩
  · intro j k slot target₁ target₂ ty₁ ty₂ beforeJ beforeK hit₁ hit₂
    by_cases sameJ : j = i
    · subst j
      by_cases sameK : k = i
      · exact sameK.symm
      · exact False.elim (fresh slot _ target₁ ty₁
          (scanned.retained k slot target₂ ty₂ (by scalar_tac) hit₂) hit₁)
    · have earlierJ := scanned.retained j slot target₁ ty₁ (by scalar_tac) hit₁
      by_cases sameK : k = i
      · exact False.elim (fresh slot _ target₂ ty₂ earlierJ (sameK ▸ hit₂))
      · exact scanned.unique j k slot target₁ target₂ ty₁ ty₂
          (by scalar_tac) (by scalar_tac) hit₁ hit₂

private theorem updateTable {old new : Table} {slot owner target : Usize} {ty : ast.Ty}
    {stored : Option Verified}
    (atSlot : old.val[slot.val]? = some stored)
    (h : old.update slot (some ⟨owner, target, ty⟩) = .ok new) :
    new.val[slot.val]? = some (some ⟨owner, target, ty⟩) ∧
    ∀ j : Usize, j ≠ slot → new.val[j.val]? = old.val[j.val]? := by
  have inside := (List.getElem?_eq_some_iff.mp atSlot).choose
  have eq := post h (Slice.update_spec old slot (some ⟨owner, target, ty⟩) inside)
  rw [eq, Slice.set_val_eq]
  refine ⟨by simp [inside], ?_⟩
  intro j different
  have ne : slot.val ≠ j.val := by
    intro eq
    exact different (UScalar.eq_of_val_eq eq.symm)
  simp [ne]

private theorem advanceNamed {targets : Slice (Actor Id)} {contract : Contract}
    {owner i next slot target : Usize} {old new : Table} {ty : ast.Ty}
    (advance : next.val = i.val + 1)
    (scanned : Prefix reader api productsAPI a model products targets contract owner i old)
    (tags : Tags old (· ≤ owner))
    (hit : ConstantAt reader api productsAPI a model products targets contract i slot target ty)
    (missing : check.fixed.verified_at old slot owner = .ok none)
    (updated : old.update slot (some ⟨owner, target, ty⟩) = .ok new) :
    Prefix reader api productsAPI a model products targets contract owner next new ∧
      Tags new (· ≤ owner) := by
  obtain ⟨key, value, actor, label, read, named, selected, targetRead, valueOK⟩ := hit
  have certified : ConstantAt reader api productsAPI a model products targets contract i slot target ty :=
    ⟨key, value, actor, label, read, named, selected, targetRead, valueOK⟩
  obtain ⟨stored, atSlot, absent⟩ := verifiedAt missing
  obtain ⟨atNew, unaffected⟩ := updateTable atSlot updated
  refine ⟨advancePrefix reader api productsAPI a model products advance scanned
    ⟨key, ty, value, read, Or.inr ⟨slot, target, certified⟩⟩ ?_ ?_, ?_⟩
  · intro j record
    by_cases same : j = slot
    · subst j
      constructor
      · intro h
        have eq : (⟨owner, target, ty⟩ : Verified) = record :=
          Option.some.inj (Option.some.inj (atNew.symm.trans h.1))
        subst record
        exact Or.inr ⟨rfl, certified⟩
      · intro h
        rcases h with earlier | ⟨own, other⟩
        · have impossible := (absent record).mpr earlier
          cases impossible
        · obtain ⟨_, targetEq, tyEq⟩ := agreeOnOrdinal reader api productsAPI a model products
            certified other
          cases record
          simp_all only [Active, and_true]
    · have sameActive : Active new owner j record ↔ Active old owner j record := by
        simp only [Active, unaffected j same]
      rw [sameActive]
      refine ⟨Or.inl, ?_⟩
      rintro (earlier | ⟨_, other⟩)
      · exact earlier
      · exact (same (agreeOnOrdinal reader api productsAPI a model products certified other).1.symm).elim
  · intro j record otherTarget otherTy earlier other
    have eq := (agreeOnOrdinal reader api productsAPI a model products certified other).1
    subst j
    have impossible := (absent record).mpr earlier
    cases impossible
  · intro j record atJ
    by_cases same : j = slot
    · subst j
      rw [atNew] at atJ
      have eq := Option.some.inj (Option.some.inj atJ)
      subst record
      exact le_refl _
    · exact tags j record ((unaffected j same).symm.trans atJ)

private theorem advanceUnnamed {targets : Slice (Actor Id)} {contract : Contract}
    {owner i next : Usize} {table : Table} {key : Slice U8} {ty : ast.Ty} {value : E}
    (advance : next.val = i.val + 1)
    (scanned : Prefix reader api productsAPI a model products targets contract owner i table)
    (read : reader.constant a contract i = .ok (some (key, ty, value)))
    (absent : NoName targets key) :
    Prefix reader api productsAPI a model products targets contract owner next table := by
  refine advancePrefix reader api productsAPI a model products advance scanned
    ⟨key, ty, value, read, Or.inl absent⟩ ?_ ?_
  · intro slot record
    refine ⟨Or.inl, ?_⟩
    rintro (earlier | ⟨_, hit⟩)
    · exact earlier
    · exact (noUnmatchedHit reader api productsAPI a model products read absent hit).elim
  · intro slot record target ty earlier hit
    exact noUnmatchedHit reader api productsAPI a model products read absent hit

private theorem constantsLoop (targets : Slice (Actor Id)) (contract : Contract)
    (owner count i : Usize) (table out : Table)
    (targetNames : ∀ (j : Usize) actor, targets.val[j.val]? = some actor →
      ActorNames api productsAPI model products j actor)
    (within : i ≤ count)
    (scanned : Prefix reader api productsAPI a model products targets contract owner i table)
    (tags : Tags table (· ≤ owner))
    (h : check.fixed.check_constants_loop reader api productsAPI a model products contract owner
      targets table count i = .ok (.Ok (), out)) :
    Prefix reader api productsAPI a model products targets contract owner count out ∧
      Tags out (· ≤ owner) := by
  rw [check.fixed.check_constants_loop.eq_def] at h
  split at h
  · rename_i inside
    obtain ⟨decl, read, h⟩ := bindOk h
    rcases decl with _ | ⟨key, ty, value⟩
    · simp at h
    dsimp only at h
    obtain ⟨selection, byName, h⟩ := bindOk h
    cases selection with
    | none =>
      obtain ⟨next, added, rest⟩ := bindOk h
      have advance := increment added
      have extended := advanceUnnamed reader api productsAPI a model products advance scanned read
        (lastNamed targets key none byName)
      exact constantsLoop targets contract owner count next table out targetNames
        (by scalar_tac) extended tags rest
    | some target =>
      obtain ⟨actor, targetIndex, h⟩ := bindOk h
      obtain ⟨selected, byId, h⟩ := bindOk h
      rcases selected with _ | slot
      · simp at h
      obtain ⟨declared, actorRead, h⟩ := bindOk h
      rcases declared with _ | ⟨readId, label⟩
      · simp at h
      dsimp only at h
      obtain ⟨valid, checkValue, h⟩ := bindOk h
      cases valid
      · simp at h
      obtain ⟨old, verified, h⟩ := bindOk h
      rcases old with _ | record
      · simp only [core.option.Option.is_some] at h
        obtain ⟨updated, wrote, h⟩ := bindOk h
        obtain ⟨next, added, rest⟩ := bindOk h
        have advance := increment added
        have atTarget := sliceIndex targetIndex
        obtain ⟨namedActor, named⟩ := lastNamed targets key (some target) byName
        have sameActor := Option.some.inj (atTarget.symm.trans named.1)
        subst namedActor
        obtain ⟨sourceLabel, _, _, sourceRead, _, _, _, _⟩ := targetNames target actor atTarget
        have sameId : actor.id = readId := congrArg Prod.fst (Option.some.inj (sameRead sourceRead actorRead))
        subst readId
        have slotSpec := firstId api.coremarkerCopyInst api.corecmpOrdInst.eqInst targets actor.id slot byId
        have hit : ConstantAt reader api productsAPI a model products targets contract i slot target ty :=
          ⟨key, value, actor, label, read, named, slotSpec, actorRead,
            Fixed.validConstant reader productsAPI a products label ty value checkValue⟩
        obtain ⟨extended, tagged⟩ := advanceNamed reader api productsAPI a model products
          advance scanned tags hit verified wrote
        exact constantsLoop targets contract owner count next updated out targetNames
          (by scalar_tac) extended tagged rest
      · simp [core.option.Option.is_some] at h
  · rename_i done
    have eq : table = out := congrArg Prod.snd (Result.ok_injective h)
    have complete : i = count := by scalar_tac
    subst out
    subst count
    exact ⟨scanned, tags⟩
termination_by count.val - i.val
decreasing_by all_goals scalar_tac

private theorem constantsAccepted (targets : Slice (Actor Id)) (contract : Contract)
    (owner : Usize) (table out : Table)
    (targetNames : ∀ (j : Usize) actor, targets.val[j.val]? = some actor →
      ActorNames api productsAPI model products j actor)
    (old : Tags table (· < owner))
    (h : check.fixed.check_constants reader api productsAPI a model products contract owner
      targets table = .ok (.Ok (), out)) :
    ∃ count, reader.constants_len a contract = .ok count ∧
      Prefix reader api productsAPI a model products targets contract owner count out ∧
      Tags out (· ≤ owner) := by
  unfold check.fixed.check_constants at h
  obtain ⟨count, readCount, h⟩ := bindOk h
  obtain ⟨scanned, tags⟩ := constantsLoop reader api productsAPI a model products targets contract
    owner count 0#usize table out targetNames (by scalar_tac)
    (startPrefix reader api productsAPI a model products targets contract owner table old)
    (fun slot record read => le_of_lt (old slot record read)) h
  exact ⟨count, readCount, scanned, tags⟩

private theorem checkedUse {targets : Slice (Actor Id)} {contract : Contract}
    {owner count slot : Usize} {table : Table} {record : Verified}
    {targetActor : Actor Id} {entry : Slice U8} {peer : Id}
    (countRead : reader.constants_len a contract = .ok count)
    (scanned : Prefix reader api productsAPI a model products targets contract owner count table)
    (peerSlot : FirstId api.corecmpOrdInst.eqInst targets peer slot)
    (active : Active table owner slot record)
    (targetRead : targets.val[record.target.val]? = some targetActor)
    (live : Fixed.LiveBinding reader a contract entry targetActor.local.deref
      targetActor.constant.deref record.ty) :
    FixedUse reader api productsAPI a model products targets contract entry peer := by
  obtain ⟨i, within, hit⟩ := scanned.supplied slot record active
  have original := hit
  obtain ⟨key, value, actor, label, read, named, idSlot, actorRead, script⟩ := hit
  have sameActor := Option.some.inj (targetRead.symm.trans named.1)
  subst actor
  have keyEq := named.2.1
  subst key
  refine ⟨slot, record.target, targetActor, label, record.ty, value, peerSlot, idSlot, named,
    actorRead, ⟨count, i, countRead, within, read, ?_⟩, script, live⟩
  intro j otherTy otherValue inside otherRead
  obtain ⟨key, ty, value, readJ, result⟩ := scanned.read j inside
  have same := Option.some.inj (sameRead readJ otherRead)
  cases same
  rcases result with absent | ⟨otherSlot, otherTarget, checkedOther⟩
  · exact (absent record.target targetActor targetRead rfl).elim
  · have originalOther := checkedOther
    obtain ⟨otherKey, _, otherActor, _, readOther, otherNamed, otherIdSlot, _, _⟩ := checkedOther
    have same := Option.some.inj (sameRead otherRead readOther)
    cases same
    obtain ⟨_, sameSlot⟩ := agreeOnName api named otherNamed idSlot otherIdSlot
    subst otherSlot
    exact scanned.unique j i slot otherTarget record.target otherTy record.ty inside within
      originalOther original

/-! ## Coverage of the entry, consume, and actor loops -/

private theorem noFixedUse (owner peer : Id)
    (h : check.fixed.needs_fixed_script api model owner peer = .ok (.Ok false)) :
    api.corecmpOrdInst.eqInst.partialEqInst.eq peer owner = .ok true ∨
    api.corecmpOrdInst.eqInst.partialEqInst.eq peer owner = .ok false ∧
      ∃ fields, api.physical_fields model peer = .ok (.Ok fields) ∧ fields ≠ 0#usize := by
  unfold check.fixed.needs_fixed_script at h
  obtain ⟨same, compared, h⟩ := bindOk h
  cases same with
  | true => exact Or.inl compared
  | false =>
    obtain ⟨layout, fieldsRead, h⟩ := bindOk h
    cases layout with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok fields =>
      have nonzero : fields ≠ 0#usize := by
        intro zero
        simp [zero, core.result.Result.Insts.CoreOpsTry.branch] at h
      exact Or.inr ⟨compared, fields, fieldsRead, nonzero⟩

private theorem consumeStep {targets : Slice (Actor Id)} {contract : Contract}
    {owner count entryIndex ordinal : Usize} {table : Table}
    (actor : Actor Id) (entry : Entry) (entryName : Slice U8) (inputs : Slice Input)
    (countRead : reader.constants_len a contract = .ok count)
    (scanned : Prefix reader api productsAPI a model products targets contract owner count table)
    (inputsRead : reader.SourceInst.inputs a entry = .ok inputs)
    (inside : ordinal < inputs.len)
    (h : check.fixed.check_entry_loop reader api a model contract owner targets table entryIndex
      entry actor entryName ordinal = .ok (.Ok ())) :
    Consume reader api productsAPI a model products targets contract actor.id entryName entryIndex ordinal ∧
    ∃ next : Usize, next.val = ordinal.val + 1 ∧
      check.fixed.check_entry_loop reader api a model contract owner targets table entryIndex
        entry actor entryName next = .ok (.Ok ()) := by
  rw [check.fixed.check_entry_loop.eq_def] at h
  simp only [inputsRead, bind_ok, inside, ite_true] at h
  obtain ⟨resolved, targetRead, h⟩ := bindOk h
  rcases resolved with _ | peer
  · simp at h
  obtain ⟨needed, needsRead, h⟩ := bindOk h
  cases needed with
  | Err error => simp at h
  | Ok needed =>
    cases needed with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h
      obtain ⟨next, added, rest⟩ := bindOk h
      refine ⟨⟨peer, targetRead, ?_⟩, next, increment added, rest⟩
      rcases noFixedUse api model actor.id peer needsRead with same | ⟨different, fields, read, nonzero⟩
      · exact Or.inl same
      · exact Or.inr ⟨different, fields, read, fun zero => (nonzero zero).elim⟩
    | true =>
      simp only [ite_true] at h
      obtain ⟨selected, byId, h⟩ := bindOk h
      rcases selected with _ | slot
      · simp at h
      obtain ⟨binding, verified, h⟩ := bindOk h
      rcases binding with _ | record
      · simp at h
      obtain ⟨targetActor, indexed, h⟩ := bindOk h
      obtain ⟨valid, bindingRead, h⟩ := bindOk h
      cases valid
      · simp at h
      simp only [ite_true] at h
      obtain ⟨next, added, rest⟩ := bindOk h
      obtain ⟨different, layout⟩ := Fixed.needsFixedScript api model actor.id peer needsRead
      obtain ⟨_, _, active⟩ := verifiedAt verified
      have peerSlot := firstId api.coremarkerCopyInst api.corecmpOrdInst.eqInst targets peer slot byId
      have live := Fixed.validBindingLive reader a contract entryName targetActor.constant.deref
        targetActor.local.deref record.ty bindingRead
      have used := checkedUse reader api productsAPI a model products countRead scanned
        peerSlot ((active record).mp rfl) (sliceIndex indexed) live
      exact ⟨⟨peer, targetRead, Or.inr ⟨different, 0#usize, layout, fun _ => used⟩⟩,
        next, increment added, rest⟩

private theorem entryAccepted {targets : Slice (Actor Id)} {contract : Contract}
    {owner count entryIndex : Usize} {table : Table} {actor : Actor Id} (entry : Entry)
    (ownerAt : targets.val[owner.val]? = some actor)
    (countRead : reader.constants_len a contract = .ok count)
    (scanned : Prefix reader api productsAPI a model products targets contract owner count table)
    (h : check.fixed.check_entry reader api a model contract owner targets table (entryIndex, entry) =
      .ok (.Ok ())) :
    ∃ entryName inputs, reader.SourceInst.entry_name a entry = .ok entryName ∧
      reader.SourceInst.inputs a entry = .ok inputs ∧
      ∀ ordinal : Usize, ordinal < inputs.len →
        Consume reader api productsAPI a model products targets contract actor.id entryName entryIndex ordinal := by
  unfold check.fixed.check_entry at h
  obtain ⟨readActor, ownerRead, h⟩ := bindOk h
  have eq := Option.some.inj ((sliceIndex ownerRead).symm.trans ownerAt)
  subst readActor
  obtain ⟨entryName, entryRead, h⟩ := bindOk h
  have readInputs : ∃ inputs, reader.SourceInst.inputs a entry = .ok inputs := by
    rw [check.fixed.check_entry_loop.eq_def] at h
    obtain ⟨inputs, read, _⟩ := bindOk h
    exact ⟨inputs, read⟩
  obtain ⟨inputs, inputsRead⟩ := readInputs
  refine ⟨entryName, inputs, entryRead, inputsRead, ?_⟩
  intro ordinal inside
  apply coverRange inputs.len
    (fun (_ : Unit) i => check.fixed.check_entry_loop reader api a model contract owner
      targets table entryIndex entry actor entryName i = .ok (.Ok ())) _ ?_
    () 0#usize ordinal (by scalar_tac) inside h
  intro _ i live accepted
  obtain ⟨current, next, advance, rest⟩ := consumeStep reader api productsAPI a model products
    actor entry entryName inputs countRead scanned inputsRead live accepted
  exact ⟨current, (), next, advance, rest⟩

private theorem entriesAccepted {targets : Slice (Actor Id)} {contract : Contract}
    {owner count : Usize} {table : Table} {actor : Actor Id}
    (ownerAt : targets.val[owner.val]? = some actor)
    (countRead : reader.constants_len a contract = .ok count)
    (scanned : Prefix reader api productsAPI a model products targets contract owner count table)
    (h : check.fixed.check_entries reader api a model contract owner targets table = .ok (.Ok ())) :
    Entries reader api productsAPI a model products targets contract actor.id := by
  unfold check.fixed.check_entries at h
  obtain ⟨readActor, index, h⟩ := bindOk h
  have eq := Option.some.inj ((sliceIndex index).symm.trans ownerAt)
  subst readActor
  obtain ⟨result, entriesRead, h⟩ := bindOk h
  cases result with
  | Err error => simp at h
  | Ok entries =>
    refine ⟨entries, entriesRead, ?_⟩
    intro j inside
    apply coverRange entries.len
      (fun (_ : Unit) i => check.fixed.check_entries_loop reader api a model contract owner targets table
        entries i = .ok (.Ok ())) _ ?_ () 0#usize j (by scalar_tac) inside h
    intro _ i here accepted
    rw [check.fixed.check_entries_loop.eq_def] at accepted
    simp only [here, ite_true] at accepted
    obtain ⟨entry, read, accepted⟩ := bindOk accepted
    obtain ⟨result, checked, accepted⟩ := bindOk accepted
    cases result with
    | Err error => simp at accepted
    | Ok success =>
      cases success
      obtain ⟨next, added, rest⟩ := bindOk accepted
      obtain ⟨entryName, inputs, entryRead, inputsRead, consumes⟩ :=
        entryAccepted reader api productsAPI a model products entry ownerAt countRead scanned checked
      exact ⟨⟨entry, entryName, inputs, sliceIndex read, entryRead, inputsRead, consumes⟩,
        (), next, increment added, rest⟩

private theorem actorAccepted (targets : Slice (Actor Id)) (owner : Usize) (table out : Table)
    (old : Tags table (· < owner))
    (targetNames : ∀ (j : Usize) actor, targets.val[j.val]? = some actor →
      ActorNames api productsAPI model products j actor)
    (h : check.fixed.check_actor reader api contracts productsAPI a model compiled products
      targets owner table = .ok (.Ok (), out)) :
    Tags out (· ≤ owner) ∧ ∃ actor contract,
      targets.val[owner.val]? = some actor ∧
      contracts.contract compiled actor.id = .ok (.Ok contract) ∧
      Constants reader api productsAPI a model products targets contract ∧
      Entries reader api productsAPI a model products targets contract actor.id := by
  unfold check.fixed.check_actor at h
  obtain ⟨actor, targetRead, h⟩ := bindOk h
  obtain ⟨found, contractRead, h⟩ := bindOk h
  cases found with
  | Err error => simp at h
  | Ok contract =>
    obtain ⟨⟨result, checkedTable⟩, constantsCheck, h⟩ := bindOk h
    cases result with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok success =>
      cases success
      simp [core.result.Result.Insts.CoreOpsTry.branch] at h
      obtain ⟨result, entriesCheck, h⟩ := bindOk h
      have eq := Result.ok_injective h
      cases eq
      obtain ⟨count, countRead, scanned, tags⟩ := constantsAccepted reader api productsAPI a model products
        targets contract owner table out targetNames old constantsCheck
      have entries := entriesAccepted reader api productsAPI a model products (sliceIndex targetRead)
        countRead scanned entriesCheck
      exact ⟨tags, actor, contract, sliceIndex targetRead, contractRead,
        ⟨count, countRead, scanned.read, scanned.unique⟩, entries⟩

/-- Success of the extracted whole-program fixed-script gate supplies every
reader-relative obligation in Covers. -/
theorem sound
    (h : check.fixed.check reader api contracts productsAPI a model compiled products = .ok (.Ok ())) :
    Covers reader api contracts productsAPI a model compiled products := by
  unfold check.fixed.check at h
  obtain ⟨selected, targetRead, h⟩ := bindOk h
  cases selected with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok targets =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨table, initialized, h⟩ := bindOk h
    obtain ⟨app, appRead, count, targetNames⟩ := readActors api productsAPI model products targets targetRead
    have initVal := emptyTableLoop targets.len 0#usize _ table rfl (by scalar_tac) initialized
    refine ⟨app, targets.deref, appRead, count, ?_⟩
    intro k inside
    let Accepts (table : alloc.vec.Vec (Option Verified)) (i : Usize) : Prop :=
      Tags table.slice (· < i) ∧
      check.fixed.check_loop reader api contracts productsAPI a model compiled products
        targets table i = .ok (.Ok ())
    have initTags : Tags table.slice (· < 0#usize) := by
      intro slot record impossible
      change table.val[slot.val]? = some (some record) at impossible
      rw [initVal, List.getElem?_replicate] at impossible
      split at impossible <;> cases impossible
    have lengthEq : targets.len = targets.deref.len := by
      apply UScalar.eq_of_val_eq
      simp [alloc.vec.Vec.deref, Slice.from_val]
    apply coverRange targets.len Accepts _ ?_ table 0#usize k (by scalar_tac)
      (by rwa [lengthEq, count]) ⟨initTags, h⟩
    have targetNamesSlice (j : Usize) (actor : Actor Id)
        (atJ : targets.deref.val[j.val]? = some actor) :=
      targetNames j actor (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using atJ)
    intro table i live accepted
    obtain ⟨tags, accepted⟩ := accepted
    rw [check.fixed.check_loop.eq_def] at accepted
    simp only [live, ite_true, lift, bind_ok] at accepted
    obtain ⟨⟨result, updated⟩, actorCheck, accepted⟩ := bindOk accepted
    cases result with
    | Err error => simp at accepted
    | Ok success =>
      cases success
      obtain ⟨next, added, rest⟩ := bindOk accepted
      have advance := increment added
      obtain ⟨newTags, actor, contract, atI, retained, constants, entries⟩ :=
        actorAccepted reader api contracts productsAPI a model compiled products targets.deref
          i table.slice updated tags targetNamesSlice actorCheck
      refine ⟨⟨actor, contract, atI, targetNamesSlice i actor atI, retained, constants, entries⟩,
        _, next, advance, ?_, rest⟩
      intro slot record atSlot
      have bound := newTags slot record atSlot
      scalar_tac

end FixedProgram
