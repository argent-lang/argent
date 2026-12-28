import Routes
import RouteSpec

open Aeneas Aeneas.Std Aeneas.Std.WP Validator ReaderProof

namespace RouteProgram

/-! ## Proofs -/

private theorem afterIncrement {i next : Usize}
    (step : (i + 1#usize : Result Usize) = .ok next) : next.val = i.val + 1 := by
  have arithmetic := UScalar.add_equiv i (1#usize)
  rw [step] at arithmetic
  simpa using arithmetic.2.1

/-- Every live position of an accepted scan satisfies its step obligation. -/
private theorem coverRange (stop : Nat) (accepted covered : Usize → Prop)
    (step : ∀ i : Usize, i.val < stop → accepted i →
      covered i ∧ ∃ next : Usize, next.val = i.val + 1 ∧ accepted next)
    (i k : Usize) (le : i.val ≤ k.val) (lt : k.val < stop) (ok : accepted i) : covered k := by
  generalize distance : k.val - i.val = n
  induction n generalizing i with
  | zero =>
    have eq : i = k := UScalar.eq_of_val_eq (by omega)
    exact eq ▸ (step i (by omega) ok).1
  | succ n ih =>
    obtain ⟨_, next, advance, rest⟩ := step i (by omega) ok
    exact ih next (by omega) rest (by omega)

private theorem byteEqIff {left right : Slice U8} {b : Bool}
    (read : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 left right = .ok b) :
    b = true ↔ left = right := by
  have specification := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8
    left right (fun _ _ => by simp [spec_ok])
  simpa only [read, spec_ok] using specification

private theorem byteNeFalse {left right : Slice U8}
    (read : core.cmp.impls.PartialEqShared.ne
      (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) left right = .ok false) :
    left = right := by
  change (do
    let same ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 left right
    Result.ok (!same)) = .ok false at read
  obtain ⟨same, compared, negated⟩ := bindOk read
  exact (byteEqIff compared).mp (by simpa using negated)

private theorem guardTrue {α ε : Type*} {b : Bool} {bad : ε} {x : α}
    {rest : Result (core.result.Result α ε)}
    (accepted : (if b then rest else .ok (.Err bad)) = .ok (.Ok x)) :
    b = true ∧ rest = .ok (.Ok x) := by
  cases b <;> simp_all

private theorem guardFalse {α ε : Type*} {b : Bool} {bad : ε} {x : α}
    {rest : Result (core.result.Result α ε)}
    (accepted : (if b then .ok (.Err bad) else rest) = .ok (.Ok x)) :
    b = false ∧ rest = .ok (.Ok x) := by
  cases b <;> simp_all

private theorem sameVariants {L R : Type*}
    (leftReader : core.convert.AsRef L (Slice U8))
    (rightReader : core.convert.AsRef R (Slice U8)) (left : Slice L) (right : Slice R)
    (accepted : check.routes.same_variants leftReader rightReader left right = .ok true) :
    SameNames leftReader rightReader left right := by
  unfold check.routes.same_variants at accepted
  dsimp only at accepted
  split at accepted
  · simp at accepted
  · rename_i sameLength
    have sameLength : left.val.length = right.val.length := by
      simpa using sameLength
    refine ⟨sameLength, ?_⟩
    intro k hk
    let pos := Usize.ofNatCore k (Nat.lt_trans hk left.len.hBounds)
    change ∃ bytes, NameAt leftReader left pos.val bytes ∧ NameAt rightReader right pos.val bytes
    apply coverRange left.val.length
      (fun i => check.routes.same_variants_loop leftReader rightReader left right i = .ok true)
      (fun i => ∃ bytes, NameAt leftReader left i.val bytes ∧ NameAt rightReader right i.val bytes)
      ?_ 0#usize pos (by simp) (by simpa [pos, Usize.ofNatCore_val_eq] using hk) accepted
    intro i hi h
    rw [check.routes.same_variants_loop.eq_1, ite_eq_left (show i < left.len from hi)] at h
    obtain ⟨l, readL, h⟩ := bindOk h
    obtain ⟨nameL, readNameL, h⟩ := bindOk h
    obtain ⟨r, readR, h⟩ := bindOk h
    obtain ⟨nameR, readNameR, h⟩ := bindOk h
    obtain ⟨different, compared, h⟩ := bindOk h
    cases different with
    | true => simp at h
    | false =>
      obtain ⟨next, step, h⟩ := bindOk h
      have eq := byteNeFalse compared
      exact ⟨⟨nameL, ⟨l, sliceIndex readL, readNameL⟩, ⟨r, sliceIndex readR, eq ▸ readNameR⟩⟩,
        next, afterIncrement step, h⟩

private theorem sameFixedActor (left right : Option (Slice U8))
    (accepted : check.routes.same_fixed_actor left right = .ok true) :
    left = right := by
  unfold check.routes.same_fixed_actor at accepted
  cases left <;> cases right <;> simp_all
  exact byteEq _ _ accepted

private theorem firstSilEntryFrom
    (reader : ast.Program A F C Decl Input Output Auth Route Stmt Expr) (a : A)
    (funcs : Slice F) (entryName : Slice U8) (target : F) (i : Usize)
    (accepted : check.routes.sil_entry_loop reader a funcs entryName i = .ok (some target)) :
    ∃ k : Nat, i.val ≤ k ∧ funcs.val[k]? = some target ∧
      reader.entrypoint a target = .ok true ∧ reader.func_name a target = .ok entryName ∧
      ∀ j, i.val ≤ j → j < k → ∀ other, funcs.val[j]? = some other →
        reader.entrypoint a other = .ok false ∨
          reader.entrypoint a other = .ok true ∧
            ∃ otherName, reader.func_name a other = .ok otherName ∧ otherName ≠ entryName := by
  rw [check.routes.sil_entry_loop.eq_1] at accepted
  split at accepted
  · rename_i live
    have hi : i.val < funcs.val.length := live
    obtain ⟨f, read, h⟩ := bindOk accepted
    obtain ⟨entrypoint, flag, h⟩ := bindOk h
    have advance
        (skipped : reader.entrypoint a f = .ok false ∨
          reader.entrypoint a f = .ok true ∧
            ∃ otherName, reader.func_name a f = .ok otherName ∧ otherName ≠ entryName)
        (h : (do let next : Usize ← i + 1#usize
                 check.routes.sil_entry_loop reader a funcs entryName next : Result (Option F)) =
          .ok (some target)) :
        ∃ k : Nat, i.val ≤ k ∧ funcs.val[k]? = some target ∧
          reader.entrypoint a target = .ok true ∧ reader.func_name a target = .ok entryName ∧
          ∀ j, i.val ≤ j → j < k → ∀ other, funcs.val[j]? = some other →
            reader.entrypoint a other = .ok false ∨
              reader.entrypoint a other = .ok true ∧
                ∃ otherName, reader.func_name a other = .ok otherName ∧ otherName ≠ entryName := by
      obtain ⟨next, added, rest⟩ := bindOk h
      have advanced := afterIncrement added
      obtain ⟨k, lower, atIndex, isEntry, named, before⟩ :=
        firstSilEntryFrom reader a funcs entryName target next rest
      refine ⟨k, by omega, atIndex, isEntry, named, ?_⟩
      intro j hj bound other readOther
      by_cases here : j = i.val
      · subst j
        have eq := Option.some.inj (readOther.symm.trans (sliceIndex read))
        simpa [eq] using skipped
      · exact before j (by omega) bound other readOther
    cases entrypoint with
    | false => exact advance (.inl flag) h
    | true =>
      obtain ⟨actual, readName, h⟩ := bindOk h
      obtain ⟨same, compared, h⟩ := bindOk h
      cases same with
      | false =>
        have diff : actual ≠ entryName := fun eq => Bool.noConfusion ((byteEqIff compared).mpr eq)
        exact advance (.inr ⟨flag, actual, readName, diff⟩) h
      | true =>
        have eq := Option.some.inj (Result.ok_injective h)
        subst target
        exact ⟨i.val, Nat.le_refl _, sliceIndex read, flag,
          (byteEq _ _ compared) ▸ readName, by omega⟩
  · simp at accepted
termination_by funcs.val.length - i.val
decreasing_by omega

private theorem firstSilEntry
    (reader : ast.Program A F C Decl Input Output Auth Route Stmt Expr) (a : A)
    (funcs : Slice F) (entryName : Slice U8) (target : F)
    (accepted : check.routes.sil_entry reader a funcs entryName = .ok (some target)) :
    FirstSilEntry reader a funcs entryName target := by
  obtain ⟨i, _, atIndex, entrypoint, named, before⟩ :=
    firstSilEntryFrom reader a funcs entryName target 0#usize accepted
  exact ⟨i, atIndex, entrypoint, named, fun j hj => before j (by simp) hj⟩

section
variable {T N Emitted RawSlot Role : Type*}
variable (artifactReader : check.routes.RouteArtifact T N Emitted RawSlot Role) (artifact : T)

private theorem firstReceiptFrom (emitted : Emitted) (count : Usize) (selectorName : Slice U8)
    (receipt : check.routes.Selector N) (i : Usize)
    (readCount : artifactReader.selector_count artifact emitted = .ok count)
    (accepted : check.routes.receipt_loop artifactReader artifact emitted selectorName i =
      .ok (some receipt)) :
    ∃ k : Usize, i.val ≤ k.val ∧ k.val < count.val ∧
      artifactReader.selector artifact emitted k = .ok receipt ∧ receipt.name = selectorName ∧
      ∀ j : Usize, i.val ≤ j.val → j.val < k.val → ∃ other,
        artifactReader.selector artifact emitted j = .ok other ∧ other.name ≠ selectorName := by
  rw [check.routes.receipt_loop.eq_1, readCount, bind_ok] at accepted
  split at accepted
  · rename_i live
    have hi : i.val < count.val := live
    obtain ⟨read, atIndex, h⟩ := bindOk accepted
    obtain ⟨same, compared, h⟩ := bindOk h
    cases same with
    | true =>
      have eq := Option.some.inj (Result.ok_injective h)
      subst receipt
      exact ⟨i, Nat.le_refl _, hi, atIndex, byteEq _ _ compared, by omega⟩
    | false =>
      obtain ⟨next, added, rest⟩ := bindOk h
      have advanced := afterIncrement added
      obtain ⟨k, lower, upper, result, named, before⟩ :=
        firstReceiptFrom emitted count selectorName receipt next readCount rest
      refine ⟨k, by omega, upper, result, named, ?_⟩
      intro j hj bound
      by_cases here : j = i
      · subst j
        exact ⟨read, atIndex, fun eq => Bool.noConfusion ((byteEqIff compared).mpr eq)⟩
      · have different : j.val ≠ i.val := fun eq => here (UScalar.eq_of_val_eq eq)
        exact before j (by omega) bound
  · simp at accepted
termination_by count.val - i.val
decreasing_by omega

private theorem firstTableRoleFrom (roles : Slice Role) (field : Slice U8) (contracts : Slice N)
    (i : Usize)
    (accepted : check.routes.table_contracts_loop artifactReader artifact roles field i =
      .ok (some contracts)) :
    ∃ k : Nat, i.val ≤ k ∧ ∃ item role, roles.val[k]? = some item ∧
      artifactReader.field_role artifact item = .ok role ∧ role.name = field ∧
      role.table_contracts = some contracts ∧
      ∀ j, i.val ≤ j → j < k → ∃ other earlier, roles.val[j]? = some other ∧
        artifactReader.field_role artifact other = .ok earlier ∧ earlier.name ≠ field := by
  rw [check.routes.table_contracts_loop.eq_1] at accepted
  split at accepted
  · rename_i live
    have hi : i.val < roles.val.length := live
    obtain ⟨item, atIndex, h⟩ := bindOk accepted
    obtain ⟨role, readRole, h⟩ := bindOk h
    obtain ⟨same, compared, h⟩ := bindOk h
    cases same with
    | true =>
      exact ⟨i.val, Nat.le_refl _, item, role, sliceIndex atIndex, readRole,
        byteEq _ _ compared, Result.ok_injective h, by omega⟩
    | false =>
      obtain ⟨next, added, rest⟩ := bindOk h
      have advanced := afterIncrement added
      obtain ⟨k, lower, chosen, selected, indexed, read, named, listed, before⟩ :=
        firstTableRoleFrom roles field contracts next rest
      refine ⟨k, by omega, chosen, selected, indexed, read, named, listed, ?_⟩
      intro j hj bound
      by_cases here : j = i.val
      · subst j
        exact ⟨item, role, sliceIndex atIndex, readRole,
          fun eq => Bool.noConfusion ((byteEqIff compared).mpr eq)⟩
      · exact before j (by omega) bound
  · simp at accepted
termination_by roles.val.length - i.val
decreasing_by omega

private theorem firstTableRole (roles : Slice Role) (field : Slice U8) (contracts : Slice N)
    (accepted : check.routes.table_contracts artifactReader artifact roles field =
      .ok (some contracts)) :
    FirstTableRole artifactReader artifact roles field contracts := by
  obtain ⟨i, _, item, role, indexed, read, named, listed, before⟩ :=
    firstTableRoleFrom artifactReader artifact roles field contracts 0#usize accepted
  exact ⟨i, item, role, indexed, read, named, listed, fun j hj => before j (by simp) hj⟩

private theorem containsActorFrom (nameReader : core.convert.AsRef N (Slice U8))
    (actors : Slice N) (owner : Slice U8) (i : Usize) (b : Bool)
    (accepted : check.routes.contains_actor_loop nameReader actors owner i = .ok b) :
    b = true ↔ ∃ k : Nat, i.val ≤ k ∧ NameAt nameReader actors k owner := by
  rw [check.routes.contains_actor_loop.eq_1] at accepted
  split at accepted
  · rename_i live
    have hi : i.val < actors.val.length := live
    obtain ⟨item, atIndex, h⟩ := bindOk accepted
    obtain ⟨bytes, readName, h⟩ := bindOk h
    obtain ⟨same, compared, h⟩ := bindOk h
    cases same with
    | true =>
      have eq := byteEq _ _ compared
      exact ⟨fun _ => ⟨i.val, Nat.le_refl _, item, sliceIndex atIndex, eq ▸ readName⟩,
        fun _ => (Result.ok_injective h).symm⟩
    | false =>
      obtain ⟨next, added, rest⟩ := bindOk h
      have advanced := afterIncrement added
      rw [containsActorFrom nameReader actors owner next b rest]
      constructor
      · rintro ⟨k, lower, read⟩
        exact ⟨k, by omega, read⟩
      · rintro ⟨k, lower, item', indexed, read⟩
        refine ⟨k, ?_, item', indexed, read⟩
        by_contra! upper
        have eq : k = i.val := by omega
        subst k
        have sameItem := Option.some.inj (indexed.symm.trans (sliceIndex atIndex))
        subst item'
        have sameName := Result.ok_injective (readName.symm.trans read)
        exact Bool.noConfusion ((byteEqIff compared).mpr sameName)
  · rename_i done
    have done : ¬ i.val < actors.val.length := done
    have eq := (Result.ok_injective accepted).symm
    subst b
    simp only [Bool.false_eq_true, false_iff, not_exists]
    rintro k ⟨lower, item, indexed, _⟩
    have ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp indexed
    omega
termination_by actors.val.length - i.val
decreasing_by omega

private theorem uniqueFamilyFrom (owner : Slice U8) (chosen count i : Usize)
    (found : Option Usize)
    (readCount : artifactReader.family_count artifact = .ok count)
    (earlier : ∀ k : Usize, k.val < i.val → k.val < count.val →
      ∃ family, artifactReader.family artifact k = .ok family ∧
        ((∃ j : Nat, NameAt artifactReader.coreconvertAsRefSelf_NameSliceU8Inst
          family.actors j owner) ↔ found = some k))
    (liveFound : ∀ k : Usize, found = some k → k.val < i.val ∧ k.val < count.val)
    (accepted : check.routes.owner_family_loop artifactReader artifact owner found i =
      .ok (some chosen)) :
    chosen.val < count.val ∧
      ∀ k : Usize, k.val < count.val → ∃ family, artifactReader.family artifact k = .ok family ∧
        ((∃ j : Nat, NameAt artifactReader.coreconvertAsRefSelf_NameSliceU8Inst
          family.actors j owner) ↔ k = chosen) := by
  rw [check.routes.owner_family_loop.eq_1, readCount, bind_ok] at accepted
  split at accepted
  · rename_i live
    have hi : i.val < count.val := live
    obtain ⟨family, readFamily, h⟩ := bindOk accepted
    obtain ⟨contains, tested, h⟩ := bindOk h
    have member : contains = true ↔ ∃ j : Nat,
        NameAt artifactReader.coreconvertAsRefSelf_NameSliceU8Inst family.actors j owner := by
      simpa using containsActorFrom artifactReader.coreconvertAsRefSelf_NameSliceU8Inst
        family.actors owner 0#usize contains tested
    cases contains with
    | false =>
      obtain ⟨next, added, rest⟩ := bindOk h
      have advanced := afterIncrement added
      apply uniqueFamilyFrom owner chosen count next found readCount ?_ ?_ rest
      · intro k hk bound
        by_cases here : k = i
        · subst k
          refine ⟨family, readFamily, ?_⟩
          have different : found ≠ some i := fun eq => by have := (liveFound i eq).1; omega
          simp [← member, different]
        · have ne : k.val ≠ i.val := fun eq => here (UScalar.eq_of_val_eq eq)
          exact earlier k (by omega) bound
      · intro k eq
        obtain ⟨lower, upper⟩ := liveFound k eq
        exact ⟨by omega, upper⟩
    | true =>
      cases found with
      | some old => simp [core.option.Option.is_some] at h
      | none =>
        simp only [core.option.Option.is_some, ↓reduceIte] at h
        obtain ⟨next, added, rest⟩ := bindOk h
        have advanced := afterIncrement added
        apply uniqueFamilyFrom owner chosen count next (some i) readCount ?_ ?_ rest
        · intro k hk bound
          by_cases here : k = i
          · subst k
            exact ⟨family, readFamily, by simp [← member]⟩
          · have ne : k.val ≠ i.val := fun eq => here (UScalar.eq_of_val_eq eq)
            obtain ⟨other, read, absent⟩ := earlier k (by omega) bound
            exact ⟨other, read, by simpa [here, Ne.symm here] using absent⟩
        · intro k eq
          obtain rfl := Option.some.inj eq
          exact ⟨by omega, hi⟩
  · rename_i done
    have done : ¬ i.val < count.val := done
    have eq : found = some chosen := Result.ok_injective accepted
    refine ⟨(liveFound chosen eq).2, ?_⟩
    intro k hk
    obtain ⟨family, read, membership⟩ := earlier k (by omega) hk
    exact ⟨family, read, by simpa [eq, eq_comm] using membership⟩
termination_by count.val - i.val
decreasing_by all_goals omega

private theorem uniqueFamily (owner : Slice U8) (chosen : Usize) (family : check.routes.Family N)
    (accepted : check.routes.owner_family artifactReader artifact owner = .ok (some chosen))
    (readFamily : artifactReader.family artifact chosen = .ok family) :
    UniqueFamily artifactReader artifact owner chosen family := by
  change check.routes.owner_family_loop artifactReader artifact owner none 0#usize =
    .ok (some chosen) at accepted
  rw [check.routes.owner_family_loop.eq_1] at accepted
  obtain ⟨count, readCount, _⟩ := bindOk accepted
  rw [← check.routes.owner_family_loop.eq_1] at accepted
  obtain ⟨bound, covered⟩ := uniqueFamilyFrom artifactReader artifact owner chosen count 0#usize
    none readCount (by simp) (by simp) accepted
  exact ⟨count, readCount, bound, readFamily, covered⟩

end

private theorem appended {X : Type*} {acc next : alloc.vec.Vec X} {item : X}
    (pushed : alloc.vec.Vec.push acc item = .ok next)
    (room : acc.val.length < Usize.max) : next.val = acc.val ++ [item] := by
  have spec := alloc.vec.Vec.push_spec acc item room
  simpa only [pushed, spec_ok] using spec

/-- A successful constructor keeps the elements already justified by its
invariant, appends one justified element per iteration, and stops at the
specified size. -/
private theorem collectRange {X : Type*} (stop : Nat) (out : alloc.vec.Vec X)
    (accepted : alloc.vec.Vec X → Usize → Prop) (atPosition : Nat → X → Prop)
    (step : ∀ acc (i : Usize), acc.val.length = i.val → i.val < stop → accepted acc i →
      ∃ (item : X) (nextAcc : alloc.vec.Vec X) (next : Usize), atPosition i.val item ∧ nextAcc.val = acc.val ++ [item] ∧
        next.val = i.val + 1 ∧ accepted nextAcc next)
    (done : ∀ acc (i : Usize), stop ≤ i.val → accepted acc i → out = acc)
    (acc : alloc.vec.Vec X) (i : Usize) (size : acc.val.length = i.val) (upper : i.val ≤ stop)
    (covered : ∀ j < i.val, ∃ item, acc.val[j]? = some item ∧ atPosition j item)
    (ok : accepted acc i) :
    Enumerates stop (alloc.vec.Vec.deref out) atPosition := by
  by_cases live : i.val < stop
  · obtain ⟨item, nextAcc, next, observed, addItem, advanced, rest⟩ := step acc i size live ok
    apply collectRange stop out accepted atPosition step done nextAcc next ?_ (by omega) ?_ rest
    · simp [addItem, size, advanced]
    · intro j hj
      by_cases before : j < i.val
      · obtain ⟨previous, indexed, read⟩ := covered j before
        refine ⟨previous, ?_, read⟩
        rwa [addItem, List.getElem?_append_left (by omega)]
      · have eq : j = i.val := by omega
        subst j
        refine ⟨item, ?_, observed⟩
        rw [addItem, List.getElem?_append_right (show acc.val.length ≤ i.val by omega)]
        simp [size]
  · have eq := done acc i (by omega) ok
    subst out
    simp only [Enumerates, alloc.vec.Vec.deref, Slice.from_val]
    exact ⟨by omega, fun j hj => covered j (by omega)⟩
termination_by stop - i.val
decreasing_by omega

section
variable {T N Emitted RawSlot Role : Type*}
variable (artifactReader : check.routes.RouteArtifact T N Emitted RawSlot Role) (artifact : T)

private theorem tableSlots (contracts : Slice N) (entries : Slice RawSlot)
    (slots : alloc.vec.Vec routes.Slot)
    (accepted : check.routes.table_slots artifactReader artifact contracts entries = .ok (some slots)) :
    Enumerates (min contracts.val.length entries.val.length) (alloc.vec.Vec.deref slots)
      (SlotAt artifactReader artifact contracts entries) := by
  apply collectRange _ slots (fun acc i =>
    check.routes.table_slots_loop artifactReader artifact contracts entries acc i = .ok (some slots))
    _ ?_ ?_ (alloc.vec.Vec.new _) 0#usize (by simp) (by simp) (by simp) accepted
  · intro acc i size hi h
    have inContracts : i.val < contracts.val.length := by omega
    have inEntries : i.val < entries.val.length := by omega
    rw [check.routes.table_slots_loop.eq_1, ite_eq_left (show i < contracts.len from inContracts),
      ite_eq_left (show i < entries.len from inEntries)] at h
    obtain ⟨contract, contractAt, h⟩ := bindOk h
    obtain ⟨bytes, nameRead, h⟩ := bindOk h
    obtain ⟨actor, lookup, h⟩ := bindOk h
    cases actor with
    | none => simp at h
    | some ordinal =>
      obtain ⟨slot, slotRead, h⟩ := bindOk h
      obtain ⟨offset, offsetRead, h⟩ := bindOk h
      obtain ⟨nextAcc, push, h⟩ := bindOk h
      obtain ⟨next, added, h⟩ := bindOk h
      have max := contracts.property
      exact ⟨⟨ordinal, offset⟩, nextAcc, next,
        ⟨bytes, slot, ⟨contract, sliceIndex contractAt, nameRead⟩,
          Routes.actorName artifactReader artifact bytes ordinal lookup,
          sliceIndex slotRead, offsetRead⟩,
        appended push (by omega), afterIncrement added, h⟩
  · intro acc i upper h
    rw [check.routes.table_slots_loop.eq_1] at h
    by_cases inContracts : i.val < contracts.val.length
    · rw [ite_eq_left (show i < contracts.len from inContracts),
        ite_eq_right (show ¬ i < entries.len from by
          change ¬ i.val < entries.val.length
          omega)] at h
      exact (Option.some.inj (Result.ok_injective h)).symm
    · rw [ite_eq_right (show ¬ i < contracts.len from inContracts)] at h
      exact (Option.some.inj (Result.ok_injective h)).symm

private theorem actorOrdinals (nameReader : core.convert.AsRef SrcName (Slice U8))
    (variants : Slice SrcName) (ordinals : alloc.vec.Vec Usize)
    (accepted : check.routes.actor_ordinals artifactReader nameReader artifact variants =
      .ok (some ordinals)) :
    Enumerates variants.val.length (alloc.vec.Vec.deref ordinals)
      (VariantAt artifactReader artifact nameReader variants) := by
  apply collectRange _ ordinals (fun acc i =>
    check.routes.actor_ordinals_loop artifactReader nameReader artifact variants acc i =
      .ok (some ordinals)) _ ?_ ?_ (alloc.vec.Vec.new _) 0#usize (by simp) (by simp) (by simp) accepted
  · intro acc i size hi h
    rw [check.routes.actor_ordinals_loop.eq_1, ite_eq_left (show i < variants.len from hi)] at h
    obtain ⟨variant, variantAt, h⟩ := bindOk h
    obtain ⟨bytes, nameRead, h⟩ := bindOk h
    obtain ⟨actor, lookup, h⟩ := bindOk h
    cases actor with
    | none => simp at h
    | some ordinal =>
      obtain ⟨nextAcc, push, h⟩ := bindOk h
      obtain ⟨next, added, h⟩ := bindOk h
      have max := variants.property
      exact ⟨ordinal, nextAcc, next, ⟨bytes, ⟨variant, sliceIndex variantAt, nameRead⟩,
        Routes.actorName artifactReader artifact bytes ordinal lookup⟩,
        appended push (by omega), afterIncrement added, h⟩
  · intro acc i upper h
    rw [check.routes.actor_ordinals_loop.eq_1, ite_eq_right (show ¬ i < variants.len from by
      change ¬ i.val < variants.val.length
      omega)] at h
    exact (Option.some.inj (Result.ok_injective h)).symm

/-- Connect the selector's checked ordinal prefix to the name bytes and raw
offsets used by the artifact. The ordinal map is shared between both scans. -/
theorem namedTablePrefix (nameReader : core.convert.AsRef SrcName (Slice U8))
    (variants : Slice SrcName) (contracts : Slice N) (table : check.routes.Table RawSlot)
    (ordinals : Slice Usize) (slots : Slice routes.Slot)
    (readVariants : Enumerates variants.val.length ordinals
      (VariantAt artifactReader artifact nameReader variants))
    (readSlots : Enumerates (min contracts.val.length table.entries.val.length) slots
      (SlotAt artifactReader artifact contracts table.entries))
    (layout : Routes.Prefix ordinals slots table.byte_len) :
    NamedTablePrefix artifactReader artifact nameReader variants contracts table := by
  refine ⟨readVariants.1 ▸ layout.1, ?_⟩
  intro i hi
  have inOrdinals : i < ordinals.val.length := readVariants.1.symm ▸ hi
  obtain ⟨slot, atSlot, sameActor, position, inBounds⟩ := layout.2 i inOrdinals
  obtain ⟨ordinal, atOrdinal, bytes, enumName, names, readNames, nameAtOrdinal⟩ :=
    readVariants.2 i hi
  have hSlot := (List.getElem?_eq_some_iff.mp atSlot).1
  obtain ⟨other, atOther, tableBytes, raw, tableName, ⟨tableNames, readTableNames, nameAtSlot⟩,
    atRaw, readOffset⟩ := readSlots.2 i (readSlots.1 ▸ hSlot)
  have sameSlot : other = slot := Option.some.inj (atOther.symm.trans atSlot)
  subst other
  have sameNames : tableNames = names := Result.ok_injective (readTableNames.symm.trans readNames)
  subst tableNames
  have slotOrdinal : slot.actor = ordinal :=
    sameActor.trans (List.getElem?_eq_some_iff.mp atOrdinal).choose_spec
  have nameEq := Option.some.inj (nameAtOrdinal.symm.trans (slotOrdinal ▸ nameAtSlot))
  exact ⟨bytes, ordinal, raw, slot.offset, enumName, nameEq.symm ▸ tableName,
    ⟨names, readNames, nameAtOrdinal⟩, atRaw, readOffset, position, inBounds⟩

end

section
variable {A F C Decl Input Output Auth Route Stmt Expr M Entry SrcName Err Id Binding
  T ArtName Emitted RawSlot Role : Type*}
variable (reader : ast.Program A F C Decl Input Output Auth Route Stmt Expr)
variable (sourceReader : check.routes.RouteModel M Route Entry Decl C Auth SrcName Err Id Binding)
variable (artifactReader : check.routes.RouteArtifact T ArtName Emitted RawSlot Role)
variable (a : A) (model : M) (artifact : T)

private theorem accessScans (entry : Entry) (sourceSelector : check.routes.SourceSelector SrcName Binding)
    (field : Slice U8) (authored : Slice Auth) (body : Slice Stmt)
    (accepted : check.routes.access.check reader.SourceInst sourceReader.successorResolvedRoutesInst
      sourceReader.coreconvertAsRefSelf_NameSliceU8Inst a entry sourceSelector.selector
      sourceSelector.binding field authored body = .ok true) :
    AccessScans reader sourceReader a entry sourceSelector field authored body := by
  unfold check.routes.access.check at accepted
  obtain ⟨⟨sourceResult, expected⟩, readSource, h⟩ := bindOk accepted
  rcases sourceResult with _ | ⟨⟩
  · simp [core.option.Option.is_none] at h
  simp only [core.option.Option.is_none, Option.isNone, lift, bind_ok] at h
  obtain ⟨template, generated, h⟩ := bindOk h
  obtain ⟨⟨retainedResult, uses⟩, readBody, h⟩ := bindOk h
  rcases retainedResult with _ | ⟨⟩
  · simp [core.option.Option.is_some] at h
  exact ⟨expected, _, template, uses, readSource, rfl, generated, readBody, h⟩

private theorem verifySelector (entry : Entry) (entryIndex selectorIndex count : Usize)
    (emitted : Emitted) (table : check.routes.SelectorTable) (body : Slice Stmt)
    (readCount : artifactReader.selector_count artifact emitted = .ok count)
    (accepted : check.routes.check_selector reader.SourceInst sourceReader artifactReader
      a model artifact entry entryIndex selectorIndex emitted table body = .ok (.Ok ())) :
    SelectorVerified reader sourceReader artifactReader a model artifact entry entryIndex
      selectorIndex count emitted table body := by
  unfold check.routes.check_selector at accepted
  obtain ⟨sourceSelector, readSelector, h⟩ := bindOk accepted
  obtain ⟨sourceEnum, readSource, h⟩ := bindOk h
  rcases sourceEnum with _ | source
  · simp at h
  obtain ⟨artifactEnum, readArtifact, h⟩ := bindOk h
  rcases artifactEnum with _ | declared
  · simp at h
  obtain ⟨receiptResult, findReceipt, h⟩ := bindOk h
  rcases receiptResult with _ | receipt
  · simp at h
  obtain ⟨different, familyCompared, h⟩ := bindOk h
  obtain ⟨sameFamily, h⟩ := guardFalse h
  obtain ⟨different, declaredCompared, h⟩ := bindOk h
  obtain ⟨sameDeclared, h⟩ := guardFalse h
  obtain ⟨different, receiptCompared, h⟩ := bindOk h
  obtain ⟨sameReceipt, h⟩ := guardFalse h
  obtain ⟨same, selectorNames, h⟩ := bindOk h
  obtain ⟨sameSelectorNames, h⟩ := guardTrue h
  obtain ⟨same, declaredNames, h⟩ := bindOk h
  obtain ⟨sameDeclaredNames, h⟩ := guardTrue h
  obtain ⟨same, receiptNames, h⟩ := bindOk h
  obtain ⟨sameReceiptNames, h⟩ := guardTrue h
  obtain ⟨different, enumCompared, h⟩ := bindOk h
  obtain ⟨sameEnum, h⟩ := guardFalse h
  obtain ⟨same, fixedCompared, h⟩ := bindOk h
  obtain ⟨sameFixed, h⟩ := guardTrue h
  obtain ⟨authoredResult, readAuthored, h⟩ := bindOk h
  rcases authoredResult with authored | error
  swap
  · simp at h
  obtain ⟨access, checkedAccess, h⟩ := bindOk h
  obtain ⟨accessOk, h⟩ := guardTrue h
  obtain ⟨ordinalResult, readOrdinals, h⟩ := bindOk h
  rcases ordinalResult with _ | ordinals
  · simp at h
  obtain ⟨fits, checkedFits, h⟩ := bindOk h
  obtain ⟨fitsOk, _⟩ := guardTrue h
  have layout := Routes.sound (alloc.vec.Vec.deref ordinals) table.slots table.byte_len
  have fitsCheck : routes.selector_fits (alloc.vec.Vec.deref ordinals)
      table.slots table.byte_len = .ok true := fitsOk ▸ checkedFits
  rw [fitsCheck, spec_ok] at layout
  obtain ⟨receiptIndex, _, receiptLive, receiptRead, named, before⟩ :=
    firstReceiptFrom artifactReader artifact emitted count sourceSelector.selector.name
      receipt 0#usize readCount findReceipt
  refine ⟨sourceSelector, source, declared, receipt, authored, alloc.vec.Vec.deref ordinals,
    readSelector, readSource, readArtifact,
    ⟨receiptIndex, receiptLive, receiptRead, named, fun j hj => before j (by simp) hj⟩, ?_,
    readAuthored, accessOk ▸ checkedAccess,
    accessScans reader sourceReader a entry sourceSelector table.field authored body
      (accessOk ▸ checkedAccess),
    actorOrdinals artifactReader artifact _ _ ordinals readOrdinals, fitsCheck, layout rfl⟩
  exact {
    familyState := byteNeFalse (sameFamily ▸ familyCompared)
    declaredState := byteNeFalse (sameDeclared ▸ declaredCompared)
    receiptState := byteNeFalse (sameReceipt ▸ receiptCompared)
    selectorVariants := sameVariants _ _ _ _ (sameSelectorNames ▸ selectorNames)
    declaredVariants := sameVariants _ _ _ _ (sameDeclaredNames ▸ declaredNames)
    receiptVariants := sameVariants _ _ _ _ (sameReceiptNames ▸ receiptNames)
    enumName := byteNeFalse (sameEnum ▸ enumCompared)
    fixedActor := sameFixedActor _ _ (sameFixed ▸ fixedCompared)
  }

private theorem verifySelectors (entry : Entry) (entryIndex count : Usize) (emitted : Emitted)
    (table : check.routes.SelectorTable) (body : Slice Stmt)
    (readCount : artifactReader.selector_count artifact emitted = .ok count)
    (accepted : check.routes.check_selectors reader.SourceInst sourceReader artifactReader
      a model artifact entry entryIndex count emitted table body = .ok (.Ok ())) :
    ∀ i : Usize, i.val < count.val →
      SelectorVerified reader sourceReader artifactReader a model artifact entry entryIndex
        i count emitted table body := by
  intro k hk
  apply coverRange count.val (fun i =>
    check.routes.check_selectors_loop reader.SourceInst sourceReader artifactReader
      a model artifact entry entryIndex count emitted table.state table.field table.byte_len
      table.slots body i = .ok (.Ok ()))
    (fun i => SelectorVerified reader sourceReader artifactReader a model artifact entry entryIndex
      i count emitted table body) ?_ 0#usize k (by simp) hk accepted
  intro i hi h
  rw [check.routes.check_selectors_loop.eq_1, ite_eq_left (show i < count from hi)] at h
  obtain ⟨result, checked, h⟩ := bindOk h
  cases result with
  | Err error => simp at h
  | Ok value =>
    cases value
    obtain ⟨next, added, h⟩ := bindOk h
    have verified := verifySelector reader sourceReader artifactReader a model artifact
      entry entryIndex i count emitted table body readCount checked
    exact ⟨verified, next, afterIncrement added, h⟩

private theorem verifyEntry (owner : Slice U8) (entry : Entry) (entryIndex : Usize)
    (accepted : check.routes.check_entry reader sourceReader artifactReader a model artifact
      owner entry entryIndex = .ok (.Ok ())) :
    EntryVerified reader sourceReader artifactReader a model artifact owner entry entryIndex := by
  unfold check.routes.check_entry at accepted
  obtain ⟨count, readCount, h⟩ := bindOk accepted
  refine ⟨count, readCount, ?_⟩
  split at h
  · exact .inl (by assumption)
  · rename_i nonzero
    have positive : 0 < count.val := by
      by_contra! zero
      apply nonzero
      apply UScalar.eq_of_val_eq
      simp
      omega
    obtain ⟨declaration, readDeclaration, h⟩ := bindOk h
    obtain ⟨entryName, readName, h⟩ := bindOk h
    obtain ⟨contractResult, readContract, h⟩ := bindOk h
    rcases contractResult with contract | error
    swap
    · simp at h
    obtain ⟨funcs, readFuncs, h⟩ := bindOk h
    obtain ⟨targetResult, readTarget, h⟩ := bindOk h
    rcases targetResult with _ | target
    · simp at h
    obtain ⟨emittedResult, readEmitted, h⟩ := bindOk h
    rcases emittedResult with _ | emitted
    · simp at h
    obtain ⟨receiptCount, readReceiptCount, h⟩ := bindOk h
    split at h
    · simp at h
    rename_i equalCount
    have sameCount : receiptCount = count := UScalar.eq_of_val_eq (by simpa using equalCount)
    subst receiptCount
    obtain ⟨familyResult, locateFamily, h⟩ := bindOk h
    rcases familyResult with _ | chosen
    · simp at h
    obtain ⟨family, readFamily, h⟩ := bindOk h
    obtain ⟨tableResult, readTable, h⟩ := bindOk h
    rcases tableResult with _ | table
    · simp at h
    obtain ⟨roles, readRoles, h⟩ := bindOk h
    obtain ⟨contractsResult, locateRole, h⟩ := bindOk h
    rcases contractsResult with _ | contracts
    · simp at h
    obtain ⟨slotsResult, constructSlots, h⟩ := bindOk h
    rcases slotsResult with _ | slots
    · simp at h
    obtain ⟨body, readBody, h⟩ := bindOk h
    exact .inr ⟨positive, emitted, body, family, table, alloc.vec.Vec.deref slots,
      ⟨declaration, entryName, contract, funcs, target, readDeclaration, readName, readContract,
        readFuncs, firstSilEntry reader a funcs entryName target readTarget, readBody, readEmitted,
        readReceiptCount⟩,
      ⟨chosen, roles, contracts, uniqueFamily artifactReader artifact owner chosen family
        locateFamily readFamily, readTable, readRoles,
        firstTableRole artifactReader artifact roles table.field contracts locateRole,
        tableSlots artifactReader artifact contracts table.entries slots constructSlots⟩,
      verifySelectors reader sourceReader artifactReader a model artifact entry entryIndex count
        emitted _ body readReceiptCount h⟩

/-- Acceptance by the extracted route gate implies the reader-facing
coverage, metadata and table-prefix guarantees for every applicable entry
and selector. Each selector's witnesses include the actual body check
and its authored and retained scans. -/
theorem sound (accepted : check.routes.check reader sourceReader artifactReader a model artifact =
    .ok (.Ok ())) : CoversRoutes reader sourceReader artifactReader a model artifact := by
  unfold check.routes.check at accepted
  obtain ⟨result, entries, h⟩ := bindOk accepted
  rcases result with success | ⟨i, error⟩
  swap
  · cases error with
    | Read failure => simp at h
    | Invalid reason =>
      obtain ⟨⟨owner, entry⟩, read, h⟩ := bindOk h
      obtain ⟨declaration, declared, h⟩ := bindOk h
      obtain ⟨entryName, named, h⟩ := bindOk h
      obtain ⟨message, explained, h⟩ := bindOk h
      simp at h
  cases success
  change check.routes.check_entries_loop reader sourceReader artifactReader a model artifact
    0#usize = .ok (.Ok ()) at entries
  rw [check.routes.check_entries_loop.eq_1] at entries
  obtain ⟨count, readCount, _⟩ := bindOk entries
  rw [← check.routes.check_entries_loop.eq_1] at entries
  refine ⟨count, readCount, ?_⟩
  intro k hk
  apply coverRange count.val (fun i =>
    check.routes.check_entries_loop reader sourceReader artifactReader a model artifact i =
      .ok (.Ok ()))
    (fun i => ∃ owner entry, sourceReader.entry_at model i = .ok (owner, entry) ∧
      EntryVerified reader sourceReader artifactReader a model artifact owner entry i)
    ?_ 0#usize k (by simp) hk entries
  intro i hi h
  rw [check.routes.check_entries_loop.eq_1, readCount, bind_ok,
    ite_eq_left (show i < count from hi)] at h
  obtain ⟨⟨owner, entry⟩, read, h⟩ := bindOk h
  obtain ⟨result, checked, h⟩ := bindOk h
  cases result with
  | Err issue => simp at h
  | Ok success =>
    cases success
    obtain ⟨next, added, h⟩ := bindOk h
    exact ⟨⟨owner, entry, read, verifyEntry reader sourceReader artifactReader
      a model artifact owner entry i checked⟩, next, afterIncrement added, h⟩

end

end RouteProgram
