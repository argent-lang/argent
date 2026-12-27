import WitnessSpec
import ReaderProof

open Aeneas Aeneas.Std Aeneas.Std.WP ReaderProof
open Validator.check.witness

namespace Witness

private theorem advance {i j : Usize} (h : i + 1#usize = Result.ok j) :
    j.val = i.val + 1 := by
  change UScalar.add i 1#usize = .ok j at h
  rw [UScalar.add] at h
  have valid := UScalar.tryMk_eq .Usize (i.val + (1#usize).val)
  rw [h] at valid
  exact valid.1

private theorem vecIndex {α : Type*} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize] at h
  split at h <;> simp_all

local macro "reject " h:ident : tactic =>
  `(tactic| (have mismatch := Result.ok_injective $h; contradiction))

local macro "splitBool " b:ident " at " h:ident : tactic =>
  `(tactic| cases ($b) <;> simp only [Bool.false_eq_true, ite_false, ite_true] at $h:ident <;>
    try reject $h)

private theorem nameComparison (left right : Name) : by
    classical
    exact same_bytes left.deref right.deref = .ok (decide (left = right)) := by
  classical
  have spec := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8
    left.deref right.deref (fun _ _ => by simp [spec_ok])
  obtain ⟨b, returned, eq⟩ := specReturn spec
  unfold same_bytes
  change core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 left.deref right.deref = _
  rw [returned]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using eq.trans
    (show left.deref = right.deref ↔ left = right from
      ⟨fun same => alloc.vec.Vec.ext _ _ (by
        simpa [alloc.vec.Vec.deref] using congrArg Slice.val same), congrArg alloc.vec.Vec.deref⟩)

private theorem optionSound {left right : Option Name}
    (h : same_option left right = .ok true) : left = right := by
  classical
  cases left <;> cases right <;>
    simp_all [same_option, nameComparison]

private theorem subjectSound {left right : Subject}
    (h : same_subject left right = .ok true) : left = right := by
  classical
  cases left <;> cases right
  all_goals try (cases ‹Side› <;> cases ‹Side›)
  all_goals simp [same_subject, nameComparison, bind_ok] at h ⊢
  all_goals repeat' split at h
  all_goals simp_all [Result.ok_injective.eq_iff]

private theorem purposeEq {left right : Purpose}
    (h : same_purpose left right = .ok true) : left = right := by
  cases left <;> cases right <;> try rfl
  all_goals
    simp only [same_purpose, lift, bind_ok, Result.ok_injective.eq_iff, decide_eq_true_eq] at h
    have values := congrArg UScalar.val h
    norm_num [IScalar.hcast_val_eq, read_discriminant, Purpose.read_discriminant,
      UScalarTy.numBits] at values

private theorem metadataSound {slot : Slot} {p : Purpose} {metadata : Metadata}
    (h : metadata_matches slot p metadata = .ok true) :
    metadata = ⟨slot.name, slot.subject, p, none⟩ := by
  classical
  unfold metadata_matches at h
  simp only [nameComparison, bind_ok] at h
  split at h <;> try reject h
  rename_i sameName
  obtain ⟨b, sameSubject, h⟩ := bindOk h
  splitBool b at h
  obtain ⟨b, samePurpose, h⟩ := bindOk h
  splitBool b at h
  have noRoute := Result.ok_injective h
  cases metadata
  simp_all [core.option.Option.is_none, subjectSound sameSubject, purposeEq samePurpose]

private theorem receiptSound {role : Role} {recipe : Recipe}
    (h : receipt_matches role recipe = .ok true) :
    recipe.template_receipt = Receipt role := by
  cases role
  case StaticTemplate => exact (optionSound h).symm
  all_goals
    exact Option.isNone_iff_eq_none.mp (Result.ok_injective h)


private abbrev Flags := Bool × Bool × Bool × Bool

private def flag (f : Flags) : Use → Bool
  | .read => f.1
  | .optionalRead => f.2.1
  | .currentWrite => f.2.2.1
  | .foreignWrite => f.2.2.2

private theorem readSite (site : Site) :
    site_flags site = .ok (SiteUse site .read, SiteUse site .optionalRead,
      SiteUse site .currentWrite, SiteUse site .foreignWrite) := by
  cases site with
  | Input current fixed minimum =>
    cases current <;> cases fixed <;> cases minimum
    all_goals simp [site_flags, SiteUse, bind_ok]
    all_goals split <;> simp_all [show (0#64#iscalar : I64) = 0#i64 by decide]
  | Route current fixed => cases current <;> cases fixed <;> simp [site_flags, SiteUse]
  | DeclaredOutput current => rfl

private theorem actorFlagSound {actor : Name} {site : ActorSite} {f : Flags}
    (h : actor_site_flags actor.deref site = .ok f) (use : Use) :
    flag f use = true ↔ site.actor = actor ∧ SiteUse site.site use = true := by
  classical
  simp only [actor_site_flags, nameComparison, bind_ok, decide_eq_true_eq] at h
  split at h <;> rename_i same
  · rw [readSite] at h
    cases Result.ok_injective h
    cases use <;> simp [flag, same]
  · cases (Result.ok_injective h).symm
    cases use <;> simp [flag, same]

private def UsesFrom (sites : alloc.vec.Vec ActorSite) (actor : Name)
    (use : Use) (start : Nat) : Prop :=
  ∃ j site, start ≤ j ∧ sites.val[j]? = some site ∧ site.actor = actor ∧
    SiteUse site.site use = true

private theorem usesFromStep {sites : alloc.vec.Vec ActorSite} {actor : Name} {use : Use}
    {i next : Nat} {site : ActorSite} (read : sites.val[i]? = some site) (step : next = i + 1) :
    (site.actor = actor ∧ SiteUse site.site use = true) ∨ UsesFrom sites actor use next ↔
      UsesFrom sites actor use i := by
  constructor
  · rintro (⟨same, useAt⟩ | ⟨j, other, after, atJ, same, useAt⟩)
    · exact ⟨i, site, le_rfl, read, same, useAt⟩
    · exact ⟨j, other, by omega, atJ, same, useAt⟩
  · rintro ⟨j, other, after, atJ, same, useAt⟩
    by_cases atI : j = i
    · subst j
      cases Option.some.inj (read.symm.trans atJ)
      exact .inl ⟨same, useAt⟩
    · exact .inr ⟨j, other, by omega, atJ, same, useAt⟩

-- Each accumulator remembers exactly whether the corresponding use has
-- been seen. The result combines it with the unscanned suffix.
private theorem staticLoop (sites : alloc.vec.Vec ActorSite) (actor : Name)
    (r o c f : Bool) (i : Usize) (out : Flags)
    (h : static_template_loop sites actor.deref r o c f i = .ok out) (use : Use) :
    flag out use = true ↔ flag (r, o, c, f) use = true ∨ UsesFrom sites actor use i.val := by
  rw [static_template_loop.eq_def] at h
  dsimp only at h
  split at h
  · rename_i live
    obtain ⟨site, read, h⟩ := bindOk h
    obtain ⟨⟨r', o', c', f'⟩, readFlags, h⟩ := bindOk h
    simp only [uncurry_apply_pair] at h
    obtain ⟨next, inc, h⟩ := bindOk h
    have step := advance inc
    have tail := staticLoop sites actor (r || r') (o || o') (c || c') (f || f') next out h use
    have combine : flag (r || r', o || o', c || c', f || f') use =
        (flag (r, o, c, f) use || flag (r', o', c', f') use) := by cases use <;> rfl
    rw [tail, combine, Bool.or_eq_true, actorFlagSound readFlags, or_assoc,
      usesFromStep (vecIndex read) step]
  · rename_i stop
    have absent : ¬ UsesFrom sites actor use i.val := by
      rintro ⟨j, site, ge, atJ, _, _⟩
      have bound := (List.getElem?_eq_some_iff.mp atJ).1
      change ¬ i.val < sites.val.length at stop
      omega
    rw [← Result.ok_injective h, or_iff_left absent]
termination_by sites.val.length - i.val
decreasing_by
  have scanned : i.val < sites.val.length := by assumption
  omega

private theorem usesFromStart (entry : Entry) (actor : Name) (use : Use) :
    UsesFrom entry.sites actor use 0 ↔ Uses entry actor use := by
  constructor
  · rintro ⟨_, site, _, atSite, same, used⟩
    exact ⟨site, List.mem_of_getElem? atSite, same, used⟩
  · rintro ⟨site, member, same, used⟩
    obtain ⟨j, atSite⟩ := List.mem_iff_getElem?.mp member
    exact ⟨j, site, Nat.zero_le _, atSite, same, used⟩

private theorem partSound {component : Component} {bytes : Bool} {p : Purpose}
    (h : template_part component bytes = .ok (some p)) :
    TemplatePart component (bytes = true) p := by
  cases component <;> cases bytes <;> simp_all [template_part, TemplatePart]

-- Normalize the active-site decision to the two conditions in the contract.
-- This exposes one template component computation on every active path.
private theorem staticSound (entry : Entry) (label actor : Name) (part : Component)
    (auth : Bool) (receipt : Option Name) {p : Purpose} {currentOnly : Bool}
    (h : static_template entry actor.deref part auth receipt.isSome = .ok (some (p, currentOnly))) :
    RoleUse entry ⟨label, .Actor actor, .StaticTemplate part auth receipt⟩ p currentOnly := by
  classical
  simp only [static_template, nameComparison, bind_ok, decide_eq_true_eq] at h
  split at h <;> try reject h
  rename_i foreignActor
  obtain ⟨⟨r, o, c, f⟩, scanned, h⟩ := bindOk h
  simp only [uncurry_apply_pair] at h
  have read : r = true ↔ Uses entry actor .read := by
    simpa [flag, usesFromStart] using staticLoop entry.sites actor false false false false
      0#usize (r, o, c, f) scanned .read
  have opt : o = true ↔ Uses entry actor .optionalRead := by
    simpa [flag, usesFromStart] using staticLoop entry.sites actor false false false false
      0#usize (r, o, c, f) scanned .optionalRead
  have current : c = true ↔ Uses entry actor .currentWrite := by
    simpa [flag, usesFromStart] using staticLoop entry.sites actor false false false false
      0#usize (r, o, c, f) scanned .currentWrite
  have foreign : f = true ↔ Uses entry actor .foreignWrite := by
    simpa [flag, usesFromStart] using staticLoop entry.sites actor false false false false
      0#usize (r, o, c, f) scanned .foreignWrite
  simp only [RoleUse, Writes, ← read, ← opt, ← current, ← foreign]
  generalize receipt.isSome = localReceipt at h ⊢
  have normalized :
      (if r || (c || f) then do
        let value ← template_part part ((c || f) && (!r || (o && !auth)))
        match value with
        | none => Result.ok none
        | some expected => Result.ok (some (expected, localReceipt && c && !r && !f))
      else Result.ok none) = .ok (some (p, currentOnly)) := by
    cases r <;> cases c <;> cases f <;> cases o <;> cases auth <;> cases localReceipt <;> cases part <;>
      simp [bind_ok, template_part] at h ⊢ <;> exact h
  split at normalized <;> try reject normalized
  rename_i active
  obtain ⟨value, chosen, normalized⟩ := bindOk normalized
  cases value with
  | none => reject normalized
  | some expected =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective normalized))
    refine ⟨Ne.symm foreignActor, by simpa [Bool.or_eq_true] using active, ?_, ?_⟩
    · simpa only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true, Bool.not_eq_true'] using
        partSound chosen
    · simp [Bool.and_eq_true, and_assoc]


private theorem purposeSound (entry : Entry) (slot : Slot) {p : Purpose} {currentOnly : Bool}
    (h : purpose entry slot = .ok (some (p, currentOnly))) :
    RoleUse entry slot p currentOnly := by
  rcases slot with ⟨label, subject, role⟩
  cases role with
  | StaticTemplate part auth receipt =>
    cases subject <;> dsimp [purpose, RoleUse] at h ⊢ <;> try reject h
    rename_i actor
    exact staticSound entry label actor part auth receipt h
  | Template part dynamic =>
    cases subject
    all_goals try cases ‹Side›
    all_goals cases part <;> cases dynamic
    all_goals simp_all [purpose, RoleUse, template_part, TemplatePart, bind_ok,
      Result.ok_injective.eq_iff]
  | SpawnIndex ranged =>
    cases subject <;> cases ranged <;> simp_all [purpose, RoleUse, bind_ok,
      Result.ok_injective.eq_iff]
  | FamilyTable | ExpansionPreimage | OutputField =>
    cases subject <;> simp_all [purpose, RoleUse, bind_ok, Result.ok_injective.eq_iff]

private def HasComponent (slots : alloc.vec.Vec Slot) (actor : Name) (part : Component) : Prop :=
  ∃ slot ∈ slots.val, StaticSlot actor part slot

private theorem componentsSound {slot : Slot} {actor : Name} {p s : Bool}
    (h : static_components slot actor.deref = .ok (p, s)) :
    (p = true → StaticSlot actor .Prefix slot) ∧ (s = true → StaticSlot actor .Suffix slot) := by
  classical
  rcases slot with ⟨label, subject, role⟩
  cases role <;> cases subject <;>
    simp [static_components, nameComparison, bind_ok, Result.ok_injective.eq_iff] at h
  all_goals try (obtain ⟨rfl, rfl⟩ := h; simp)
  rename_i part auth receipt subjectActor
  split at h
  · cases part <;> simp_all [StaticSlot, Result.ok_injective.eq_iff]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    simp

-- Extraction duplicates the component scan where the caller short-circuits.
-- The three copies have the same step and share this invariant proof.
private def componentStep (slots : alloc.vec.Vec Slot) (actor : Name)
    (scan : Bool → Bool → Usize → Result (Bool × Bool))
    (p s : Bool) (i : Usize) : Result (Bool × Bool) :=
  if i < slots.len ∧ (p && s) = false then do
    let slot ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Slot) slots i
    let (hp, hs) ← static_components slot actor.deref
    let next ← i + 1#usize
    scan (p || hp) (s || hs) next
  else .ok (p, s)

private theorem componentScan (slots : alloc.vec.Vec Slot) (actor : Name)
    (scan : Bool → Bool → Usize → Result (Bool × Bool))
    (eval : ∀ p s i, scan p s i = componentStep slots actor scan p s i)
    (p s : Bool) (i : Usize)
    (hasP : p = true → HasComponent slots actor .Prefix)
    (hasS : s = true → HasComponent slots actor .Suffix)
    (h : scan p s i = .ok (true, true)) :
    HasComponent slots actor .Prefix ∧ HasComponent slots actor .Suffix := by
  rw [eval, componentStep] at h
  split at h
  · rename_i live
    have inside : i.val < slots.val.length := live.1
    obtain ⟨slot, read, h⟩ := bindOk h
    obtain ⟨⟨hp, hs⟩, found, h⟩ := bindOk h
    simp only [uncurry_apply_pair] at h
    obtain ⟨next, sum, h⟩ := bindOk h
    have step := advance sum
    have member := List.mem_of_getElem? (vecIndex read)
    obtain ⟨prefixBound, suffixBound⟩ := componentsSound found
    refine componentScan slots actor scan eval _ _ next ?_ ?_ h
    · intro accepted
      exact (Bool.or_eq_true _ _).mp accepted |>.elim hasP
        (fun isPrefix => ⟨slot, member, prefixBound isPrefix⟩)
    · intro accepted
      exact (Bool.or_eq_true _ _).mp accepted |>.elim hasS
        (fun isSuffix => ⟨slot, member, suffixBound isSuffix⟩)
  · obtain ⟨pTrue, sTrue⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨hasP pTrue, hasS sTrue⟩
termination_by slots.val.length - i.val
decreasing_by omega

private theorem coveredScan (slots : alloc.vec.Vec Slot) (actor : Name)
    (scan : Bool → Bool → Usize → Result (Bool × Bool))
    (eval : ∀ p s i, scan p s i = componentStep slots actor scan p s i)
    (h : (do
      let (p, s) ← scan false false 0#usize
      if p then Result.ok s else Result.ok false) = .ok true) :
    HasComponent slots actor .Prefix ∧ HasComponent slots actor .Suffix := by
  obtain ⟨⟨p, s⟩, scanned, h⟩ := bindOk h
  splitBool p at h
  cases Result.ok_injective h
  exact componentScan slots actor scan eval false false 0#usize (by simp) (by simp) scanned

private theorem coveredSiteSound (entry : Entry) (site : ActorSite)
    (h : covered_site entry site = .ok true)
    (foreign : site.actor ≠ entry.owner)
    (needed : SiteUse site.site .read = true ∨ SiteUse site.site .currentWrite = true ∨
      SiteUse site.site .foreignWrite = true) :
    HasComponent entry.slots site.actor .Prefix ∧ HasComponent entry.slots site.actor .Suffix := by
  classical
  simp only [covered_site, readSite, bind_ok, uncurry_apply_pair, nameComparison,
    decide_eq_true_eq, Ne.symm foreign, ite_false] at h
  split at h
  · refine coveredScan _ _ (covered_site_loop0 entry.slots site.actor) ?_ h
    intro p s i
    rw [covered_site_loop0.eq_def, componentStep]
    cases p <;> cases s <;> simp
  · split at h
    · refine coveredScan _ _ (covered_site_loop1 entry.slots site.actor) ?_ h
      intro p s i
      rw [covered_site_loop1.eq_def, componentStep]
      cases p <;> cases s <;> simp
    · split at h
      · refine coveredScan _ _ (covered_site_loop2 entry.slots site.actor) ?_ h
        intro p s i
        rw [covered_site_loop2.eq_def, componentStep]
        cases p <;> cases s <;> simp
      · rcases needed with read | current | foreignWrite <;> contradiction

private theorem coveredSitesLoop (entry : Entry) (i : Usize) (j : Nat) (site : ActorSite)
    (h : covered_sites_loop entry i = .ok true)
    (after : i.val ≤ j) (atSite : entry.sites.val[j]? = some site) :
    covered_site entry site = .ok true := by
  have bound := (List.getElem?_eq_some_iff.mp atSite).1
  rw [covered_sites_loop.eq_def, ite_eq_left (show i < entry.sites.len from by
    change i.val < entry.sites.val.length
    omega)] at h
  obtain ⟨found, read, h⟩ := bindOk h
  obtain ⟨good, checked, h⟩ := bindOk h
  splitBool good at h
  by_cases atI : j = i.val
  · rw [atI, vecIndex read] at atSite
    cases Option.some.inj atSite
    exact checked
  · obtain ⟨next, inc, h⟩ := bindOk h
    have step := advance inc
    exact coveredSitesLoop entry next j site h (by omega) atSite
termination_by entry.sites.val.length - i.val
decreasing_by omega

private theorem coveredSitesSound {entry : Entry} (h : covered_sites entry = .ok true) :
    CoversSites entry := by
  intro site member foreign needed
  obtain ⟨j, atSite⟩ := List.mem_iff_getElem?.mp member
  exact coveredSiteSound entry site (coveredSitesLoop entry 0#usize j site h (Nat.zero_le _) atSite)
    foreign needed


private def UsesRecipe (entry : Entry) (index : Nat) : Prop :=
  ∃ (i : Nat) (hidden : Hidden) (id : Usize), entry.hidden.val[i]? = some hidden ∧
    hidden.recipe = some id ∧ id.val = index

private def SlotsFrom (entry : Entry) (recipes : Slice Recipe) (start : Nat) : Prop :=
  ∀ (j : Nat) slot, start ≤ j → entry.slots.val[j]? = some slot →
    ∃ (hidden : Hidden) (id : Usize) (recipe : Recipe),
      entry.hidden.val[j]? = some hidden ∧ hidden.recipe = some id ∧
      recipes.val[id.val]? = some recipe ∧ Binds entry slot hidden recipe

-- A successful scan preserves the mark table's arity. Each true mark
-- was either present on entry or has an origin among the scanned rows.
private def Marks (before after : Slice Bool) (origin : Nat → Prop) : Prop :=
  after.val.length = before.val.length ∧
    ∀ (j : Nat), after.val[j]? = some true → before.val[j]? = some true ∨ origin j

private theorem markUpdate {before after : Slice Bool} {i : Usize}
    (bound : i.val < before.val.length) (h : Slice.update before i true = .ok after) :
    Marks before after (fun j => i.val = j) := by
  have spec := Slice.update_spec before i true bound
  rw [h, spec_ok] at spec
  have update : after.val = before.val.set i.val true := by rw [spec, Slice.set_val_eq]
  refine ⟨by simp [update], ?_⟩
  intro j trueAt
  rw [update, List.getElem?_set] at trueAt
  split at trueAt
  · exact .inr (by assumption)
  · exact .inl trueAt

local macro "rejectEntry " h:ident : tactic =>
  `(tactic| (have mismatch := (Prod.mk.inj (Result.ok_injective $h)).1; contradiction))

local macro "entryBool " b:ident " at " h:ident : tactic =>
  `(tactic| cases ($b) <;> simp only [Bool.false_eq_true, ite_false, ite_true] at $h:ident <;>
    try rejectEntry $h)

private theorem entryLoop (entry : Entry) (recipes : Slice Recipe)
    (seen doneMarks : Slice Bool) (i : Usize)
    (h : check_entry_loop entry.owner entry.sites entry.slots entry.hidden recipes seen i =
      .ok (true, doneMarks)) :
    SlotsFrom entry recipes i.val ∧ Marks seen doneMarks (UsesRecipe entry) := by
  rw [check_entry_loop.eq_def] at h
  dsimp only at h
  split at h
  · rename_i live
    have inside : i.val < entry.slots.val.length := live
    obtain ⟨slot, slotRead, h⟩ := bindOk h
    obtain ⟨hidden, hiddenRead, h⟩ := bindOk h
    obtain ⟨selected, selectedRead, h⟩ := bindOk h
    cases selected with
    | none => rejectEntry h
    | some choices =>
      rcases choices with ⟨expected, currentOnly⟩
      dsimp only at h
      cases idRead : hidden.recipe with
      | none => simp only [idRead] at h; rejectEntry h
      | some id =>
        simp only [idRead] at h
        split at h <;> try rejectEntry h
        split at h <;> try rejectEntry h
        rename_i inSeen
        change (if (hidden.current_outputs_only != currentOnly) = true then
          Result.ok (false, seen) else _) = Result.ok (true, doneMarks) at h
        split at h <;> try rejectEntry h
        rename_i usageMatches
        obtain ⟨sameHidden, hiddenMeta, h⟩ := bindOk h
        entryBool sameHidden at h
        obtain ⟨recipe, recipeRead, h⟩ := bindOk h
        obtain ⟨sameRecipe, recipeMeta, h⟩ := bindOk h
        entryBool sameRecipe at h
        obtain ⟨sameReceipt, receiptRead, h⟩ := bindOk h
        entryBool sameReceipt at h
        obtain ⟨marked, updated, h⟩ := bindOk h
        obtain ⟨next, arm, h⟩ := bindOk h
        have step := advance arm
        have bound : id.val < seen.val.length := Nat.lt_of_not_ge inSeen
        obtain ⟨sameSize, marker⟩ := markUpdate bound updated
        obtain ⟨slots, ⟨tailSize, origin⟩⟩ := entryLoop entry recipes marked doneMarks next h
        have source := vecIndex slotRead
        have hiddenAt := vecIndex hiddenRead
        have usage : hidden.current_outputs_only = currentOnly := by simpa using usageMatches
        have hm := metadataSound hiddenMeta
        have rm := metadataSound recipeMeta
        have uses : RoleUse entry slot expected currentOnly := purposeSound entry slot selectedRead
        have binding : Binds entry slot hidden recipe := by
          refine ⟨?_, ?_, rm.trans hm.symm, receiptSound receiptRead⟩
          · rwa [usage, hm]
          · rw [hm]
        constructor
        · intro j actual after atJ
          by_cases atI : j = i.val
          · subst j
            cases Option.some.inj (source.symm.trans atJ)
            exact ⟨hidden, id, recipe, hiddenAt, idRead, sliceIndex recipeRead, binding⟩
          · exact slots j actual (by omega) atJ
        · refine ⟨tailSize.trans sameSize, ?_⟩
          intro j trueAt
          rcases origin j trueAt with earlier | later
          · rcases marker j earlier with before | new
            · exact .inl before
            · exact .inr ⟨i.val, hidden, id, hiddenAt, idRead, new⟩
          · exact .inr later
  · rename_i stop
    obtain ⟨_, same⟩ := Prod.mk.inj (Result.ok_injective h)
    subst doneMarks
    constructor
    · intro j slot after read
      have inside := (List.getElem?_eq_some_iff.mp read).1
      change ¬ i.val < entry.slots.val.length at stop
      omega
    · exact ⟨rfl, fun _ h => .inl h⟩
termination_by entry.slots.val.length - i.val
decreasing_by omega

private theorem entrySound {entry : Entry} {recipes : Slice Recipe} {seen doneMarks : Slice Bool}
    (h : check_entry entry recipes seen = .ok (true, doneMarks)) :
    EntryBindings recipes entry ∧ Marks seen doneMarks (UsesRecipe entry) := by
  unfold check_entry at h
  dsimp only at h
  split at h <;> try rejectEntry h
  rename_i arity
  obtain ⟨covered, coverage, h⟩ := bindOk h
  entryBool covered at h
  obtain ⟨slots, marked⟩ := entryLoop entry recipes seen doneMarks 0#usize h
  have size : entry.slots.val.length = entry.hidden.val.length := by simpa using arity
  exact ⟨⟨size.symm, coveredSitesSound coverage,
    fun j slot atJ => slots j slot (Nat.zero_le _) atJ⟩, marked⟩

private theorem entriesLoop (entries : Slice Entry) (recipes : Slice Recipe)
    (seen doneMarks : Slice Bool) (i : Usize)
    (h : check_entries_loop entries recipes seen i = .ok (.Ok (), doneMarks)) :
    (∀ (j : Nat) entry, i.val ≤ j → entries.val[j]? = some entry → EntryBindings recipes entry) ∧
      Marks seen doneMarks (fun j => ∃ entry ∈ entries.val, UsesRecipe entry j) := by
  rw [check_entries_loop.eq_def] at h
  dsimp only at h
  split at h
  · rename_i live
    have inside : i.val < entries.val.length := live
    obtain ⟨entry, read, h⟩ := bindOk h
    obtain ⟨⟨accepted, marked⟩, checked, h⟩ := bindOk h
    simp only [uncurry_apply_pair] at h
    entryBool accepted at h
    obtain ⟨next, inc, h⟩ := bindOk h
    have step := advance inc
    obtain ⟨bound, ⟨sameSize, origin⟩⟩ := entrySound checked
    obtain ⟨rest, ⟨tailSize, tailOrigin⟩⟩ := entriesLoop entries recipes marked doneMarks next h
    have atI := sliceIndex read
    constructor
    · intro j actual after atJ
      by_cases same : j = i.val
      · subst j
        cases Option.some.inj (atI.symm.trans atJ)
        exact bound
      · exact rest j actual (by omega) atJ
    · refine ⟨tailSize.trans sameSize, ?_⟩
      intro j trueAt
      rcases tailOrigin j trueAt with earlier | later
      · rcases origin j earlier with already | localUse
        · exact .inl already
        · exact .inr ⟨entry, List.mem_of_getElem? atI, localUse⟩
      · exact .inr later
  · rename_i stop
    obtain ⟨_, same⟩ := Prod.mk.inj (Result.ok_injective h)
    subst doneMarks
    constructor
    · intro j entry after read
      have inside := (List.getElem?_eq_some_iff.mp read).1
      change ¬ i.val < entries.val.length at stop
      omega
    · exact ⟨rfl, fun _ h => .inl h⟩
termination_by entries.val.length - i.val
decreasing_by omega


private theorem emptyLoop (count i : Usize) (marks out : alloc.vec.Vec Bool)
    (size : marks.val.length = i.val) (inside : i.val ≤ count.val)
    (clear : true ∉ marks.val) (h : empty_marks_loop count marks i = .ok out) :
    out.val.length = count.val ∧ true ∉ out.val := by
  rw [empty_marks_loop.eq_def] at h
  split at h
  · rename_i live
    obtain ⟨pushed, wrote, h⟩ := bindOk h
    obtain ⟨next, inc, h⟩ := bindOk h
    have step := advance inc
    have running : i.val < count.val := live
    have fits : count.val ≤ Usize.max := by scalar_tac
    have spec := alloc.vec.Vec.push_spec marks false (by omega)
    rw [wrote, spec_ok] at spec
    apply emptyLoop count next pushed out _ (by omega) _ h
    · simp [spec, size, step]
    · simp [spec, clear]
  · rename_i done
    have stopped : ¬ i.val < count.val := done
    cases Result.ok_injective h
    exact ⟨by omega, clear⟩
termination_by count.val - i.val
decreasing_by omega

private theorem allMarked (seen : alloc.vec.Vec Bool) (i : Usize) (j : Nat)
    (h : check_loop seen i = .ok (.Ok ())) (after : i.val ≤ j) (inside : j < seen.val.length) :
    seen.val[j]? = some true := by
  rw [check_loop.eq_def, ite_eq_left (show i < seen.len from by
    change i.val < seen.val.length
    omega)] at h
  obtain ⟨marked, read, h⟩ := bindOk h
  splitBool marked at h
  by_cases atI : j = i.val
  · simpa only [atI] using vecIndex read
  · obtain ⟨next, inc, h⟩ := bindOk h
    have step := advance inc
    exact allMarked seen next j h (by omega) inside
termination_by seen.val.length - i.val
decreasing_by omega

-- Equal arity lets a recipe mark, which records the hidden position,
-- recover the corresponding slot and its checked binding.
private theorem bindingForHidden {entry : Entry} {recipes : Slice Recipe}
    (verified : EntryBindings recipes entry)
    {i : Nat} {hidden : Hidden} (atHidden : entry.hidden.val[i]? = some hidden) :
    ∃ (slot : Slot) (id : Usize) (recipe : Recipe),
      entry.slots.val[i]? = some slot ∧ hidden.recipe = some id ∧
      recipes.val[id.val]? = some recipe ∧ Binds entry slot hidden recipe := by
  have inside := (List.getElem?_eq_some_iff.mp atHidden).1
  rw [verified.arity] at inside
  have atSlot := List.getElem?_eq_getElem inside
  obtain ⟨matched, id, recipe, atMatched, recipeId, recipeAt, binding⟩ :=
    verified.bindings i entry.slots.val[i] atSlot
  cases Option.some.inj (atMatched.symm.trans atHidden)
  exact ⟨_, id, recipe, atSlot, recipeId, recipeAt, binding⟩

/-- The successful extracted checker certifies the exact ordered witness
arguments of every entry and the use of every recipe in the artifact. -/
theorem sound (entries : Slice Entry) (recipes : Slice Recipe)
    (accepted : check entries recipes = .ok (.Ok ())) :
    Verified entries recipes := by
  unfold check at accepted
  obtain ⟨initial, allocated, h⟩ := bindOk accepted
  simp only [lift, bind_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair] at h
  obtain ⟨⟨checked, seen⟩, scanned, h⟩ := bindOk h
  simp only [uncurry_apply_pair] at h
  cases checked with
  | Err _ => reject h
  | Ok value =>
    cases value
    have ready := emptyLoop recipes.len 0#usize (alloc.vec.Vec.new Bool) initial
      (by simp [alloc.vec.Vec.new, alloc.vec.Vec.from_val]) (Nat.zero_le _)
      (by simp [alloc.vec.Vec.new, alloc.vec.Vec.from_val]) allocated
    obtain ⟨boundEntries, sameSize, origin⟩ := entriesLoop entries recipes initial.slice seen
      0#usize scanned
    have verified : ∀ entry ∈ entries.val, EntryBindings recipes entry := by
      intro entry member
      obtain ⟨j, atJ⟩ := List.mem_iff_getElem?.mp member
      exact boundEntries j entry (Nat.zero_le _) atJ
    refine ⟨verified, ?_⟩
    intro j recipe recipeAt
    have inside := (List.getElem?_eq_some_iff.mp recipeAt).1
    have total : seen.val.length = recipes.val.length := sameSize.trans ready.1
    have marked := allMarked ⟨seen⟩ 0#usize j h (Nat.zero_le _) (by
      change j < seen.val.length
      rwa [total])
    rcases origin j marked with initially | ⟨entry, member, i, hidden, id, atHidden, recipeId, atId⟩
    · exact (ready.2 (List.mem_of_getElem? initially)).elim
    · obtain ⟨slot, linked, actual, slotAt, hiddenId, actualAt, binding⟩ :=
        bindingForHidden (verified entry member) atHidden
      cases Option.some.inj (hiddenId.symm.trans recipeId)
      rw [atId] at actualAt
      cases Option.some.inj (actualAt.symm.trans recipeAt)
      exact ⟨entry, member, i, slot, hidden, id, slotAt, atHidden, recipeId, atId, binding⟩

end Witness
