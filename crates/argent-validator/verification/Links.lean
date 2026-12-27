import LinksSpec
import ReaderProof

open Aeneas Aeneas.Std Aeneas.Std.WP Validator.check.linked ReaderProof

namespace Links

private theorem addOne {i next : Usize} (h : (i + 1#usize : Result Usize) = .ok next) :
    next.val = i.val + 1 := by
  have arithmetic := UScalar.add_equiv i 1#usize
  rw [h] at arithmetic
  simpa using arithmetic.2.1

private theorem subValue {i j next : Usize} (h : (i - j : Result Usize) = .ok next) :
    next.val = i.val - j.val := by
  have arithmetic := UScalar.sub_equiv i j
  rw [h] at arithmetic
  have := arithmetic.2.1
  omega

private theorem selected {b : Bool} {yes : Result α} {no out : α} (different : no ≠ out)
    (h : (if b then yes else .ok no) = .ok out) : b = true ∧ yes = .ok out := by
  cases b <;> simp_all

private theorem vecEq {left right : alloc.vec.Vec U8}
    (h : same_bytes left.deref right.deref = .ok true) : left = right := by
  have eq := byteEq left.deref right.deref (by simpa only [same_bytes] using h)
  have values := congrArg Slice.val eq
  exact alloc.vec.Vec.ext _ _ (by simpa [alloc.vec.Vec.deref] using values)

private theorem dependencyEq {left right : Dependency}
    (h : same_dependency left right = .ok true) : left = right := by
  obtain ⟨b, app, tail⟩ := bindOk h
  obtain ⟨rfl, id⟩ := selected (by decide) tail
  have apps := vecEq app
  have ids := vecEq id
  cases left
  cases right
  simp_all

private theorem dropRead {items : Slice α} {i : Usize} {x : α}
    (inside : i.val < items.val.length) (read : Slice.index_usize items i = .ok x) :
    items.val.drop i.val = x :: items.val.drop (i.val + 1) := by
  have atIndex : items.val[i.val] = x := by
    simpa [List.getElem?_eq_getElem inside] using sliceIndex read
  rw [List.drop_eq_getElem_cons inside, atIndex]

private theorem dependencyScan (left right : Slice Dependency) (i : Usize)
    (size : left.val.length = right.val.length)
    (h : same_dependencies_loop left right i = .ok true) :
    left.val.drop i.val = right.val.drop i.val := by
  generalize remaining : left.val.length - i.val = n
  induction n generalizing i with
  | zero =>
    rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
  | succ n ih =>
    have inside : i.val < left.val.length := by omega
    rw [same_dependencies_loop.eq_def, ite_eq_left (show i < left.len from inside)] at h
    obtain ⟨l, getL, h⟩ := bindOk h
    obtain ⟨r, getR, h⟩ := bindOk h
    obtain ⟨b, cmp, h⟩ := bindOk h
    obtain ⟨rfl, h⟩ := selected (by decide) h
    obtain ⟨next, advanced, h⟩ := bindOk h
    have step := addOne advanced
    have rightInside : i.val < right.val.length := by omega
    have tail := ih next h (by omega)
    rw [dropRead inside getL, dropRead rightInside getR, dependencyEq cmp, ← step, tail]

private theorem dependenciesEq {left right : Slice Dependency}
    (h : same_dependencies left right = .ok true) : left.val = right.val := by
  unfold same_dependencies at h
  by_cases size : left.val.length = right.val.length
  · have ms : left.len = right.len := UScalar.eq_of_val_eq size
    simp only [ms, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    simpa using dependencyScan left right 0#usize size h
  · have ms : left.len ≠ right.len := fun eq => size (congrArg (fun v : Usize => v.val) eq)
    simp [ms] at h

private theorem interfaceEq {actor : Actor} (h : same_interface actor = .ok true) :
    actor.reported = some actor.expected := by
  unfold same_interface at h
  cases report : actor.reported with
  | none => simp [report] at h
  | some iface =>
    rw [report] at h
    obtain ⟨b, id, h⟩ := bindOk h
    obtain ⟨rfl, h⟩ := selected (by decide) h
    obtain ⟨b, state, h⟩ := bindOk h
    obtain ⟨rfl, fingerprint⟩ := selected (by decide) h
    have ids := vecEq id
    have states := vecEq state
    have fingerprints := vecEq fingerprint
    have exactInterface : actor.expected = iface := by
      cases expected : actor.expected
      cases iface
      simp_all
    exact congrArg some exactInterface.symm

/-- The flag allocation starts with a false bit at each actor position. -/
private theorem flagScan (count : Usize) (initial final : alloc.vec.Vec Bool)
    (h : flags_loop count initial = .ok final) :
    final.val = initial.val ++ List.replicate (count.val - initial.val.length) false := by
  generalize remaining : count.val - initial.val.length = n
  induction n generalizing initial with
  | zero =>
    have done : ¬ initial.len < count := by
      change ¬ initial.len.val < count.val
      rw [alloc.vec.Vec.len_val]
      simpa [alloc.vec.Vec.length] using (show ¬ initial.val.length < count.val by omega)
    rw [flags_loop.eq_def, ite_eq_right done] at h
    simp [← Result.ok_injective h]
  | succ n ih =>
    have inside : initial.len < count := by
      change initial.len.val < count.val
      rw [alloc.vec.Vec.len_val]
      simpa [alloc.vec.Vec.length] using (show initial.val.length < count.val by omega)
    rw [flags_loop.eq_def, ite_eq_left inside] at h
    obtain ⟨next, push, scan⟩ := bindOk h
    have fits : initial.val.length < Usize.max := by scalar_tac
    have spec := alloc.vec.Vec.push_spec initial false fits
    rw [push, spec_ok] at spec
    have newLen : next.val.length = initial.val.length + 1 := by simp [spec]
    rw [ih next scan (by omega), spec, List.append_assoc, List.replicate_succ]
    rfl

private theorem flagsEmpty {count : Usize} {out : alloc.vec.Vec Bool}
    (h : flags count = .ok out) : out.val = List.replicate count.val false := by
  simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using
    flagScan count (alloc.vec.Vec.with_capacity Bool count) out h

/-- Subtracting positive group counts exhausts the match count exactly. -/
private theorem importScan (counts : Slice Usize) (i matched : Usize)
    (h : covers_imports_loop counts matched i = .ok true) :
    (∀ c ∈ counts.val.drop i.val, 0 < (c : Usize).val) ∧
    matched.val = ((counts.val.drop i.val).map (fun c => c.val)).sum := by
  generalize remaining : counts.val.length - i.val = n
  induction n generalizing i matched with
  | zero =>
    have done : ¬ i < counts.len := show ¬ i.val < counts.val.length by omega
    rw [covers_imports_loop.eq_def, ite_eq_right done] at h
    have eq : matched = 0#usize := by simpa using h
    simp [List.drop_eq_nil_of_le (by omega : counts.val.length ≤ i.val), eq]
  | succ n ih =>
    have inside : i.val < counts.val.length := by omega
    rw [covers_imports_loop.eq_def, ite_eq_left (show i < counts.len from inside)] at h
    obtain ⟨c, read, h⟩ := bindOk h
    by_cases zero : c = 0#usize
    · simp [zero] at h
    rw [ite_eq_right zero] at h
    by_cases large : c > matched
    · simp [large] at h
    rw [ite_eq_right large] at h
    obtain ⟨rest, sub, h⟩ := bindOk h
    obtain ⟨next, advanced, h⟩ := bindOk h
    have step := addOne advanced
    obtain ⟨positive, total⟩ := ih next rest h (by omega)
    have le : c.val ≤ matched.val := Nat.le_of_not_gt large
    have cpos : 0 < c.val := by
      by_contra! hz
      exact zero (UScalar.eq_of_val_eq (by simpa using hz))
    rw [dropRead inside read, ← step]
    refine ⟨?_, ?_⟩
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact cpos
      · exact positive d hd
    · simp only [List.map_cons, List.sum_cons]
      have subtracted := subValue sub
      omega

/-- Each visited use resolves to a valid position. A bit is true afterward
exactly when it was already true or a visited use named its position. -/
private structure Marks (before after : List Bool) (requests : List (Option Usize)) : Prop where
  size : after.length = before.length
  resolved : ∀ use ∈ requests, ∃ key : Usize, use = some key ∧ key.val < after.length
  bit : ∀ i : Nat, after[i]? = some true ↔ before[i]? = some true ∨
    ∃ key : Usize, some key ∈ requests ∧ key.val = i

private theorem Marks.empty (bits : List Bool) : Marks bits bits [] := by
  exact ⟨rfl, by simp, by simp⟩

private theorem Marks.append {a b c : List Bool} {first rest : List (Option Usize)}
    (head : Marks a b first) (tail : Marks b c rest) : Marks a c (first ++ rest) := by
  refine ⟨tail.size.trans head.size, ?_, ?_⟩
  · intro use used
    rcases List.mem_append.mp used with first | rest
    · rw [tail.size]
      exact head.resolved use first
    · exact tail.resolved use rest
  · intro i
    rw [tail.bit, head.bit]
    simp only [List.mem_append]
    aesop

private theorem markOne {before after : Slice Bool} {key : Option Usize}
    (h : mark before key = .ok (true, after)) : Marks before.val after.val [key] := by
  cases key with
  | none => simp [mark] at h
  | some key =>
    simp only [mark] at h
    by_cases outside : key ≥ before.len
    · simp [outside] at h
    rw [ite_eq_right outside] at h
    obtain ⟨updated, write, h⟩ := bindOk h
    have inside : key.val < before.val.length := Nat.lt_of_not_ge outside
    have spec := Slice.update_spec before key true inside
    rw [write, spec_ok] at spec
    have returned : updated = after := congrArg Prod.snd (Result.ok_injective h)
    have eq : after.val = before.val.set key.val true := by
      rw [← returned, spec, Slice.set_val_eq]
    refine ⟨by simp [eq], ?_, ?_⟩
    · intro use used
      simp only [List.mem_singleton] at used
      exact ⟨key, used, by simpa [eq] using inside⟩
    · intro i
      by_cases same : i = key.val
      · subst i
        simp [eq, List.getElem?_set_self inside]
      · simp [eq, List.getElem?_set_ne (Ne.symm same), Ne.symm same]

private theorem referenceScan (refs : Slice Reference) (i : Usize) (before after : Slice Bool)
    (h : mark_references_loop refs before i = .ok (true, after)) :
    Marks before.val after.val
      (((refs.val.drop i.val).filter fun r => r.actor_member && r.value_position).map
        Reference.linked_actor) := by
  generalize remaining : refs.val.length - i.val = n
  induction n generalizing i before with
  | zero =>
    have done : ¬ i < refs.len := show ¬ i.val < refs.val.length by omega
    rw [mark_references_loop.eq_def, ite_eq_right done] at h
    have eq : before = after := congrArg Prod.snd (Result.ok_injective h)
    simpa [List.drop_eq_nil_of_le (by omega : refs.val.length ≤ i.val), eq] using
      Marks.empty after.val
  | succ n ih =>
    have inside : i.val < refs.val.length := by omega
    rw [mark_references_loop.eq_def, ite_eq_left (show i < refs.len from inside)] at h
    obtain ⟨ref, read, h⟩ := bindOk h
    rw [← ite_and] at h
    rw [dropRead inside read, List.filter_cons]
    by_cases active : (ref.actor_member && ref.value_position) = true
    · rw [ite_eq_left (by simpa only [Bool.and_eq_true] using active)] at h
      rw [ite_eq_left active]
      obtain ⟨⟨b, updated⟩, marked, h⟩ := bindOk h
      obtain ⟨rfl, h⟩ := selected (by simp) h
      obtain ⟨next, advanced, scan⟩ := bindOk h
      have step := addOne advanced
      rw [List.map_cons, ← step]
      exact (markOne marked).append (ih next updated scan (by omega))
    · rw [ite_eq_right (by simpa only [Bool.and_eq_true] using active)] at h
      rw [ite_eq_right active]
      obtain ⟨next, advanced, scan⟩ := bindOk h
      have step := addOne advanced
      rw [← step]
      exact ih next before scan (by omega)

private theorem targetScan (targets : Slice Target) (i : Usize) (before after : Slice Bool)
    (h : mark_targets_loop targets before i = .ok (true, after)) :
    Marks before.val after.val
      (((targets.val.drop i.val).filter Target.foreign_covenant).map Target.linked_actor) := by
  generalize remaining : targets.val.length - i.val = n
  induction n generalizing i before with
  | zero =>
    have done : ¬ i < targets.len := show ¬ i.val < targets.val.length by omega
    rw [mark_targets_loop.eq_def, ite_eq_right done] at h
    have eq : before = after := congrArg Prod.snd (Result.ok_injective h)
    simpa [List.drop_eq_nil_of_le (by omega : targets.val.length ≤ i.val), eq] using
      Marks.empty after.val
  | succ n ih =>
    have inside : i.val < targets.val.length := by omega
    rw [mark_targets_loop.eq_def, ite_eq_left (show i < targets.len from inside)] at h
    obtain ⟨target, read, h⟩ := bindOk h
    rw [dropRead inside read, List.filter_cons]
    by_cases active : target.foreign_covenant = true
    · rw [ite_eq_left active] at h ⊢
      obtain ⟨⟨b, updated⟩, marked, h⟩ := bindOk h
      obtain ⟨rfl, h⟩ := selected (by simp) h
      obtain ⟨next, advanced, scan⟩ := bindOk h
      have step := addOne advanced
      rw [List.map_cons, ← step]
      exact (markOne marked).append (ih next updated scan (by omega))
    · rw [ite_eq_right active] at h ⊢
      obtain ⟨next, advanced, scan⟩ := bindOk h
      have step := addOne advanced
      rw [← step]
      exact ih next before scan (by omega)

private def MatchesAt (actors : Slice Actor) (i : Nat) : Prop :=
  ∃ row, actors.val[i]? = some row ∧ row.reported = some row.expected

/-- Each successful match supplies the interface at its own position.
The returned count counts true positions, including only one for each key. -/
private theorem interfaceScan (actors : Slice Actor) (bits : Slice Bool) (i matched out : Usize)
    (h : match_interfaces_loop actors bits matched i = .ok (.Ok out)) :
    (∀ j : Nat, i.val ≤ j → bits.val[j]? = some true → MatchesAt actors j) ∧
    out.val = matched.val + (bits.val.drop i.val).countP id := by
  generalize remaining : bits.val.length - i.val = n
  induction n generalizing i matched with
  | zero =>
    have done : ¬ i < bits.len := show ¬ i.val < bits.val.length by omega
    rw [match_interfaces_loop.eq_def, ite_eq_right done] at h
    have eq : matched = out := core.result.Result.Ok.inj (Result.ok_injective h)
    refine ⟨?_, by simp [List.drop_eq_nil_of_le (by omega : bits.val.length ≤ i.val), eq]⟩
    intro j past marked
    have inside := (List.getElem?_eq_some_iff.mp marked).1
    omega
  | succ n ih =>
    have inside : i.val < bits.val.length := by omega
    rw [match_interfaces_loop.eq_def, ite_eq_left (show i < bits.len from inside)] at h
    obtain ⟨bit, read, h⟩ := bindOk h
    have continued : ∃ nextMatched : Usize,
        nextMatched.val = matched.val + (if bit then 1 else 0) ∧
        (bit = true → MatchesAt actors i.val) ∧
        (do
          let next ← i + 1#usize
          match_interfaces_loop actors bits nextMatched next) = .ok (.Ok out) := by
      cases bit with
      | false => exact ⟨matched, by simp, by simp, h⟩
      | true =>
        obtain ⟨actor, get, h⟩ := bindOk h
        obtain ⟨b, interface, h⟩ := bindOk h
        obtain ⟨rfl, h⟩ := selected (by simp) h
        obtain ⟨total, added, h⟩ := bindOk h
        exact ⟨total, addOne added, fun _ => ⟨actor, sliceIndex get, interfaceEq interface⟩, h⟩
    obtain ⟨total, added, head, h⟩ := continued
    obtain ⟨next, advanced, scan⟩ := bindOk h
    have step := addOne advanced
    obtain ⟨tail, cardinality⟩ := ih next total scan (by omega)
    refine ⟨?_, ?_⟩
    · intro j past marked
      by_cases here : j = i.val
      · subst j
        exact head (Option.some.inj ((sliceIndex read).symm.trans marked))
      · exact tail j (by omega) marked
    · rw [dropRead inside read, ← step, List.countP_cons]
      simp only [id]
      omega

private theorem requiredAt_iff (source : Source) (i : Nat) :
    requiredAt source i = true ↔ ∃ key : Usize, some key ∈ uses source ∧ key.val = i := by
  simp only [requiredAt, List.any_eq_true, Option.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨use, used, key, rfl, eq⟩
    exact ⟨key, used, eq⟩
  · rintro ⟨key, used, eq⟩
    exact ⟨some key, used, key, rfl, eq⟩

private theorem requiredCount (source : Source) (bits : List Bool)
    (size : bits.length = source.actors.val.length)
    (marked : ∀ i : Nat, bits[i]? = some true ↔ requiredAt source i = true) :
    (requiredPositions source).length = bits.countP id := by
  have positions : List.map Prod.snd (bits.zipIdx) = List.range source.actors.val.length := by
    rw [List.zipIdx_map_snd, size, List.range_eq_range']
  unfold requiredPositions
  rw [← List.countP_eq_length_filter, ← positions, List.countP_map]
  calc
    _ = bits.zipIdx.countP (id ∘ Prod.fst) := by
      apply List.countP_congr
      rintro ⟨bit, i⟩ used
      have info := List.mem_zipIdx used
      have inside : i < bits.length := by simpa using info.2.1
      have read : bits[i] = bit := by simpa using info.2.2.symm
      change requiredAt source i = true ↔ bit = true
      rw [← marked, List.getElem?_eq_getElem inside, read, Option.some.injEq]
    _ = _ := by rw [← List.countP_map, List.zipIdx_map_fst]

private theorem derefVec (vec : alloc.vec.Vec α) : vec.deref = vec.slice :=
  Slice.ext _ _ (by simp [alloc.vec.Vec.deref, alloc.vec.Vec.val])

/-- Both branches of the extracted check finish by marking the targets,
matching all required positions and accounting for the artifact groups. -/
private theorem finishTargets (source : Source) (artifact : Artifact) (before : Slice Bool)
    (h : ((do
      let (b, bits) ← mark_targets source.targets before
      if b then
        let result ← match_interfaces source.actors bits
        match result with
        | .Ok count =>
          let covered ← covers_imports artifact.import_counts count
          if covered then Result.ok (.Ok ()) else Result.ok (.Err .ImportCoverage)
        | .Err error => Result.ok (.Err error)
      else Result.ok (.Err .UnlinkedActor)) :
      Result (core.result.Result Unit Validator.check.linked.Error)) = .ok (.Ok ())) :
    ∃ bits count,
      Marks before.val bits.val ((source.targets.val.filter Target.foreign_covenant).map
        Target.linked_actor) ∧
      match_interfaces source.actors bits = .ok (.Ok count) ∧
      covers_imports artifact.import_counts count = .ok true := by
  obtain ⟨⟨b, bits⟩, marked, h⟩ := bindOk h
  obtain ⟨rfl, h⟩ := selected (by simp) h
  obtain ⟨result, matched, h⟩ := bindOk h
  cases result with
  | Err error => simp at h
  | Ok count =>
    obtain ⟨covered, coverage, h⟩ := bindOk h
    obtain ⟨rfl, _⟩ := selected (by simp) h
    have marks := targetScan source.targets 0#usize before bits marked
    exact ⟨bits, count, by simpa using marks, matched, coverage⟩

/-- Success gives ordered dependency equality, resolution and exact interface
coverage of the linked actor positions read by the compiler. -/
theorem sound (source : Source) (artifact : Artifact)
    (h : check source artifact = .ok (.Ok ())) : ReaderCoverage source artifact := by
  unfold check at h
  obtain ⟨b, deps, h⟩ := bindOk h
  obtain ⟨rfl, h⟩ := selected (by simp) h
  obtain ⟨initial, allocated, h⟩ := bindOk h
  have empty : initial.val = List.replicate source.actors.val.length false := flagsEmpty allocated
  simp only [lift, bind_ok, alloc.vec.Vec.deref_mut, derefVec] at h
  have finished : ∃ (bits : Slice Bool) (count : Usize),
      Marks initial.val bits.val (uses source) ∧
      match_interfaces source.actors bits = .ok (.Ok count) ∧
      covers_imports artifact.import_counts count = .ok true := by
    by_cases active : source.has_contracts = true
    · rw [ite_eq_left active] at h
      obtain ⟨⟨b, interim⟩, marked, h⟩ := bindOk h
      obtain ⟨rfl, h⟩ := selected (by simp) h
      obtain ⟨bits, count, targets, matched, covered⟩ := finishTargets source artifact interim h
      have refs := referenceScan source.references 0#usize initial.slice interim marked
      have marks := refs.append targets
      exact ⟨bits, count, by simpa [uses, active, alloc.vec.Vec.val] using marks, matched, covered⟩
    · rw [ite_eq_right active] at h
      obtain ⟨bits, count, targets, matched, covered⟩ := finishTargets source artifact initial.slice h
      exact ⟨bits, count, by simpa [uses, active, alloc.vec.Vec.val] using targets, matched, covered⟩
  obtain ⟨bits, count, marked, matched, covered⟩ := finished
  have size : bits.val.length = source.actors.val.length := by simp [marked.size, empty]
  have required : ∀ i : Nat, bits.val[i]? = some true ↔ requiredAt source i = true := by
    intro i
    rw [marked.bit, empty, requiredAt_iff]
    have never : (List.replicate source.actors.val.length false)[i]? ≠ some true := by
      rw [List.getElem?_replicate]
      split <;> simp
    simp [never]
  obtain ⟨interfaces, cardinality⟩ := interfaceScan source.actors bits 0#usize 0#usize count matched
  obtain ⟨nonempty, total⟩ := importScan artifact.import_counts 0#usize count covered
  refine ⟨(dependenciesEq deps).symm, ?_, ?_, by simpa using nonempty, ?_⟩
  · intro use used
    simpa [size] using marked.resolved use used
  · intro i needed
    exact interfaces i (by simp) ((required i).mpr needed)
  · rw [requiredCount source bits.val size required]
    simpa using cardinality.symm.trans total

private theorem requiredInRange {source : Source} {i : Nat}
    (h : i ∈ requiredPositions source) : i < source.actors.val.length :=
  List.mem_range.mp (List.mem_filter.mp h).1

variable {App Name : Type*}

/-- Distinct actor positions yield distinct full keys. Their matched rows
exhaust the flattened artifact map because the two row counts agree. -/
theorem ReaderCoverage.exactImports {source : Source} {artifact : Artifact}
    {keys : List (App × Name)} {groups : List (App × List (Name × Interface))}
    (coverage : ReaderCoverage source artifact)
    (reads : ReadsImports source artifact keys groups) : ExactImports source keys groups := by
  let required := requiredPositions source
  let rowAt (i : {i // i ∈ required}) : (App × Name) × Interface :=
    (keys[i.val]'(by rw [reads.keyCount]; exact requiredInRange i.property),
      source.actors.val[i.val]'(requiredInRange i.property) |>.expected)
  let expected := required.attach.map rowAt
  have requiredDistinct : required.Nodup := List.nodup_range.filter _
  have uniqueKeys : (expected.map Prod.fst).Nodup := by
    rw [List.map_map]
    apply requiredDistinct.attach.map
    intro i j eq
    exact Subtype.ext (reads.distinct.getElem_inj_iff.mp eq)
  have atRequired (key : App × Name) (iface : Interface) :
      (key, iface) ∈ expected ↔
      ∃ (i : Nat) (row : Actor), requiredAt source i = true ∧ keys[i]? = some key ∧
        source.actors.val[i]? = some row ∧ iface = row.expected := by
    constructor
    · intro found
      obtain ⟨i, _, eq⟩ := List.mem_map.mp found
      have needed := (List.mem_filter.mp i.property).2
      have inside := requiredInRange i.property
      have insideKeys : i.val < keys.length := by rwa [reads.keyCount]
      refine ⟨i.val, source.actors.val[i.val], needed, ?_, List.getElem?_eq_getElem inside, ?_⟩
      · rw [List.getElem?_eq_getElem insideKeys]
        exact congrArg (fun r : (App × Name) × Interface => some r.1) eq
      · exact (congrArg Prod.snd eq).symm
    · rintro ⟨i, row, needed, keyAt, get, rfl⟩
      have inside := (List.getElem?_eq_some_iff.mp get).1
      have inRequired : i ∈ required := List.mem_filter.mpr ⟨List.mem_range.mpr inside, needed⟩
      have insideKeys : i < keys.length := by rwa [reads.keyCount]
      refine List.mem_map.mpr ⟨⟨i, inRequired⟩, List.mem_attach _ _, Prod.ext ?_ ?_⟩
      · exact Option.some.inj ((List.getElem?_eq_getElem insideKeys).symm.trans keyAt)
      · exact congrArg Actor.expected
          (Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans get))
  have included : expected ⊆ importRows groups := by
    rintro ⟨key, iface⟩ found
    obtain ⟨i, row, needed, keyAt, rowAt, rfl⟩ := (atRequired key iface).mp found
    obtain ⟨observed, get, report⟩ := coverage.interfaces i needed
    have eq := Option.some.inj (get.symm.trans rowAt)
    exact reads.lookup i key row keyAt rowAt row.expected (eq ▸ report)
  have equalCount : expected.length = (importRows groups).length := by
    simp only [expected, List.length_map, List.length_attach]
    rw [coverage.cardinality, reads.counts, importRows, List.length_flatMap]
    simp only [List.length_map]
  have exactRows := ((uniqueKeys.of_map Prod.fst).subperm included).perm_of_length_le equalCount.ge
  refine ⟨?_, (exactRows.map Prod.fst).nodup_iff.mp uniqueKeys, ?_⟩
  · intro group inGroups empty
    have inCounts := List.mem_map_of_mem (f := fun group => group.2.length) inGroups
    rw [← reads.counts] at inCounts
    obtain ⟨count, found, countEq⟩ := List.mem_map.mp inCounts
    have positive := coverage.nonempty count found
    simp [empty] at countEq
    omega
  · intro key iface
    exact exactRows.symm.mem_iff.trans (atRequired key iface)

/-- With faithful key and count readers, success gives exact coverage of the
artifact's import map, including the exclusion of empty app groups. -/
theorem soundKeys (source : Source) (artifact : Artifact)
    (h : check source artifact = .ok (.Ok ()))
    {keys : List (App × Name)} {groups : List (App × List (Name × Interface))}
    (reads : ReadsImports source artifact keys groups) : ExactImports source keys groups :=
  (sound source artifact h).exactImports reads

end Links
