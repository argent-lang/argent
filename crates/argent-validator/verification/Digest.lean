import DigestSpec
import ReaderProof

open Aeneas Aeneas.Std Aeneas.Std.WP Validator ReaderProof
open Validator.check.access (Environment Input InputField State StateField Matched Syntax)
open Validator.check.terms (Tree Kind)
open DigestSpec

namespace Digest

/-! ## Positional reads and resolved fields -/

variable {A T S E : Type} {a : A} {tree : Tree A T S E} {api : Syntax A T S E}

local macro "read_result " run:ident " as " x:rcasesPat ", " read:ident : tactic =>
  `(tactic| (obtain ⟨$x, $read, next⟩ := bindOk $run; clear $run:ident; rename' next => $run:ident; try dsimp only at $run:ident))

local macro "read_some " run:ident " as " x:ident " with " read:ident : tactic =>
  `(tactic|
    (read_result $run as result, $read
     cases result
     case none => simp at $run:ident
     case' some $x:ident => try dsimp only at $run:ident))

local macro "read_true " run:ident " with " read:ident : tactic =>
  `(tactic|
    (read_result $run as test, $read
     cases test
     case false => simp at $run:ident
     case' true => try simp only [↓reduceIte] at $run:ident))

local macro "take_success " run:ident : tactic =>
  `(tactic| (split at $run:ident <;> try (solve | simp at $run:ident)))

local macro "kind_from " tag:ident " on " discriminant:term : tactic =>
  `(tactic| cases observed : $discriminant <;> rw [observed] at $tag:ident <;>
    first | rfl | simp at $tag:ident)

private theorem derefVal {α : Type*} (v : alloc.vec.Vec α) : v.deref.val = v.val := by
  simp [alloc.vec.Vec.deref]

private theorem stepIndex {i j : Usize} (run : (i + 1#usize : Result Usize) = .ok j) :
    j.val = i.val + 1 := by
  have h := UScalar.add_equiv i 1#usize
  rw [run] at h
  exact h.2.1

private theorem prevIndex {i j : Usize} (run : (i - 1#usize : Result Usize) = .ok j) :
    j.val = i.val - 1 := by
  have h := UScalar.sub_equiv i 1#usize
  rw [run] at h
  have := h.2.1
  change i.val = j.val + (1#usize : Usize).val at this
  simp at this
  omega

private theorem noByteEq {l r : Slice U8}
    (run : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 l r = .ok false) :
    l.val ≠ r.val := by
  have spec := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 l r
    (fun _ _ => by simp [spec_ok])
  rw [run, spec_ok] at spec
  intro same
  have eq := Slice.ext _ _ same
  simp [eq] at spec

private theorem acceptedIf {p : Prop} [Decidable p] {next : Result (Option α)} {x : α}
    (h : (if p then next else .ok none) = .ok (some x)) : p ∧ next = .ok (some x) := by
  by_cases hp : p <;> simp_all

private theorem trueIf {p : Prop} [Decidable p] {next : Result Bool}
    (h : (if p then next else .ok false) = .ok true) : p ∧ next = .ok true := by
  by_cases hp : p <;> simp_all

private theorem getSome {s : Slice α} {i : Usize} {x : α}
    (h : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) s i = .ok (some x)) :
    s.val[i.val]? = some x := by
  simpa [core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
    core.slice.index.Usize.get] using h

private theorem positionalSound {e child : E} {i : Usize}
    (h : check.access.positional tree a e i = .ok (some child)) : Child tree a e i child := by
  unfold check.access.positional at h
  read_result h as answer, read
  rcases answer with _ | ⟨label, actual⟩
  · simp at h
  simp only [core.slice.Slice.is_empty, bind_ok, decide_eq_true_eq] at h
  obtain ⟨empty, matched⟩ := acceptedIf h
  have eq : actual = child := Option.some.inj (Result.ok_injective matched)
  subst actual
  exact ⟨label, read, by simpa using empty⟩

private theorem callSound {e : E} {label : Slice U8} {arity : Usize}
    (h : check.access.call tree a e label arity = .ok true) : Named tree a e .Call arity (bytes label) := by
  unfold check.access.call at h
  read_result h as head, read
  have kind : head.kind = .Call := by
    cases hk : head.kind <;> simp_all [bind_ok]
  simp only [kind, bind_ok, ↓reduceIte] at h
  obtain ⟨ha, same⟩ := trueIf h
  exact ⟨head, read, kind, ha, congrArg bytes (byteEq _ _ same)⟩

private theorem identSound {e : E} {label : Slice U8}
    (h : check.access.ident tree a e label = .ok true) : Named tree a e .Ident 0#usize (bytes label) := by
  unfold check.access.ident at h
  read_result h as head, read
  have kind : head.kind = .Ident := by
    cases hk : head.kind <;> simp_all [bind_ok]
  simp only [kind, bind_ok, ↓reduceIte] at h
  obtain ⟨arity, same⟩ := trueIf h
  exact ⟨head, read, kind, arity, congrArg bytes (byteEq _ _ same)⟩

private theorem childIdentSound {parent : E} {i : Usize} {label : Slice U8}
    (h : check.access.child_ident tree a parent i label = .ok true) :
    ∃ e, Child tree a parent i e ∧ Named tree a e .Ident 0#usize (bytes label) := by
  unfold check.access.child_ident at h
  read_result h as answer, read
  cases answer with
  | none => simp at h
  | some child => exact ⟨child, positionalSound read, identSound h⟩

private theorem indexedSound {e handle index : E}
    (h : check.access.indexed tree a e = .ok (some (handle, index))) :
    Shape tree a e .Index 2#usize ∧ Child tree a e 0#usize handle ∧
      Child tree a e 1#usize index := by
  unfold check.access.indexed at h
  read_result h as head, read
  have kind : head.kind = .Index := by
    cases hk : head.kind <;> simp_all [bind_ok]
  simp only [kind, bind_ok, ↓reduceIte, decide_eq_true_eq] at h
  obtain ⟨arity, h⟩ := acceptedIf h
  read_result h as first, readFirst
  cases first with
  | none => simp at h
  | some first =>
    read_result h as second, readSecond
    cases second with
    | none => simp at h
    | some second =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective h))
      exact ⟨⟨head, read, kind, arity⟩, positionalSound readFirst, positionalSound readSecond⟩

/- A successful table read is at the first matching source span, even if the
   table contains multiple rows for that span. -/
private theorem siteLoopSound {rows : Slice ((Usize × Usize) × α)}
    {i last : Usize} {site found : Usize × Usize} {id : α}
    (run : check.access.site_lookup_loop rows site i = .ok last)
    (selected : rows.val[last.val]? = some (found, id)) :
    found = site ∧ i.val ≤ last.val ∧
      ∀ j, i.val ≤ j → j < last.val → (rows.val[j]?).map Prod.fst ≠ some site := by
  rw [check.access.site_lookup_loop.eq_1] at run
  by_cases inside : i < rows.len
  · simp only [ite_eq_left inside] at run
    read_result run as ⟨⟨start, stop⟩, value⟩, read
    have row := sliceIndex read
    obtain ⟨lo, hi⟩ := site
    change (if start = lo then
      if stop = hi then .ok i else (do
        let next ← i + 1#usize
        check.access.site_lookup_loop rows (lo, hi) next)
      else (do
        let next ← i + 1#usize
        check.access.site_lookup_loop rows (lo, hi) next)) = .ok last at run
    by_cases same : (start, stop) = (lo, hi)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      simp only [↓reduceIte, Result.ok.injEq] at run
      subst last
      rw [row] at selected
      exact ⟨congrArg Prod.fst (Option.some.inj selected).symm, le_rfl,
        fun _ lower upper => (Nat.not_lt_of_ge lower upper).elim⟩
    · have advance : (do
          let next ← i + 1#usize
          check.access.site_lookup_loop rows (lo, hi) next) = .ok last := by
        by_cases starts : start = lo
        · have stops : stop ≠ hi := fun eq => same (Prod.ext starts eq)
          rw [ite_eq_left starts, ite_eq_right stops] at run
          exact run
        · rw [ite_eq_right starts] at run
          exact run
      obtain ⟨next, added, rest⟩ := bindOk advance
      have nextVal : next.val = i.val + 1 := by simpa using stepIndex added
      obtain ⟨sameSite, within, first⟩ := siteLoopSound rest selected
      refine ⟨sameSite, by omega, ?_⟩
      intro j lower upper
      by_cases hj : j = i.val
      · subst j
        simpa only [row, Option.map_some, ne_eq, Option.some.injEq] using same
      · exact first j (by omega) upper
  · simp only [ite_eq_right inside, Result.ok.injEq] at run
    subst last
    have bound := List.getElem?_eq_some_iff.mp selected |>.1
    exact (inside (by simpa [Slice.len, Slice.length, UScalar.lt_equiv] using bound)).elim
termination_by rows.val.length - i.val
decreasing_by
  have bound : i.val < rows.val.length := by
    simpa [Slice.len, Slice.length, UScalar.lt_equiv] using inside
  omega

private theorem siteLookupSound {rows : Slice ((Usize × Usize) × α)}
    {site : Usize × Usize} {id : α}
    (h : check.access.site_lookup rows site = .ok (some id)) :
    ∃ row : Nat, rows.val[row]? = some (site, id) ∧
      ∀ j < row, (rows.val[j]?).map Prod.fst ≠ some site := by
  unfold check.access.site_lookup at h
  read_result h as last, run
  read_result h as answer, read
  rcases answer with _ | ⟨found, value⟩
  · simp at h
  have eq : value = id := Option.some.inj (Result.ok_injective h)
  subst value
  have selected := getSome read
  obtain ⟨rfl, _, first⟩ := siteLoopSound run selected
  exact ⟨last.val, selected, fun j upper => first j (Nat.zero_le _) upper⟩

private theorem inputSound {env : Environment} {e : E} {decl : Input}
    (h : check.access.input api a env e = .ok (some decl)) : Resolves api a env e decl := by
  unfold check.access.input at h
  read_result h as head, read
  read_result h as allowed, allowedBy
  obtain ⟨rfl, h⟩ := acceptedIf h
  have kind : head.kind = .Ident ∨ head.kind = .Field := by
    cases hk : head.kind <;> simp_all
  read_result h as site, span
  read_result h as answer, lookup
  cases answer with
  | none => simp at h
  | some id =>
    obtain ⟨row, selected, first⟩ := siteLookupSound lookup
    exact ⟨⟨head, read, kind⟩, site, id, span, ⟨row, selected, first⟩, by simpa only [derefVal] using getSome (s := env.inputs.deref) (i := id) h⟩

private theorem projectionPrefix {target : E}
    {components : alloc.vec.Vec (alloc.vec.Vec U8 × alloc.vec.Vec U8)}
    {start : Usize}
    (run : check.access.state.projection_loop tree a target components start = .ok components.len)
    (j : Usize) (lower : start.val ≤ j.val) (upper : j.val < components.val.length) :
    ComponentAt tree a components target j := by
  have inBounds : start < components.len := by
    simpa [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.val] using
      Nat.lt_of_le_of_lt lower upper
  have beforeEnd : start ≠ components.len := ne_of_lt inBounds
  rw [check.access.state.projection_loop.eq_1, ite_eq_left inBounds] at run
  read_result run as component, entry
  obtain ⟨label, binding⟩ := component
  read_result run as operand, observed
  cases operand with
  | none => simp_all
  | some pair =>
    obtain ⟨actual, child⟩ := pair
    read_result run as matchLabel, checkedLabel
    cases matchLabel with
    | false => simp_all
    | true =>
      simp only [eq_self, ite_true] at run
      read_result run as matchBinding, checkedBinding
      cases matchBinding with
      | false => simp_all
      | true =>
        simp only [eq_self, ite_true] at run
        read_result run as next, advanced
        have nextVal := stepIndex advanced
        by_cases first : j = start
        · subst j
          have same := byteEq _ _ checkedLabel
          exact ⟨label, binding, child, ReaderProof.sliceIndex entry,
            same ▸ observed, identSound checkedBinding⟩
        · have later : next.val ≤ j.val := by
            by_contra! smaller
            exact first (UScalar.eq_of_val_eq (by omega))
          exact projectionPrefix run j later upper
termination_by components.val.length - start.val
decreasing_by omega

/-- The extracted field projection uses the binding recorded for the selected
field and reconstructs all opened components in order. -/
private theorem projectionSound {env : Environment} {input : Input} {field : InputField}
    {target : E} (run : check.access.state.projection tree a env input field target = .ok true) :
    Projection tree a env input field target := by
  unfold check.access.state.projection at run
  cases access : field.access with
  | Unavailable => simp [access] at run
  | Physical label =>
    rw [access] at run
    cases origin : input.origin with
    | Active =>
      rw [origin] at run
      simpa only [Projection, access, origin] using identSound run
    | External index binding readsState direct =>
      rw [origin] at run
      read_result run as h, observed
      take_success run
      rename_i reads
      read_true run with tag
      have kind : h.kind = .Field := by kind_from tag on h.kind
      read_true run with compared
      take_success run
      simp only [Projection, access, origin]
      obtain ⟨receiver, child, binding⟩ := childIdentSound run
      exact ⟨reads, receiver, ⟨⟨h, observed, kind, by assumption, congrArg bytes (byteEq _ _ compared)⟩,
        child⟩, binding⟩
  | Opened id components =>
    rw [access] at run
    read_some run as state with selected
    read_result run as h, observed
    read_true run with tag
    have kind : h.kind = .Struct := by kind_from tag on h.kind
    read_true run with compared
    take_success run
    rename_i wrongArity
    have arity := bne_eq_false_iff_eq.mp (Bool.eq_false_of_not_eq_true wrongArity)
    read_result run as stop, ended
    have endEq : stop = components.len := by simpa using run
    subst stop
    simp only [Projection, access]
    exact ⟨state, by simpa only [derefVal] using getSome selected,
      ⟨h, observed, kind, arity, congrArg bytes (byteEq _ _ compared)⟩,
      fun i bound => projectionPrefix ended i (by simp) bound⟩

private theorem findFieldPrefix {input : Input} {spelling : Slice U8}
    {start stop : Usize} {v : alloc.vec.Vec InputField} {slot : InputField}
    (run : check.access.find_field_loop input spelling start = .ok (v, stop))
    (selected : v.val[stop.val]? = some slot) :
    start.val ≤ stop.val ∧ input.fields.val[stop.val]? = some slot ∧ slot.name.deref = spelling ∧
    ∀ j, start.val ≤ j → j < stop.val → ∀ earlier,
      input.fields.val[j]? = some earlier → earlier.name.deref ≠ spelling := by
  rw [check.access.find_field_loop.eq_1] at run
  by_cases inside : start < input.fields.len
  · rw [ite_eq_left inside] at run
    read_result run as field, read
    have entry : input.fields.val[start.val]? = some field := by
      simpa only [alloc.vec.Vec.val] using ReaderProof.sliceIndex read
    read_result run as same, compared
    cases same with
    | true =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run).symm
      rw [entry] at selected
      obtain rfl := Option.some.inj selected
      exact ⟨le_rfl, entry, byteEq _ _ compared,
        fun _ lower upper => (Nat.not_lt_of_ge lower upper).elim⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false] at run
      read_result run as next, advanced
      have nextVal := stepIndex advanced
      obtain ⟨lower, row, named, first⟩ := findFieldPrefix run selected
      refine ⟨by omega, row, named, ?_⟩
      intro j fromStart before earlier indexed
      by_cases atStart : j = start.val
      · subst j
        rw [entry] at indexed
        obtain rfl := Option.some.inj indexed
        exact fun same => noByteEq compared (congrArg Slice.val same)
      · exact first j (by omega) before earlier indexed
  · rw [ite_eq_right inside] at run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run).symm
    have bound := (List.getElem?_eq_some_iff.mp selected).1
    exact (inside (by simpa [UScalar.lt_equiv, alloc.vec.Vec.len_val] using bound)).elim
termination_by input.fields.val.length - start.val
decreasing_by
  have bound : start.val < input.fields.val.length := by
    simpa [UScalar.lt_equiv, alloc.vec.Vec.len_val] using inside
  omega

private theorem findFieldSound {input : Input} {spelling : Slice U8} {field : InputField}
    (run : check.access.find_field input spelling = .ok (some field)) :
    SelectsField input spelling field := by
  unfold check.access.find_field at run
  read_result run as pair, searched
  obtain ⟨v, stop⟩ := pair
  have selected : v.val[stop.val]? = some field := by simpa only [derefVal] using getSome run
  obtain ⟨_, row, label, first⟩ := findFieldPrefix searched selected
  exact ⟨stop.val, row, label, fun j upper => first j (Nat.zero_le _) upper⟩

/-! ## Hash and packing nodes -/

open Validator.check.access.digest in
private theorem unarySound {e arg : E} {label : Slice U8}
    (run : unary tree a e label = .ok (some arg)) : Unary tree a e arg (bytes label) := by
  unfold unary at run
  read_true run with callRead
  exact ⟨callSound callRead, positionalSound run⟩

private theorem hashSound {e payload : E}
    (run : check.access.digest.hash_payload tree a e = .ok (some payload)) : Hash tree a e payload := by
  unfold check.access.digest.hash_payload at run
  simp only [lift, bind_ok] at run
  read_some run as cast with outer
  exact ⟨cast, unarySound outer, unarySound run⟩

private theorem encodingSound {packing : check.access.Packing} {e value : E}
    (run : check.access.digest.unpack tree a packing e = .ok (some value)) :
    Encoding tree a e value packing := by
  cases packing <;> simp only [check.access.digest.unpack, lift, bind_ok] at run
  case Int => exact unarySound run
  case Temporal =>
    read_some run as int with outer
    exact ⟨int, unarySound outer, unarySound run⟩
  case Bool =>
    read_some run as int with outer
    exact ⟨int, unarySound outer, unarySound run⟩
  case Bytes => exact unarySound run
  case Unsupported => simp at run

private theorem emptySound {e : E}
    (run : check.access.digest.empty_payload tree a e = .ok true) : Empty tree a e := by
  unfold check.access.digest.empty_payload at run
  read_result run as shape, observed
  cases shape <;> try (solve | simp at run)
  case Array ty elements =>
    cases ty <;> try (solve | simp at run)
    case FixedBytes width =>
      dsimp only at run
      split at run
      · rename_i isZero
        have zero : width = 0#usize := UScalar.eq_of_val_eq isZero
        subst width
        exact ⟨elements, observed, by simpa [core.slice.Slice.is_empty] using run⟩
      · simp at run

private theorem concatSound {e left right : E}
    (run : check.access.digest.concatenation tree a e = .ok (some (left, right))) :
    Concat tree a e left right := by
  unfold check.access.digest.concatenation at run
  read_result run as h, observed
  read_true run with tag
  have kind : h.kind = .Add := by kind_from tag on h.kind
  simp only [bind_ok, decide_eq_true_eq] at run
  obtain ⟨arity, run⟩ := acceptedIf run
  read_some run as l with readLeft
  read_some run as r with readRight
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective run))
  exact ⟨⟨h, observed, kind, arity⟩, positionalSound readLeft, positionalSound readRight⟩

private theorem equalBytesOfNeFalse {x y : Slice U8}
    (run : core.cmp.impls.PartialEqShared.ne
      (Validator.Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) x y = .ok false) :
    x = y := by
  simp only [core.cmp.impls.PartialEqShared.ne,
    core.cmp.PartialEq.ne.default] at run
  read_result run as b, compared
  cases b
  · simp at run
  · exact byteEq _ _ compared

private theorem fieldSound {e receiver : E} {label : Slice U8}
    (run : check.access.digest.field_child tree a e label = .ok (some receiver)) :
    Field tree a e receiver (bytes label) := by
  unfold check.access.digest.field_child at run
  read_result run as h, observed
  read_true run with tag
  have kind : h.kind = .Field := by kind_from tag on h.kind
  read_result run as differs, compared
  cases differs <;> simp only [Bool.false_eq_true, ↓reduceIte] at run
  · take_success run
    have arity := bne_eq_false_iff_eq.mp (Bool.eq_false_of_not_eq_true
      ‹¬(h.arity != 1#usize) = true›)
    exact ⟨⟨h, observed, kind, arity, congrArg bytes (equalBytesOfNeFalse compared)⟩, positionalSound run⟩
  · simp at run

private theorem rootSound {e : E} {root : Option E}
    (run : check.access.digest.digest_root tree a e = .ok (some root)) :
    root = some e ∧ ∃ label, Named tree a e .Ident 0#usize label := by
  unfold check.access.digest.digest_root at run
  read_result run as h, observed
  read_true run with tag
  have kind : h.kind = .Ident := by kind_from tag on h.kind
  simp only [bind_ok, decide_eq_true_eq] at run
  obtain ⟨arity, run⟩ := acceptedIf run
  exact ⟨(Option.some.inj (Result.ok_injective run)).symm, bytes h.name,
    h, observed, kind, arity, rfl⟩

private theorem sameRootSound {x y : E} {left right : Name}
    (run : check.access.digest.same_root tree a x y = .ok true)
    (hn : Named tree a x .Ident 0#usize left)
    (hm : Named tree a y .Ident 0#usize right) : left = right := by
  obtain ⟨l, hl, _, _, rfl⟩ := hn
  obtain ⟨r, hr, _, _, rfl⟩ := hm
  simp only [check.access.digest.same_root, hl, hr, bind_ok] at run
  exact congrArg bytes (byteEq _ _ run)

private theorem takeNext {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) :
    l.take (i + 1) = l.take i ++ [x] := by
  obtain ⟨bound, hx⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.take_succ_eq_append_getElem bound, hx]

private theorem getVec {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (run : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) v.deref i = .ok (some x)) :
    v.val[i.val]? = some x := by
  simpa only [derefVal] using getSome run

private theorem pathSound {env : Environment} {e root : E} {path : Slice (Usize × Usize)}
    {n : Usize} (run : check.access.digest.path_root tree a env e path n = .ok (some root))
    (label : Name) (named : Named tree a root .Ident 0#usize label) :
    FieldPath tree a env (some label) (path.val.take n.val) e := by
  rw [check.access.digest.path_root.eq_1] at run
  by_cases zero : n = 0#usize
  · subst n
    simp only [↓reduceIte, Result.ok.injEq, Option.some.injEq] at run
    subst root
    exact .root rfl named
  · rw [ite_eq_right zero] at run
    read_result run as i, subtracted
    read_result run as pair, entry
    obtain ⟨id, index⟩ := pair
    read_some run as state with selected
    read_some run as field with fieldRead
    read_some run as base with baseRead
    have ix := prevIndex subtracted
    have before : i.val < n.val := by
      have nz : n.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
      omega
    have ns : n.val = i.val + 1 := by omega
    rw [ns, takeNext (sliceIndex entry)]
    exact .field (getVec selected) (getVec fieldRead)
      (pathSound run label named) (fieldSound baseRead)
termination_by n.val

private theorem pushContents {v w : alloc.vec.Vec α} {x : α}
    (run : v.push x = .ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at run
  dsimp only at run
  split at run
  · obtain rfl := Result.ok_injective run
    simp [alloc.vec.Vec.val, alloc.vec.Vec.from, List.concat_eq_append]
  · simp at run

private theorem appendLoopSound {path : Slice (Usize × Usize)} {v w : alloc.vec.Vec (Usize × Usize)}
    {i : Usize} (run : check.access.digest.append_path_loop path v i = .ok w) :
    w.val = v.val ++ path.val.drop i.val := by
  rw [check.access.digest.append_path_loop.eq_1] at run
  by_cases inside : i < path.len
  · rw [ite_eq_left inside] at run
    read_result run as x, entry
    read_result run as pushed, push
    read_result run as next, step
    have nextIndex := stepIndex step
    have bound : i.val < path.val.length := inside
    have drop := List.drop_eq_getElem_cons (l := path.val) bound
    have cell := (List.getElem?_eq_some_iff.mp (sliceIndex entry)).2
    rw [appendLoopSound run, pushContents push, nextIndex, drop, cell]
    simp
  · rw [ite_eq_right inside] at run
    have atEnd : path.val.length ≤ i.val := Nat.le_of_not_gt inside
    obtain rfl := Result.ok_injective run
    simp [List.drop_of_length_le atEnd]
termination_by path.val.length - i.val
decreasing_by omega

private theorem appendPathSound {path : Slice (Usize × Usize)} {id index : Usize}
    {v : alloc.vec.Vec (Usize × Usize)} (run : check.access.digest.append_path path id index = .ok v) :
    v.deref.val = path.val ++ [(id, index)] := by
  unfold check.access.digest.append_path at run
  read_result run as copied, copiedRead
  rw [derefVal, pushContents run, appendLoopSound copiedRead]
  rfl

/-! ## Recursive packing checks -/

/- A successful result at the limit of a chain already occurred in the
chain. The recursive proofs can therefore reason about successful reads. -/
private def Accepts (run : Result X) (postcondition : X → Prop) : Prop :=
  ∀ x, run = .ok x → postcondition x

section
unseal Result

private theorem acceptsAdmissible (P : X → Prop) :
    Lean.Order.admissible (fun run : Result X => Accepts run P) := by
  intro chain ordered each x returned
  exact each _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem ordered returned) x rfl

end

private theorem acceptsThree {α β γ R : Type*} (P : α → β → γ → R → Prop) :
    Lean.Order.admissible (fun f : α → β → γ → Result R =>
      ∀ x y z, Accepts (f x y z) (P x y z)) :=
  Lean.Order.admissible_pi_apply (fun x (f : β → γ → Result R) => ∀ y z, Accepts (f y z) (P x y z))
    (fun x => Lean.Order.admissible_pi_apply (fun y (f : γ → Result R) => ∀ z, Accepts (f z) (P x y z))
      (fun y => Lean.Order.admissible_pi_apply (fun z r => Accepts r (P x y z))
        (fun _ => acceptsAdmissible _)))

private theorem acceptsFour {α β γ δ R : Type*} (P : α → β → γ → δ → R → Prop) :
    Lean.Order.admissible (fun f : α → β → γ → δ → Result R =>
      ∀ x y z w, Accepts (f x y z w) (P x y z w)) :=
  Lean.Order.admissible_pi_apply
    (fun x (f : β → γ → δ → Result R) => ∀ y z w, Accepts (f y z w) (P x y z w))
    (fun x => acceptsThree (P x))

private theorem fromRootMap {root : Option E} {P Q : Option Name → Prop}
    (sound : FromRoot tree a root P) (extend : ∀ label, P label → Q label) :
    FromRoot tree a root Q := by
  cases root with
  | none => exact fun label => extend label (sound label)
  | some root =>
    obtain ⟨label, named, work⟩ := sound
    exact ⟨label, named, extend (some label) work⟩

private theorem rootNameUnique {e : E} {l r : Name}
    (left : Named tree a e .Ident 0#usize l) (right : Named tree a e .Ident 0#usize r) : l = r := by
  obtain ⟨h, read, _, _, rfl⟩ := left
  obtain ⟨j, readAgain, _, _, rfl⟩ := right
  cases Result.ok_injective (read.symm.trans readAgain)
  rfl

/-- Every direct leaf uses the same root spelling, and the nested digests
follow the declaration path and the same field-order rule as the outer one. -/
theorem authoredSound {env : Environment} {id : Usize} {e : E}
    {path : Slice (Usize × Usize)} {root : Option E}
    (run : check.access.digest.authored_hash tree a env id e path = .ok (some root)) :
    FromRoot tree a root (fun label => AuthoredHash tree a env label id path.val e) := by
  let hashPost := fun (id : Usize) (e : E) (path : Slice (Usize × Usize)) (res : Option (Option E)) =>
    ∀ root, res = some root → FromRoot tree a root (fun label => AuthoredHash tree a env label id path.val e)
  let partsPost := fun (id n : Usize) (e : E) (path : Slice (Usize × Usize)) (res : Option (Option E)) =>
    ∀ root state, res = some root → env.states.val[id.val]? = some state → n.val ≤ state.fields.val.length →
      FromRoot tree a root
        (fun label => AuthoredParts tree a env label id path.val (state.fields.val.take n.val) e)
  let partPost := fun (id i : Usize) (e : E) (path : Slice (Usize × Usize)) (res : Option (Option E)) =>
    ∀ root state field, res = some root → env.states.val[id.val]? = some state →
      state.fields.val[i.val]? = some field →
      FromRoot tree a root (fun label => AuthoredPart tree a env label id path.val i.val field e)
  have correct : ∀ id e path, Accepts (check.access.digest.authored_hash tree a env id e path)
      (hashPost id e path) := by
    apply check.access.digest.authored_hash.fixpoint_induct tree a env
      (fun f => ∀ id e path, Accepts (f id e path) (hashPost id e path))
      (fun f => ∀ id n e path, Accepts (f id n e path) (partsPost id n e path))
      (fun f => ∀ id i e path, Accepts (f id i e path) (partPost id i e path))
    · exact acceptsThree hashPost
    · exact acceptsFour partsPost
    · exact acceptsFour partPost
    · intro f ih id target path res h root returned
      subst res
      read_some h as state with stateRead
      read_some h as payload with payloadRead
      have table := getVec stateRead
      have ordered := ih id state.fields.len payload path _ h root state rfl table (by rfl)
      exact fromRootMap ordered fun label parts =>
        .hash table (hashSound payloadRead) (by simpa only [alloc.vec.Vec.len_val, List.take_length] using parts)
    · intro f g ih part id n payload path res h root state returned stateRead bound
      subst res
      dsimp only at h
      by_cases empty : n = 0#usize
      · subst n
        simp only [↓reduceIte] at h
        read_true h with emptyRead
        obtain rfl := Option.some.inj (Result.ok_injective h)
        exact fun _ => .empty (emptySound emptyRead)
      rw [ite_eq_right empty] at h
      by_cases one : n = 1#usize
      · subst n
        simp only [↓reduceIte] at h
        have first : 0 < state.fields.val.length := by
          change 1 ≤ state.fields.val.length at bound
          omega
        have read := List.getElem?_eq_getElem first
        have packed := part id 0#usize payload path _ h root state _ rfl stateRead read
        have fields : state.fields.val.take 1 = [state.fields.val[0]] := by
          simpa using takeNext read
        exact fromRootMap packed fun label packedPart => by
          change AuthoredParts tree a env label id path.val (state.fields.val.take 1) payload
          rw [fields]
          exact .one packedPart
      rw [ite_eq_right one] at h
      read_some h as pair with concatRead
      obtain ⟨left, right⟩ := pair
      read_result h as i, subtracted
      read_some h as rightRoot with rightRead
      read_some h as leftRoot with leftRead
      have ix := prevIndex subtracted
      have lo : 1 < n.val := by
        have nz : n.val ≠ 0 := fun eq => empty (UScalar.eq_of_val_eq eq)
        have no : n.val ≠ 1 := fun eq => one (UScalar.eq_of_val_eq eq)
        omega
      have ns : n.val = i.val + 1 := by omega
      have inside : i.val < state.fields.val.length := by omega
      have fieldRead := List.getElem?_eq_getElem inside
      have leftPacked := ih id i left path _ leftRead leftRoot state rfl stateRead (by omega)
      have rightPacked := part id i right path _ rightRead rightRoot state _ rfl stateRead fieldRead
      have extend : ∀ label : Option Name,
          AuthoredParts tree a env label id path.val (state.fields.val.take i.val) left →
          AuthoredPart tree a env label id path.val i.val state.fields.val[i.val] right →
          AuthoredParts tree a env label id path.val (state.fields.val.take n.val) payload := by
        intro label leftParts rightPart
        rw [ns, takeNext fieldRead]
        have length : (state.fields.val.take i.val).length = i.val := by rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt inside)]
        exact .snoc (List.length_pos_iff.mp (by omega)) (concatSound concatRead) leftParts
          (by simpa only [length] using rightPart)
      cases leftRoot with
      | none =>
        cases rightRoot <;> simp only [Result.ok.injEq, Option.some.injEq] at h <;> subst root
        all_goals exact fromRootMap rightPacked (fun label rightPart =>
          extend label (leftPacked label) rightPart)
      | some l =>
        cases rightRoot with
        | none =>
          simp only [Result.ok.injEq, Option.some.injEq] at h
          subst root
          exact fromRootMap leftPacked fun label leftParts =>
            extend label leftParts (rightPacked label)
        | some r =>
          read_true h with same
          obtain rfl := Option.some.inj (Result.ok_injective h)
          obtain ⟨leftLabel, leftName, leftParts⟩ := leftPacked
          obtain ⟨rightLabel, rightName, rightPart⟩ := rightPacked
          obtain rfl := sameRootSound same leftName rightName
          exact ⟨leftLabel, leftName, extend (some leftLabel) leftParts rightPart⟩
    · intro f ih id i target path res h root state field returned stateRead fieldRead
      subst res
      read_some h as actualState with readState
      have eq := Option.some.inj ((getVec readState).symm.trans stateRead)
      subst actualState
      read_some h as actualField with readField
      have eq := Option.some.inj ((getVec readField).symm.trans fieldRead)
      subst actualField
      read_some h as retained with packed
      cases slot : field.slot with
      | Virtual => simp [slot] at h
      | Direct =>
        rw [slot] at h
        read_some h as base with getBase
        read_some h as actualRoot with pathRead
        obtain ⟨rfl, label, named⟩ := rootSound h
        refine ⟨label, named, .direct slot (encodingSound packed) ?_ (fieldSound getBase)⟩
        simpa only [Slice.len_val, Slice.length, List.take_length] using pathSound pathRead label named
      | Expanded nested =>
        rw [slot] at h
        read_result h as nextPath, appended
        have inside := ih nested retained nextPath.deref _ h root rfl
        exact fromRootMap inside fun label nestedHash =>
          .expanded slot rfl stateRead fieldRead (encodingSound packed) (by simpa only [appendPathSound appended] using nestedHash)
  exact correct id e path _ run root rfl

private theorem inputPartSound {env : Environment} {input : Input} {field : StateField} {e : E}
    (run : check.access.digest.input_part tree a env input field e = .ok true) :
    InputPart tree a env input field e := by
  unfold check.access.digest.input_part at run
  read_some run as slot with selectSlot
  read_some run as retained with packing
  refine ⟨slot, retained, findFieldSound selectSlot, encodingSound packing, ?_⟩
  cases kind : field.slot with
  | Virtual => simp [kind] at run
  | Direct =>
    rw [kind] at run
    exact projectionSound run
  | Expanded nested =>
    rw [kind] at run
    cases access : slot.access with
    | Unavailable => simp [access, bind_ok] at run
    | Physical label => simp [access, bind_ok] at run
    | Opened id components =>
      simp only [access, bind_ok, ↓reduceIte] at run
      exact ⟨⟨id, components, rfl⟩, identSound run⟩

private theorem takeSlice {xs out : Slice X} {n : Usize} (inside : n.val ≤ xs.val.length)
    (run : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice X) xs ⟨n⟩ = .ok out) :
    out.val = xs.val.take n.val := by
  rw [Slice.index_SliceIndexRangeToUsizeSliceInst] at run
  obtain ⟨found, observed, spec⟩ := specReturn (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
    ⟨n⟩ xs (by exact inside))
  obtain rfl := Result.ok_injective (run.symm.trans observed)
  simpa [List.slice] using spec.1

private theorem inputPartsSound {env : Environment} {input : Input} {fields : Slice StateField} {e : E}
    (run : check.access.digest.input_parts tree a env input fields e = .ok true) :
    Ordered tree a (InputPart tree a env input) fields.val e := by
  rw [check.access.digest.input_parts.eq_1] at run
  by_cases empty : fields.len = 0#usize
  · rw [ite_eq_left empty] at run
    have zero : fields.val.length = 0 := congrArg UScalar.val empty
    rw [List.length_eq_zero_iff.mp zero]
    exact .empty (emptySound run)
  rw [ite_eq_right empty] at run
  by_cases one : fields.len = 1#usize
  · rw [ite_eq_left one] at run
    read_result run as field, entry
    have oneField : fields.val.length = 1 := congrArg UScalar.val one
    have read := takeNext (sliceIndex entry)
    change fields.val.take 1 = fields.val.take 0 ++ [field] at read
    rw [List.take_of_length_le (Nat.le_of_eq oneField)] at read
    rw [read]
    exact .one (inputPartSound run)
  rw [ite_eq_right one] at run
  read_some run as pair with concatRead
  obtain ⟨left, right⟩ := pair
  read_result run as i, subtracted
  read_result run as field, entry
  read_true run with packed
  read_result run as earlier, sliced
  have ix : i.val = fields.val.length - 1 := prevIndex subtracted
  have lo : 1 < fields.val.length := by
    have nz : fields.val.length ≠ 0 := fun eq => empty (UScalar.eq_of_val_eq eq)
    have no : fields.val.length ≠ 1 := fun eq => one (UScalar.eq_of_val_eq eq)
    omega
  have contents := takeSlice (by omega) sliced
  have size : earlier.val.length = i.val := by
    rw [contents, List.length_take, Nat.min_eq_left (by omega)]
  have read := takeNext (sliceIndex entry)
  rw [List.take_of_length_le (by omega)] at read
  rw [read, ← contents]
  exact .snoc (List.length_pos_iff.mp (by omega)) (concatSound concatRead)
    (inputPartsSound run) (inputPartSound packed)
termination_by fields.val.length
decreasing_by omega

private def FieldPackable (env : Environment) (field : StateField) : Prop :=
  field.packing ≠ .Unsupported ∧
  match field.slot with
  | .Direct => True
  | .Expanded id => Packable env id
  | .Virtual => False

-- The extractor passes each component of the environment separately.
local macro "admissible_argument" : term =>
  `(@Lean.Order.admissible_pi_apply _ _ (fun _ => by
    repeat' (refine @Lean.Order.instCCPOPi _ _ (fun _ => ?_))
    infer_instance))

/-- The helper reference is restricted to states whose full declaration
tree can be packed. This check itself does not inspect the helper body. -/
private theorem packableSound {env : Environment} {id : Usize}
    (run : check.access.digest.packable env id = .ok true) : Packable env id := by
  let loopPost := fun (env : Environment) (state : State) (i : Usize)
      (out : alloc.vec.Vec StateField × Usize) =>
    out.1 = state.fields ∧ (out.2 = state.fields.len →
      ∀ j field, i.val ≤ j → state.fields.val[j]? = some field → FieldPackable env field)
  let fieldPost := fun env field b => b = true → FieldPackable env field
  let statePost := fun env id b => b = true → Packable env id
  have correct : ∀ env id, Accepts (check.access.digest.packable env id) (statePost env id) := by
    apply check.access.digest.packable.fixpoint_induct
      (fun f => ∀ inputs sites active locals outputs states digests types dims state i,
        Accepts (f inputs sites active locals outputs states digests types dims state i)
          (loopPost ⟨inputs, sites, active, locals, outputs, states, digests, types, dims⟩ state i))
      (fun f => ∀ env field, Accepts (f env field) (fieldPost env field))
      (fun f => ∀ env id, Accepts (f env id) (statePost env id))
    · refine admissible_argument (fun u (f : _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → Result (alloc.vec.Vec StateField × Usize)) =>
        ∀ s a l o v d t m st i,
        Accepts (f s a l o v d t m st i) (loopPost ⟨u, s, a, l, o, v, d, t, m⟩ st i)) fun u => ?_
      refine admissible_argument (fun s (f : _ → _ → _ → _ → _ → _ → _ → _ → _ → Result (alloc.vec.Vec StateField × Usize)) =>
        ∀ a l o v d t m st i,
        Accepts (f a l o v d t m st i) (loopPost ⟨u, s, a, l, o, v, d, t, m⟩ st i)) fun s => ?_
      refine admissible_argument (fun a (f : _ → _ → _ → _ → _ → _ → _ → _ → Result (alloc.vec.Vec StateField × Usize)) =>
        ∀ l o v d t m st i,
        Accepts (f l o v d t m st i) (loopPost ⟨u, s, a, l, o, v, d, t, m⟩ st i)) fun a => ?_
      refine admissible_argument (fun l (f : _ → _ → _ → _ → _ → _ → _ → Result (alloc.vec.Vec StateField × Usize)) =>
        ∀ o v d t m st i,
        Accepts (f o v d t m st i) (loopPost ⟨u, s, a, l, o, v, d, t, m⟩ st i)) fun l => ?_
      refine admissible_argument (fun o (f : _ → _ → _ → _ → _ → _ → Result (alloc.vec.Vec StateField × Usize)) =>
        ∀ v d t m st i,
        Accepts (f v d t m st i) (loopPost ⟨u, s, a, l, o, v, d, t, m⟩ st i)) fun o => ?_
      refine admissible_argument (fun v (f : _ → _ → _ → _ → _ → Result (alloc.vec.Vec StateField × Usize)) =>
        ∀ d t m st i,
        Accepts (f d t m st i) (loopPost ⟨u, s, a, l, o, v, d, t, m⟩ st i)) fun v => ?_
      refine admissible_argument (fun d (f : _ → _ → _ → _ → Result (alloc.vec.Vec StateField × Usize)) =>
        ∀ t m st i,
        Accepts (f t m st i) (loopPost ⟨u, s, a, l, o, v, d, t, m⟩ st i)) fun d => ?_
      exact acceptsFour (loopPost ⟨u, s, a, l, o, v, d, ·, ·⟩ · ·)
    · exact Lean.Order.admissible_pi_apply (fun env (f : StateField → Result Bool) => ∀ field, Accepts (f field) (fieldPost env field))
        (fun env => Lean.Order.admissible_pi_apply (fun field r => Accepts r (fieldPost env field))
          (fun _ => acceptsAdmissible _))
    · exact Lean.Order.admissible_pi_apply (fun env (f : Usize → Result Bool) => ∀ id, Accepts (f id) (statePost env id))
        (fun env => Lean.Order.admissible_pi_apply (fun id r => Accepts r (statePost env id))
          (fun _ => acceptsAdmissible _))
    · intro loop fieldCheck ih fieldSound inputs sites active locals outputs states digests types dims state i out h
      dsimp only at h ⊢
      by_cases inside : i < state.fields.len
      · rw [ite_eq_left inside] at h
        read_result h as field, entry
        read_result h as good, checked
        cases good with
        | false =>
          simp only [Bool.false_eq_true, ite_false, Result.ok.injEq] at h
          subst out
          exact ⟨rfl, fun ended => (ne_of_lt inside ended).elim⟩
        | true =>
          simp only [↓reduceIte] at h
          read_result h as next, step
          obtain ⟨fieldsEq, later⟩ := ih inputs sites active locals outputs states digests types dims state next out h
          refine ⟨fieldsEq, fun ended j item lower row => ?_⟩
          by_cases first : j = i.val
          · subst j
            obtain rfl := Option.some.inj (row.symm.trans (sliceIndex entry))
            exact fieldSound _ _ true checked rfl
          · exact later ended j item (by have := stepIndex step; omega) row
      · rw [ite_eq_right inside] at h
        obtain rfl := Result.ok_injective h
        refine ⟨rfl, fun _ j field lower read => ?_⟩
        have bound := (List.getElem?_eq_some_iff.mp read).1
        have past : state.fields.val.length ≤ i.val := Nat.le_of_not_gt inside
        omega
    · intro recur ih env field b h returned
      subst b
      have supported : field.packing ≠ .Unsupported := by
        intro unsupported
        simp [unsupported, bind_ok] at h
      have hasSlot : (match field.slot with
          | .Direct => True
          | .Expanded id => Packable env id
          | .Virtual => False) := by
        have success : (match field.slot with
            | .Direct => Result.ok true
            | .Expanded id => recur env id
            | .Virtual => Result.ok false) = .ok true := by
          cases hp : field.packing <;> simp_all [bind_ok] <;> assumption
        cases hs : field.slot with
        | Direct => trivial
        | Expanded nested => exact ih env nested true (by simpa only [hs] using success) rfl
        | Virtual => simp [hs] at success
      exact ⟨supported, hasSlot⟩
    · intro loop ih env id b h returned
      subst b
      read_some h as state with stateRead
      read_result h as out, visited
      obtain ⟨fields, stop⟩ := out
      obtain ⟨rfl, all⟩ := ih env.inputs env.input_sites env.active_fields env.locals env.outputs env.states
        env.digest_sites env.type_sites env.dimensions state 0#usize (fields, stop) visited
      have ended : stop = state.fields.len := by simpa using h
      have checked : ∀ field ∈ state.fields.val, FieldPackable env field := by
        intro field member
        obtain ⟨j, ij⟩ := List.mem_iff_getElem?.mp member
        exact all ended j field (Nat.zero_le _) ij
      refine .state (getVec stateRead) ?_ ?_
      · intro field member
        obtain ⟨supported, slot⟩ := checked field member
        exact ⟨supported, fun hv => by simp [hv] at slot⟩
      · intro field member nested hs
        exact by simpa only [hs] using (checked field member).2
  exact correct env id true run rfl

private theorem helperCallSound {env : Environment} {id : Usize} {value target : E} {hit : Matched E}
    (run : check.access.digest.helper tree a env id value target = .ok (some hit)) :
    ∃ state arg, env.states.val[id.val]? = some state ∧ Packable env id ∧
      Unary tree a target arg (bytes state.digest_helper.deref) ∧ Obligations hit (some (value, arg)) (some id) := by
  unfold check.access.digest.helper at run
  read_some run as state with stateRead
  read_true run with callRead
  read_true run with packed
  simp only [check.access.Matched.new, bind_ok] at run
  read_some run as arg with operandRead
  obtain rfl := Option.some.inj (Result.ok_injective run)
  exact ⟨state, arg, getVec stateRead, packableSound packed,
    ⟨callSound callRead, positionalSound operandRead⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

/- These two continuations appear at several places in the extracted
checker. Each is inverted once, independently of how it was reached. -/
private theorem singletonBranch {env : Environment} {handle target : E} {hit : Matched E}
    (run : (do
      let found ← check.access.input api a env handle
      match found with
      | none => Result.ok none
      | some decl =>
        if decl.authored then
          if core.option.Option.is_some decl.range then Result.ok none
          else
            let state ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice State)
              env.states.deref decl.state
            match state with
            | none => Result.ok none
            | some state =>
              let payload ← check.access.digest.hash_payload api.termsTreeInst a target
              match payload with
              | none => Result.ok none
              | some payload =>
                let valid ← check.access.digest.input_parts api.termsTreeInst a env decl state.fields.deref payload
                if valid then
                  let m ← check.access.Matched.new E
                  Result.ok (some m)
                else Result.ok none
        else Result.ok none) = .ok (some hit)) :
    ∃ decl state payload, Resolves api a env handle decl ∧ decl.authored = true ∧ decl.range = none ∧
      env.states.val[decl.state.val]? = some state ∧ Hash api.termsTreeInst a target payload ∧
      Ordered api.termsTreeInst a (InputPart api.termsTreeInst a env decl) state.fields.val payload ∧
      Obligations hit none none := by
  read_some run as decl with resolved
  obtain ⟨authored, run⟩ := acceptedIf run
  have singleton : decl.range = none := by
    cases h : decl.range <;> simp [h, core.option.Option.is_some] at run ⊢
  simp [singleton, core.option.Option.is_some] at run
  read_some run as state with stateRead
  read_some run as payload with hashRead
  read_true run with packed
  read_result run as newHit, created
  obtain rfl := Option.some.inj (Result.ok_injective run)
  simp only [check.access.Matched.new, Result.ok.injEq] at created
  subst newHit
  exact ⟨decl, state, payload, inputSound resolved, authored, singleton, getVec stateRead,
    hashSound hashRead, by simpa only [derefVal] using inputPartsSound packed, ⟨rfl, rfl, rfl, rfl⟩⟩

private theorem inlineBranch {env : Environment} {id : Usize} {value target : E} {hit : Matched E}
    (run : (do
      let packed ← check.access.digest.authored_hash tree a env id target
        (Std.Array.empty (Usize × Usize)).to_slice
      match packed with
      | none => Result.ok none
      | some root =>
        let matched ← check.access.Matched.new E
        match root with
        | none => Result.ok (some matched)
        | some e => Result.ok (some { matched with pair := some (value, e) })) = .ok (some hit)) :
    ∃ root, FromRoot tree a root (fun label => AuthoredHash tree a env label id [] target) ∧
      Obligations hit (root.map (fun e => (value, e))) none := by
  read_some run as root with packed
  refine ⟨root, authoredSound packed, ?_⟩
  read_result run as matched, created
  simp only [check.access.Matched.new, Result.ok.injEq] at created
  subst matched
  cases root <;> simp only [Result.ok.injEq, Option.some.injEq] at run <;>
    subst hit <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem activeInputSound {env : Environment} {decl : Input}
    (run : check.access.active_input env = .ok (some decl)) : env.inputs.val[0]? = some decl := by
  unfold check.access.active_input at run
  read_result run as empty, tested
  cases empty
  · simp only [Bool.false_eq_true, ite_false] at run
    read_result run as first, entry
    obtain rfl := Option.some.inj (Result.ok_injective run)
    exact sliceIndex entry
  · simp at run

private theorem physicalSource {env : Environment} {value : E} {label : alloc.vec.Vec U8}
    {decl : Input} {slot : InputField} {physical : alloc.vec.Vec U8}
    (active : check.access.active_field api a env value = .ok (some label))
    (declRead : check.access.active_input env = .ok (some decl))
    (fieldRead : check.access.find_field decl label.deref = .ok (some slot))
    (binding : slot.access = .Physical physical) : InlineSource api a env value := by
  unfold check.access.active_field at active
  read_result active as site, siteRead
  exact Or.inr ⟨site, label, decl, slot, physical, siteRead, siteLookupSound active,
    activeInputSound declRead, findFieldSound fieldRead, binding⟩

/-- A successful access check preserves the operand and selected state,
and validates either inline packing or the exact generated-helper call. -/
theorem sound : Sound := by
  intro A T S E api a env source target hit run
  unfold check.access.digest.digest at run
  read_result run as head, headRead
  take_success run
  rename_i wrongArity
  have arity := bne_eq_false_iff_eq.mp (Bool.eq_false_of_not_eq_true wrongArity)
  have sourceShape : ∃ h, api.termsTreeInst.head a source = .ok h ∧ h.arity = 1#usize :=
    ⟨head, headRead, arity⟩
  read_some run as value with valueRead
  have operand := positionalSound valueRead
  simp only [lift, bind_ok] at run
  read_result run as isState, stateTest
  cases isState with
  | true =>
    simp only [↓reduceIte] at run
    read_some run as handle with handleRead
    have stateCall : Unary api.termsTreeInst a value handle (spelling "state") :=
      ⟨callSound stateTest, positionalSound handleRead⟩
    have singleton : ∀ decl state payload, Resolves api a env handle decl →
        decl.authored = true → decl.range = none → env.states.val[decl.state.val]? = some state →
        Hash api.termsTreeInst a target payload →
        Ordered api.termsTreeInst a (InputPart api.termsTreeInst a env decl) state.fields.val payload →
        Obligations hit none none → Lowering api a env source target hit :=
      fun _ _ _ resolved authored range table hashes fields obligations =>
        .input sourceShape operand stateCall resolved authored range table hashes fields obligations
    read_result run as indexed, indexRead
    rcases indexed with _ | ⟨array, index⟩
    · obtain ⟨decl, state, payload, resolved, authored, range, selected, hashes, fields, obligations⟩ :=
        singletonBranch run
      exact singleton decl state payload resolved authored range selected hashes fields obligations
    · read_result run as ranged, arrayRead
      cases ranged with
      | none =>
        obtain ⟨decl, state, payload, resolved, authored, range, selected, hashes, fields, obligations⟩ :=
          singletonBranch run
        exact singleton decl state payload resolved authored range selected hashes fields obligations
      | some decl =>
        cases rangeRead : decl.range with
        | none =>
          simp only [rangeRead, core.option.Option.is_some] at run
          obtain ⟨decl, state, payload, resolved, authored, range, selected, hashes, fields, obligations⟩ :=
            singletonBranch run
          exact singleton decl state payload resolved authored range selected hashes fields obligations
        | some range =>
          simp only [rangeRead, core.option.Option.is_some] at run
          obtain ⟨shape, base, subscript⟩ := indexedSound indexRead
          obtain ⟨state, arg, selected, packable, call, obligations⟩ := helperCallSound run
          exact .helper sourceShape operand
            (.inr ⟨handle, array, index, decl, range, stateCall, shape, base, subscript,
              inputSound arrayRead, rangeRead, rfl⟩)
            selected packable call obligations
  | false =>
    simp only [Bool.false_eq_true, ite_false] at run
    read_result run as site, siteRead
    read_some run as id with resolved
    have atSite : SiteState api a env value id := ⟨site, siteRead, siteLookupSound resolved⟩
    have doneHelper : check.access.digest.helper api.termsTreeInst a env id value target = .ok (some hit) →
        Lowering api a env source target hit := by
      intro checked
      obtain ⟨state, arg, selected, packable, call, obligations⟩ := helperCallSound checked
      exact .helper sourceShape operand (.inl atSite) selected packable call obligations
    have doneInline : ∀ root, InlineSource api a env value →
        FromRoot api.termsTreeInst a root (fun label => AuthoredHash api.termsTreeInst a env label id [] target) →
        Obligations hit (root.map (fun e => (value, e))) none → Lowering api a env source target hit :=
      fun _ sourceRead packed obligations => .inline sourceShape operand atSite sourceRead packed obligations
    read_result run as valueHead, readValue
    read_result run as tag, identTag
    read_result run as isIdent, identTest
    cases isIdent with
    | true =>
      simp only [↓reduceIte] at run
      have kind : valueHead.kind = .Ident := by
        cases tag
        · simp at identTest
        · kind_from identTag on valueHead.kind
      have size : valueHead.arity = 0#usize := by
        cases tag
        · simp at identTest
        · simpa using identTest
      have stable : InlineSource api a env value := .inl ⟨valueHead, readValue, kind, size⟩
      read_result run as fieldLabel, active
      cases fieldLabel with
      | none =>
        obtain ⟨root, packed, obligations⟩ :=
          inlineBranch (tree := api.termsTreeInst) (id := id) (value := value) run
        exact doneInline root stable packed obligations
      | some label =>
        read_some run as decl with activeDecl
        read_some run as slot with readSlot
        cases access : slot.access with
        | Physical physical =>
          simp only [access, bind_ok, ↓reduceIte] at run
          obtain ⟨root, packed, obligations⟩ :=
            inlineBranch (tree := api.termsTreeInst) (id := id) (value := value) run
          exact doneInline root stable packed obligations
        | Unavailable =>
          simp only [access, bind_ok, Bool.false_eq_true, ite_false] at run
          exact doneHelper run
        | Opened opened components =>
          simp only [access, bind_ok, Bool.false_eq_true, ite_false] at run
          exact doneHelper run
    | false =>
      simp only [Bool.false_eq_true, ite_false] at run
      read_result run as fieldLabel, active
      read_result run as inline, inlineTest
      cases inline with
      | false =>
        simp only [Bool.false_eq_true, ite_false] at run
        exact doneHelper run
      | true =>
        simp only [↓reduceIte] at run
        cases fieldLabel with
        | none => simp at inlineTest
        | some label =>
          read_some inlineTest as decl with readDecl
          read_some inlineTest as slot with readSlot
          cases access : slot.access <;> simp [access] at inlineTest
          case Physical physical =>
            obtain ⟨root, packed, obligations⟩ :=
          inlineBranch (tree := api.termsTreeInst) (id := id) (value := value) run
            exact doneInline root (physicalSource active readDecl readSlot access) packed obligations

/-! ## Evaluation of the certified packing -/

section Execution

open DigestSpec.Execution

variable {V : Type} {ops : Primitives V} {eval : E → V → Prop}

private def pathRecord (ops : Primitives V) (env : Environment) (root : V) (path : Path) : Option V :=
  path.foldlM (fun receiver (id, index) => do
    let state ← env.states.val[id.val]?
    let field ← state.fields.val[index.val]?
    pure (ops.field receiver (bytes field.name.deref))) root

private theorem pathRecordStep {env : Environment} {path : Path} {root receiver : V}
    {id index : Usize} {state : State} {field : StateField}
    (base : pathRecord ops env root path = some receiver)
    (stateRead : env.states.val[id.val]? = some state)
    (fieldRead : state.fields.val[index.val]? = some field) :
    pathRecord ops env root (path ++ [(id, index)]) =
      some (ops.field receiver (bytes field.name.deref)) := by
  unfold pathRecord at base ⊢
  rw [List.foldlM_append, base]
  simp [stateRead, fieldRead]

private theorem pathEvaluates {env : Environment} {root : V} {rootLabel : Option Name}
    {e : E} {path : Path} (sem : Evaluation tree a ops eval)
    (binding : ∀ {label e}, rootLabel = some label → Named tree a e .Ident 0#usize label → eval e root)
    (read : FieldPath tree a env rootLabel path e) :
    ∀ record, pathRecord ops env root path = some record → eval e record := by
  induction read with
  | root selected named =>
    intro record run
    have same : root = record := Option.some.inj run
    rw [← same]
    exact binding selected named
  | field stateRead fieldRead _ projection recurse =>
    intro record run
    cases baseRead : pathRecord ops env root _ with
    | none =>
      unfold pathRecord at run baseRead
      rw [List.foldlM_append, baseRead] at run
      simp at run
    | some receiver =>
      rw [pathRecordStep baseRead stateRead fieldRead] at run
      obtain rfl := Option.some.inj run
      exact sem.field projection (recurse receiver baseRead)

private theorem supportedEncoding {e value : E} {packing : check.access.Packing}
    (packed : Encoding tree a e value packing) : packing ≠ .Unsupported := by
  intro unsupported
  rw [unsupported] at packed
  exact packed

private theorem fieldsAppend {env : Environment} {record : V}
    {fields : List StateField} {field : StateField} {xs ys : Bytes}
    (earlier : FieldsBytes ops env record fields xs) (last : LeafBytes ops env record field ys) :
    FieldsBytes ops env record (fields ++ [field]) (xs ++ ys) := by
  refine FieldsBytes.rec
    (motive_1 := fun _ _ _ _ => True)
    (motive_2 := fun record fields xs _ => LeafBytes ops env record field ys →
      FieldsBytes ops env record (fields ++ [field]) (xs ++ ys))
    (motive_3 := fun _ _ _ _ => True)
    (by intros; trivial) ?_ ?_ (by intros; trivial) (by intros; trivial) earlier last
  · intro record last
    simpa using (FieldsBytes.cons last .empty)
  · intro record first xs rest zs head _ _ recurse last
    simpa only [List.cons_append, List.append_assoc] using (FieldsBytes.cons head (recurse last))

/-- The authored state declaration and its runtime value determine a single
ordered payload. This needs no property of the hash beyond being a function. -/
theorem state_bytes_unique {env : Environment} {record : V} {id : Usize} {xs ys : Bytes}
    (first : StateBytes ops env record id xs) (second : StateBytes ops env record id ys) :
    xs = ys := by
  refine StateBytes.rec
    (motive_1 := fun record id xs _ => ∀ ys, StateBytes ops env record id ys → xs = ys)
    (motive_2 := fun record fields xs _ => ∀ ys, FieldsBytes ops env record fields ys → xs = ys)
    (motive_3 := fun record field xs _ => ∀ ys, LeafBytes ops env record field ys → xs = ys)
    ?_ ?_ ?_ ?_ ?_ first ys second
  · intro id state record payload read _ recurse other otherRead
    cases otherRead with
    | state readAgain packed =>
      obtain rfl := Option.some.inj (read.symm.trans readAgain)
      exact recurse _ packed
  · intro record other otherRead
    cases otherRead
    rfl
  · intro record field xs rest ys _ _ headEq tailEq other otherRead
    cases otherRead with
    | cons head tail =>
      rw [headEq _ head, tailEq _ tail]
  · intro field record slot _ other otherRead
    cases otherRead with
    | direct => rfl
    | expanded h => rw [slot] at h; cases h
  · intro field nested record payload slot _ _ recurse other otherRead
    cases otherRead with
    | direct h => rw [slot] at h; cases h
    | expanded h _ inner =>
      obtain rfl := check.access.Slot.Expanded.inj (slot.symm.trans h)
      rw [recurse _ inner]

private theorem authoredEvaluatesAt {env : Environment} {id : Usize} {target : E}
    {root : V} {rootLabel : Option Name} {path : Path}
    (sem : Evaluation tree a ops eval)
    (binding : ∀ {label e}, rootLabel = some label → Named tree a e .Ident 0#usize label → eval e root)
    (packed : AuthoredHash tree a env rootLabel id path target) :
    ∀ record, pathRecord ops env root path = some record →
      ∃ payload, StateBytes ops env record id payload ∧ eval target (ops.array (ops.blake3 payload)) := by
  refine AuthoredHash.rec
    (motive_1 := fun id path target _ => ∀ record,
      pathRecord ops env root path = some record → ∃ payload,
        StateBytes ops env record id payload ∧ eval target (ops.array (ops.blake3 payload)))
    (motive_2 := fun _ path fields e _ => ∀ record,
      pathRecord ops env root path = some record → ∃ payload,
        FieldsBytes ops env record fields payload ∧ eval e (ops.array payload))
    (motive_3 := fun _ path _ field e _ => ∀ record,
      pathRecord ops env root path = some record → ∃ chunk,
        LeafBytes ops env record field chunk ∧ eval e (ops.array chunk))
    ?_ ?_ ?_ ?_ ?_ ?_ packed
  · intro e payload path id state selected hash _ recurse record atPath
    obtain ⟨xs, source, retained⟩ := recurse record atPath
    exact ⟨xs, .state selected source, sem.hash hash retained⟩
  · intro payload path id empty record _
    exact ⟨[], .empty, sem.empty empty⟩
  · intro path field payload id _ recurse record atPath
    obtain ⟨xs, chunk, retained⟩ := recurse record atPath
    exact ⟨xs, fieldsAppend .empty chunk, retained⟩
  · intro earlier e left right path field id _ concat _ _ leftRec rightRec record atPath
    obtain ⟨xs, sourceLeft, keptLeft⟩ := leftRec record atPath
    obtain ⟨ys, sourceRight, keptRight⟩ := rightRec record atPath
    exact ⟨xs ++ ys, fieldsAppend sourceLeft sourceRight, sem.concat concat keptLeft keptRight⟩
  · intro e value path receiver index id field direct encode readPath project record atPath
    have read := pathEvaluates sem binding readPath record atPath
    exact ⟨_, .direct direct (supportedEncoding encode), sem.encode encode (sem.field project read)⟩
  · intro nested index e value path slot id field state expanded _ selected fieldRead encode _ recurse record atPath
    obtain ⟨xs, childBytes, keptChild⟩ := recurse _ (pathRecordStep atPath selected fieldRead)
    exact ⟨_, .expanded expanded (supportedEncoding encode) childBytes, sem.encode encode keptChild⟩

/-- Inline packing hashes the source record's ordered bytes when the
returned operand comparison identifies the same runtime value. If there is
no returned operand, the theorem holds for any source record. -/
theorem inline_executes {env : Environment} {id : Usize} {target : E} {root : Option E} {record : V}
    (sem : Evaluation tree a ops eval)
    (sameName : ∀ {x y label}, Named tree a x .Ident 0#usize label →
      Named tree a y .Ident 0#usize label → eval x record → eval y record)
    (compared : ∀ e, root = some e → eval e record)
    (packed : FromRoot tree a root (fun label => AuthoredHash tree a env label id [] target)) :
    ∃ payload, StateBytes ops env record id payload ∧ eval target (ops.array (ops.blake3 payload)) := by
  cases root with
  | none =>
    exact authoredEvaluatesAt sem (fun h => by cases h) (packed none) record rfl
  | some representative =>
    obtain ⟨label, named, packed⟩ := packed
    refine authoredEvaluatesAt sem ?_ packed record rfl
    intro actual e h ident
    obtain rfl := Option.some.inj h
    exact sameName named ident (compared representative rfl)

private theorem forall₂Append {R : X → Y → Prop} {xs : List X} {ys : List Y} {x : X} {y : Y}
    (earlier : List.Forall₂ R xs ys) (last : R x y) :
    List.Forall₂ R (xs ++ [x]) (ys ++ [y]) := by
  induction earlier with
  | nil => exact .cons last .nil
  | cons head _ recurse => exact .cons head recurse

private theorem inputPartEvaluates {env : Environment} {input : Input} {field : StateField} {e : E}
    {slotValue : InputField → V} (sem : Evaluation tree a ops eval)
    {fields : List StateField} (bindings : InputBindings tree a env input fields eval slotValue)
    (member : field ∈ fields)
    (part : InputPart tree a env input field e) :
    ∃ slot, SelectsField input field.name.deref slot ∧
      eval e (ops.array (ops.encode field.packing (slotValue slot))) := by
  obtain ⟨slot, retained, selected, packed, read⟩ := part
  refine ⟨slot, selected, sem.encode packed ?_⟩
  cases shape : field.slot with
  | Direct => exact bindings.direct member selected shape (by simpa only [shape] using read)
  | Virtual => simp [shape] at read
  | Expanded nested =>
    simp only [shape] at read
    obtain ⟨⟨id, components, opened⟩, named⟩ := read
    exact bindings.expanded member selected shape opened named

private theorem inputPartsEvaluate {env : Environment} {input : Input} {fields : List StateField} {e : E}
    {slotValue : InputField → V} (sem : Evaluation tree a ops eval)
    (bindings : InputBindings tree a env input fields eval slotValue)
    (parts : Ordered tree a (InputPart tree a env input) fields e) :
    ∃ payload, InputBytes ops input slotValue fields payload ∧ eval e (ops.array payload) := by
  induction parts with
  | empty shape => exact ⟨[], ⟨[], .nil, rfl⟩, sem.empty shape⟩
  | one part =>
    obtain ⟨slot, selected, packed⟩ := inputPartEvaluates sem bindings (by simp) part
    exact ⟨_, ⟨[_], .cons ⟨slot, selected, rfl⟩ .nil, by simp⟩, packed⟩
  | snoc _ concat _ part recurse =>
    obtain ⟨xs, ⟨chunks, earlier, rfl⟩, packedLeft⟩ := recurse
      ⟨fun m => bindings.direct (List.mem_append_left _ m),
        fun m => bindings.expanded (List.mem_append_left _ m)⟩
    obtain ⟨slot, selected, packedRight⟩ := inputPartEvaluates sem bindings (by simp) part
    refine ⟨_, ⟨chunks ++ [_], forall₂Append earlier ⟨slot, selected, rfl⟩, ?_⟩,
      sem.concat concat packedLeft packedRight⟩
    simp

private theorem selectedSlotUnique {input : Input} {label : Slice U8} {left right : InputField}
    (l : SelectsField input label left) (r : SelectsField input label right) : left = right := by
  obtain ⟨i, lhs, leftName, firstLeft⟩ := l
  obtain ⟨j, rhs, rightName, firstRight⟩ := r
  rcases lt_trichotomy i j with before | same | after
  · exact (firstRight i before left lhs leftName).elim
  · subst j
    exact Option.some.inj (lhs.symm.trans rhs)
  · exact (firstLeft j after right rhs rightName).elim

theorem input_bytes_unique {input : Input} {slotValue : InputField → V} {fields : List StateField}
    {xs ys : Bytes} (left : InputBytes ops input slotValue fields xs)
    (right : InputBytes ops input slotValue fields ys) : xs = ys := by
  obtain ⟨l, lfields, rfl⟩ := left
  obtain ⟨r, rfields, rfl⟩ := right
  have chunks : l = r := by
    induction lfields generalizing r with
    | nil => cases rfields; rfl
    | cons matched _ recurse =>
      cases rfields with
      | cons matchedAgain rest =>
        obtain ⟨left, selectedLeft, rfl⟩ := matched
        obtain ⟨right, selectedRight, rfl⟩ := matchedAgain
        rw [selectedSlotUnique selectedLeft selectedRight, recurse _ rest]
  rw [chunks]

/-- Inline singleton packing hashes the encoded slot values in source
declaration order under the binding established by the input prelude. -/
theorem singleton_executes {env : Environment} {input : Input} {state : State}
    {target payload : E} {slotValue : InputField → V}
    (sem : Evaluation tree a ops eval)
    (bindings : InputBindings tree a env input state.fields.val eval slotValue)
    (hash : Hash tree a target payload)
    (parts : Ordered tree a (InputPart tree a env input) state.fields.val payload) :
    ∃ data, InputBytes ops input slotValue state.fields.val data ∧ eval target (ops.array (ops.blake3 data)) := by
  obtain ⟨data, sourceBytes, retainedBytes⟩ := inputPartsEvaluate sem bindings parts
  exact ⟨data, sourceBytes, sem.hash hash retainedBytes⟩

end Execution
end Digest
