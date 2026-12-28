import FieldReadSpec
import Access

open Aeneas Aeneas.Std Aeneas.Std.WP Validator ReaderProof FieldReadSpec
open check.access
open check.terms (Head Tree Kind)
open AccessSpec
open check.access.range (input_slot)
open Access (positionalSound callSound childIdentSound identSound inputSound
  indexedSound siteLookupSound checkedIndexSound covenantSlotSound offsetSound inputSlotSound)

namespace FieldRead

variable {A T S E : Type} {a : A} {tree : Tree A T S E}
variable {api : Syntax A T S E}

-- Invert one successful reader operation and keep its returned observation.
local macro "read_result " run:ident " as " x:rcasesPat " with " read:ident : tactic =>
  `(tactic| (obtain ⟨$x, $read, next⟩ := bindOk $run; clear $run:ident; rename' next => $run:ident; try dsimp only at $run:ident))

local macro "read_some " run:ident " as " x:ident " with " read:ident : tactic =>
  `(tactic|
    (read_result $run as result with $read
     cases result
     case none => simp at $run:ident
     case' some $x:ident => try dsimp only at $run:ident))

local macro "read_true " run:ident " with " read:ident : tactic =>
  `(tactic|
    (read_result $run as test with $read
     cases test
     case false => simp at $run:ident
     case' true => try simp only [↓reduceIte] at $run:ident))

local macro "take_success " run:ident : tactic =>
  `(tactic| (split at $run:ident <;> try (solve | simp at $run:ident)))

local macro "kind_from " tag:ident " on " discriminant:term : tactic =>
  `(tactic| cases observed : $discriminant <;> rw [observed] at $tag:ident <;>
    first | rfl | simp at $tag:ident)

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

private theorem derefVal {α : Type*} (v : alloc.vec.Vec α) : v.deref.val = v.val := by
  simp [alloc.vec.Vec.deref]

private theorem stepIndex {i j : Usize} (run : (i + 1#usize : Result Usize) = .ok j) :
    j.val = i.val + 1 := by
  have h := UScalar.add_equiv i 1#usize
  rw [run] at h
  exact h.2.1

private theorem noByteEq {l r : Slice U8}
    (run : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 l r = .ok false) :
    l.val ≠ r.val := by
  have spec := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 l r
    (fun _ _ => by simp [spec_ok])
  rw [run, spec_ok] at spec
  intro same
  have eq := Slice.ext _ _ same
  simp [eq] at spec

private theorem byteComparison {l r : Slice U8} {flag : Bool}
    (run : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 l r = .ok flag) :
    l = r ↔ flag = true := by
  cases flag
  · simp only [Bool.false_eq_true, iff_false]
    exact fun eq => noByteEq run (congrArg Slice.val eq)
  · simp only [iff_true, eq_self]
    exact byteEq _ _ run

private theorem inputIndexSound {input : Input} {target : E}
    (run : check.access.input_index tree a input target = .ok true) :
    InputIndex tree a input target := by
  unfold check.access.input_index at run
  cases mode : input.origin with
  | Active =>
    rw [mode] at run
    read_result run as h with observed
    read_true run with tag
    have kind : h.kind = .ActiveInputIndex := by kind_from tag on h.kind
    simp only [InputIndex, mode]
    exact ⟨h, observed, kind, by simpa using run⟩
  | External spelling binding readsState directType =>
    rw [mode] at run
    exact (by simpa only [InputIndex, mode] using identSound run)

/-! ## Output and field resolution -/

private theorem atomSound {flag : Bool} {error : check.access.Error} {hit : Matched E}
    (run : check.access.atom E flag error = .ok (.Ok (some hit))) :
    flag = true ∧ Atom hit := by
  cases flag
  · simp [check.access.atom] at run
  · simp [check.access.atom, check.access.Matched.new] at run
    subst hit
    simp [Atom]

private theorem outputPathSound {output : Output} {localId : Usize} {member : Option (Slice U8)}
    {accepted : Bool} (run : check.access.range.output_path output localId member = .ok accepted) :
    OutputPath output localId member ↔ accepted = true := by
  unfold check.access.range.output_path at run
  by_cases same : output.local = localId
  · rw [ite_eq_left same] at run
    cases own : output.member <;> cases member
    all_goals
      simp only [own] at run
      simp only [OutputPath, same, own, true_and, Option.map_none, Option.map_some]
    all_goals try (solve | simp_all)
    simpa using byteComparison (by simpa only [check.access.same_name] using run)
  · rw [ite_eq_right same] at run
    have eq := Result.ok_injective run
    subst accepted
    simp [OutputPath, same]

private theorem findOutputSound {outputs : Slice Output} {localId : Usize}
    {member : Option (Slice U8)} {i : Usize} {out : Output}
    (run : check.access.range.find_output outputs localId member i = .ok (some out)) :
    ∃ row : Nat, i.val ≤ row ∧ outputs.val[row]? = some out ∧ OutputPath out localId member ∧
      ∀ j, i.val ≤ j → j < row → ∀ earlier,
        outputs.val[j]? = some earlier → ¬ OutputPath earlier localId member := by
  rw [check.access.range.find_output.eq_1] at run
  read_some run as output with selected
  have entry := getSome selected
  read_result run as accepted with tested
  cases accepted with
  | true =>
    have eq : output = out := by simpa using run
    subst output
    exact ⟨i.val, le_rfl, entry, (outputPathSound tested).mpr rfl,
      fun _ lower upper => (Nat.not_lt_of_ge lower upper).elim⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at run
    read_result run as next with added
    have nextVal := stepIndex added
    obtain ⟨row, lower, finish, path, first⟩ := findOutputSound run
    refine ⟨row, by omega, finish, path, ?_⟩
    intro j fromStart before earlier indexed
    by_cases atStart : j = i.val
    · subst j
      rw [entry] at indexed
      obtain rfl := Option.some.inj indexed
      exact fun path => Bool.false_ne_true ((outputPathSound tested).mp path)
    · exact first j (by omega) before earlier indexed
termination_by outputs.val.length - i.val
decreasing_by
  have inside := (List.getElem?_eq_some_iff.mp entry).1
  omega

private theorem outputLookupSound {env : Environment} {root : E} {member : Option (Slice U8)}
    {output : Output}
    (run : (do
      let site ← api.site a root
      let row ← site_lookup env.locals.deref site
      match row with
      | none => .ok none
      | some localId => check.access.range.find_output env.outputs.deref localId member 0#usize)
      = .ok (some output)) :
    ∃ (site : Usize × Usize) (localId : Usize) (row : Nat), api.site a root = .ok site ∧ FirstSite env.locals.deref site localId ∧
      env.outputs.val[row]? = some output ∧ OutputPath output localId member ∧
      ∀ j < row, ∀ earlier, env.outputs.val[j]? = some earlier → ¬ OutputPath earlier localId member := by
  read_result run as site with observed
  read_some run as localId with resolved
  obtain ⟨row, _, selected, path, first⟩ := findOutputSound run
  rw [derefVal] at selected first
  exact ⟨site, localId, row, observed, siteLookupSound resolved, selected, path,
    fun j upper => first j (Nat.zero_le _) upper⟩

private theorem outputSound {env : Environment} {handle : E} {output : Output}
    (run : check.access.range.output api a env handle = .ok (some output)) :
    ResolvesOutput api a env handle output := by
  unfold check.access.range.output at run
  read_result run as h with observed
  cases kind : h.kind <;> rw [kind] at run <;> try (solve | simp at run)
  case Ident =>
    simp only [bind_ok, decide_eq_true_eq, ↓reduceIte] at run
    take_success run
    have arity : h.arity = 0#usize := by assumption
    obtain ⟨site, localId, row, resolved⟩ := outputLookupSound run
    exact ⟨handle, none, site, localId, row, ⟨h, observed, kind, arity⟩, Or.inl ⟨rfl, rfl⟩,
      resolved⟩
  case Field =>
    read_some run as sectionNode with sectionChild
    read_result run as sh with sectionHead
    read_true run with sectionTag
    have sectionKind : sh.kind = .Field := by kind_from sectionTag on sh.kind
    simp only [lift, bind_ok] at run
    read_true run with sectionName
    read_some run as root with rootChild
    read_result run as rh with rootHead
    read_true run with rootTag
    have rootKind : rh.kind = .Ident := by kind_from rootTag on rh.kind
    simp only [bind_ok, decide_eq_true_eq] at run
    take_success run
    have arity : rh.arity = 0#usize := by assumption
    obtain ⟨site, localId, row, resolved⟩ := outputLookupSound run
    refine ⟨root, some h.name, site, localId, row, ⟨rh, rootHead, rootKind, arity⟩,
      Or.inr ⟨sectionNode, h, sh, observed, kind, rfl, positionalSound sectionChild,
        sectionHead, sectionKind, ?_, positionalSound rootChild⟩, resolved⟩
    rw [byteEq _ _ sectionName]
    rfl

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
  read_result run as component with entry
  obtain ⟨label, binding⟩ := component
  read_result run as operand with observed
  cases operand with
  | none => simp_all
  | some pair =>
    obtain ⟨actual, child⟩ := pair
    read_result run as matchLabel with checkedLabel
    cases matchLabel with
    | false => simp_all
    | true =>
      simp only [eq_self, ite_true] at run
      read_result run as matchBinding with checkedBinding
      cases matchBinding with
      | false => simp_all
      | true =>
        simp only [eq_self, ite_true] at run
        read_result run as next with advanced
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
theorem projectionSound {env : Environment} {input : Input} {field : InputField}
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
      read_result run as h with observed
      take_success run
      rename_i reads
      read_true run with tag
      have kind : h.kind = .Field := by kind_from tag on h.kind
      read_true run with compared
      take_success run
      simp only [Projection, access, origin]
      exact ⟨reads, ⟨h, observed, kind, by assumption, congrArg bytes (byteEq _ _ compared)⟩,
        childIdentSound run⟩
  | Opened id components =>
    rw [access] at run
    read_some run as state with selected
    read_result run as h with observed
    read_true run with tag
    have kind : h.kind = .Struct := by kind_from tag on h.kind
    read_true run with compared
    take_success run
    rename_i wrongArity
    have arity := bne_eq_false_iff_eq.mp (Bool.eq_false_of_not_eq_true wrongArity)
    read_result run as stop with ended
    have endEq : stop = components.len := by simpa using run
    subst stop
    simp only [Projection, access]
    exact ⟨state, by simpa only [derefVal] using getSome selected,
      ⟨h, observed, kind, arity, congrArg bytes (byteEq _ _ compared)⟩,
      fun i bound => projectionPrefix ended i (by simp) bound⟩

private theorem findFieldPrefix {input : Input} {spelling : Slice U8}
    {start stop : Usize} {v : alloc.vec.Vec InputField}
    (run : check.access.find_field_loop input spelling start = .ok (v, stop)) :
    v = input.fields ∧
    (∀ slot, v.val[stop.val]? = some slot → slot.name.deref = spelling) ∧
    ∀ j, start.val ≤ j → j < stop.val → ∀ earlier,
      input.fields.val[j]? = some earlier → earlier.name.deref ≠ spelling := by
  rw [check.access.find_field_loop.eq_1] at run
  by_cases inside : start < input.fields.len
  · rw [ite_eq_left inside] at run
    read_result run as field with read
    have entry : input.fields.val[start.val]? = some field := by
      simpa only [alloc.vec.Vec.val] using ReaderProof.sliceIndex read
    read_result run as same with compared
    cases same with
    | true =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run).symm
      refine ⟨rfl, ?_,
        fun _ lower upper => (Nat.not_lt_of_ge lower upper).elim⟩
      intro slot selected
      rw [entry] at selected
      obtain rfl := Option.some.inj selected
      exact byteEq _ _ compared
    | false =>
      simp only [Bool.false_eq_true, ite_false] at run
      read_result run as next with advanced
      have nextVal := stepIndex advanced
      obtain ⟨equal, named, first⟩ := findFieldPrefix run
      refine ⟨equal, named, ?_⟩
      intro j fromStart before earlier indexed
      by_cases atStart : j = start.val
      · subst j
        rw [entry] at indexed
        obtain rfl := Option.some.inj indexed
        exact fun same => noByteEq compared (congrArg Slice.val same)
      · exact first j (by omega) before earlier indexed
  · rw [ite_eq_right inside] at run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run).symm
    refine ⟨rfl, ?_, fun _ lower upper => (Nat.not_lt_of_ge lower upper).elim⟩
    intro slot selected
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
  read_result run as pair with searched
  obtain ⟨v, stop⟩ := pair
  have selected : v.val[stop.val]? = some field := by simpa only [derefVal] using getSome run
  obtain ⟨rfl, label, first⟩ := findFieldPrefix searched
  exact ⟨stop.val, selected, label _ selected, fun j upper => first j (Nat.zero_le _) upper⟩

private theorem noField {input : Input} {label : Slice U8}
    (run : check.access.find_field input label = .ok none) :
    ∀ field, ¬ SelectsField input label field := by
  unfold check.access.find_field at run
  read_result run as pair with searched
  obtain ⟨v, stop⟩ := pair
  have missing : v.val[stop.val]? = none := by
    simpa [core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
      core.slice.index.Usize.get, derefVal] using run
  obtain ⟨rfl, _, first⟩ := findFieldPrefix searched
  intro field selected
  obtain ⟨i, atI, matched, _⟩ := selected
  have endOfList := List.getElem?_eq_none_iff.mp missing
  have inList := (List.getElem?_eq_some_iff.mp atI).1
  exact first i (Nat.zero_le _) (by omega) _ atI matched

private theorem activeInputSound {env : Environment} {input : Input}
    (run : check.access.active_input env = .ok (some input)) :
    env.inputs.val[0]? = some input := by
  unfold check.access.active_input at run
  read_result run as empty with tested
  cases empty
  · simp only [Bool.false_eq_true, ite_false] at run
    read_result run as first with entry
    have eq : first = input := by simpa using run
    subst first
    simpa [alloc.vec.Vec.val] using ReaderProof.sliceIndex entry
  · simp at run

private theorem checkedSome {answer : Option (Matched E)} {error : check.access.Error}
    {hit : Matched E} (run : check.access.checked answer error = .ok (.Ok (some hit))) :
    answer = some hit := by
  cases answer <;> simp_all [check.access.checked]

private theorem componentPrefix {components : Slice (alloc.vec.Vec U8 × alloc.vec.Vec U8)}
    {spelling : Slice U8} {start stop : Usize} {label binding : alloc.vec.Vec U8}
    (run : check.access.lookup_name_loop components spelling start = .ok stop)
    (selected : components.val[stop.val]? = some (label, binding)) :
    start.val ≤ stop.val ∧ label.deref = spelling ∧
    ∀ j, start.val ≤ j → j < stop.val → ∀ earlier,
      components.val[j]? = some earlier → earlier.1.deref ≠ spelling := by
  rw [check.access.lookup_name_loop.eq_1] at run
  by_cases inside : start < components.len
  · rw [ite_eq_left inside] at run
    read_result run as pair with read
    obtain ⟨actual, target⟩ := pair
    have entry := ReaderProof.sliceIndex read
    change Std.bind (check.access.same_name actual.deref spelling) (fun equal =>
      if equal then .ok start else Std.bind (start + 1#usize)
        (check.access.lookup_name_loop components spelling)) = .ok stop at run
    read_result run as equal with checked
    cases equal with
    | true =>
      have eq : start = stop := by simpa using run
      subst stop
      rw [entry] at selected
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj selected)
      exact ⟨le_rfl, byteEq _ _ checked,
        fun _ lower upper => (Nat.not_lt_of_ge lower upper).elim⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false] at run
      read_result run as next with advanced
      have nextVal := stepIndex advanced
      obtain ⟨lower, same, first⟩ := componentPrefix run selected
      refine ⟨by omega, same, ?_⟩
      intro j fromStart upper earlier read
      by_cases atStart : j = start.val
      · subst j
        rw [entry] at read
        obtain rfl := Option.some.inj read
        exact fun same => noByteEq checked (congrArg Slice.val same)
      · exact first j (by omega) upper earlier read
  · rw [ite_eq_right inside] at run
    obtain rfl := Result.ok_injective run
    have bound := (List.getElem?_eq_some_iff.mp selected).1
    exact (inside (by simpa [Slice.len, Slice.length, UScalar.lt_equiv] using bound)).elim
termination_by components.val.length - start.val
decreasing_by
  have bound : start.val < components.val.length := by
    simpa [Slice.len, Slice.length, UScalar.lt_equiv] using inside
  omega

private theorem componentSound {components : alloc.vec.Vec (alloc.vec.Vec U8 × alloc.vec.Vec U8)}
    {spelling : Slice U8} {binding : alloc.vec.Vec U8}
    (run : check.access.lookup_name components.deref spelling = .ok (some binding)) :
    ComponentBinding components spelling binding := by
  unfold check.access.lookup_name at run
  read_result run as i with scanned
  read_some run as row with observed
  obtain ⟨label, actual⟩ := row
  have eq : actual = binding := by simpa using run
  subst actual
  have entry := getSome observed
  obtain ⟨_, same, first⟩ := componentPrefix scanned entry
  rw [derefVal] at entry first
  exact ⟨i.val, label, entry, same, fun j upper => first j (Nat.zero_le _) upper⟩

private theorem openedMemberSound {env : Environment} {handle : E} {spelling : Slice U8}
    {binding : alloc.vec.Vec U8}
    (run : check.access.opened_component api a env handle spelling = .ok (some binding)) :
    OpenedMember api a env handle spelling binding := by
  unfold check.access.opened_component at run
  read_some run as opened with active
  read_some run as input with inputRead
  read_some run as field with fieldRead
  cases shape : field.access <;> rw [shape] at run <;> try (solve | simp at run)
  case Opened id components =>
    unfold check.access.active_field at active
    read_result active as site with located
    exact ⟨site, opened, input, field, id, components, located, siteLookupSound active,
      activeInputSound inputRead, findFieldSound fieldRead, shape, componentSound run⟩

private theorem outputValueSound {target : E} {index : Slice U8}
    (run : check.access.output_value tree a target index = .ok true) :
    IndexedRead tree a target .OutputValue index := by
  unfold check.access.output_value at run
  read_result run as e with observed
  cases e <;> try (solve | simp at run)
  case Indexed read operand =>
    cases read <;> try (solve | simp at run)
    exact ⟨operand, observed, identSound run⟩

private theorem outputScriptSound {target : E} {index : Slice U8}
    (run : check.access.output_script tree a target index = .ok true) :
    IndexedRead tree a target .OutputScriptPubKey index := by
  unfold check.access.output_script at run
  read_result run as e with observed
  cases e <;> try (solve | simp at run)
  case Indexed read operand =>
    cases read <;> try (solve | simp at run)
    exact ⟨operand, observed, identSound run⟩

private theorem singletonOutputSound {output : Output} {spelling : Slice U8} {target : E}
    {hit : Matched E}
    (run : check.access.singleton_output tree a output spelling target = .ok (.Ok (some hit))) :
    SingletonOutput tree a output spelling target hit := by
  unfold check.access.singleton_output at run
  cases location : output.location <;> rw [location] at run <;> try (solve | simp at run)
  case Single index =>
    read_true run with value
    read_result run as matchesValue with retained
    obtain ⟨rfl, atom⟩ := atomSound run
    refine .value (Or.inl location) ?_ (outputValueSound retained) atom
    rw [byteEq _ _ value, check.access.VALUE]
    rfl
  case Dynamic index =>
    read_result run as isValue with value
    cases isValue with
    | true =>
      simp only [eq_self, ite_true] at run
      read_result run as matchesValue with retained
      obtain ⟨rfl, atom⟩ := atomSound run
      refine .value (Or.inr location) ?_ (outputValueSound retained) atom
      rw [byteEq _ _ value, check.access.VALUE]
      rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false] at run
      read_true run with script
      read_result run as matchesScript with retained
      obtain ⟨rfl, atom⟩ := atomSound run
      refine .script location ?_ (outputScriptSound retained) atom
      rw [byteEq _ _ script, check.access.SCRIPT_PUB_KEY]
      rfl

/-! ## Relative index obligations

The range proofs inspect the guards and expose the operand that the parent
must compare. In the literal branch, the declared minimum suffices for
every allowed runtime count.
-/

/-- If a range read requires no helper, its retained relative index is an
exact literal within every runtime count that meets the declared minimum. -/
theorem literalBounds {r : Range} {source relative : E} {hit : Matched E} {count : Int}
    (index : CheckedIndex tree a r source relative hit) (helper : hit.checked_index_helper = false)
    (minimum : r.minimum.val ≤ count) :
    ∃ n, Literal tree a relative n ∧ 0 ≤ n ∧ n < count ∧ hit.pair = some (source, relative) := by
  rcases index with ⟨n, safe, literal, pair, _⟩ | ⟨_, _, _, _, _, _, _, required⟩
  · obtain ⟨_, _, _, _, lower, upper⟩ := safe
    exact ⟨n, literal, lower, lt_of_lt_of_le upper minimum, pair⟩
  · simp [helper] at required

/-! ## Singleton input fields -/

private abbrev valueLabel : Slice U8 :=
  Array.to_slice (Array.make 5#usize [118#u8, 97#u8, 108#u8, 117#u8, 101#u8])

private abbrev covenantLabel : Slice U8 :=
  Array.to_slice (Array.make 6#usize [99#u8, 111#u8, 118#u8, 95#u8, 105#u8, 100#u8])

-- Invert the extracted head and arity test in a successful metadata read.
local macro "input_value_shape" : tactic =>
  `(tactic| (
    intro verified
    read_result verified as h with observed
    read_true verified with tag
    have kind : h.kind = .InputValue := by kind_from tag on h.kind
    exact ⟨h, observed, kind, by simpa using verified⟩))

private theorem bytesInjective {left right : Slice U8} (h : bytes left = bytes right) :
    left = right := by
  apply Slice.ext
  apply List.ext_getElem?
  intro i
  have same := congrArg (fun xs : List Nat => xs[i]?) h
  simp only [bytes, List.getElem?_map] at same
  exact Option.map_injective (f := UScalar.val) (fun {_ _} eq => UScalar.eq_of_val_eq eq) same

private theorem singletonMetadataSound {env : Environment} {input : Input}
    {label : Slice U8} {target : E} {hit : Matched E} {value : Bool} {shapeCheck : Result Bool}
    (allowed : MetadataAllowed input label)
    (named : if value then bytes label = spelling "value" else bytes label = spelling "cov_id")
    (retained : shapeCheck = .ok true → if value then Shape tree a target .InputValue 1#usize
      else Named tree a target .Call 1#usize (spelling "OpInputCovenantId"))
    (run : (do
      let matched ← shapeCheck
      let child ← positional tree a target 0#usize
      match child with
      | none => .ok (core.result.Result.Err Error.Input)
      | some index =>
        Aeneas.Std.bind (if matched then input_index tree a input index else .ok false)
          (fun indexed => atom E indexed Error.Input)) = .ok (.Ok (some hit))) :
    SingletonInput tree a env input label target hit := by
  read_result run as matched with shape
  read_some run as index with child
  cases matched
  · simp [atom] at run
  · simp only [↓reduceIte] at run
    read_result run as checked with inputIndex
    obtain ⟨rfl, empty⟩ := atomSound run
    cases value
    · exact .covenant allowed named (retained shape) (positionalSound child)
        (inputIndexSound inputIndex) empty
    · exact .value allowed named (retained shape) (positionalSound child)
        (inputIndexSound inputIndex) empty

private theorem singletonProjectionSound {env : Environment} {input : Input} {slot : InputField}
    {label : Slice U8} {target : E} {hit : Matched E}
    (allowed : ProjectionAllowed input label)
    (selected : find_field input label = .ok (some slot))
    (run : (do
      let matched ← state.projection tree a env input slot target
      atom E matched Error.Input) = .ok (.Ok (some hit))) :
    SingletonInput tree a env input label target hit := by
  read_result run as matched with projection
  obtain ⟨rfl, empty⟩ := atomSound run
  exact .projection allowed (findFieldSound selected) (projectionSound projection) empty

set_option maxHeartbeats 1000000 in
/-- Active entries give declared fields priority. External entries recognize
transaction metadata first, then use the selected state projection. -/
theorem singletonInputSound {env : Environment} {label : Slice U8} {handle target : E}
    {hit : Matched E}
    (run : singleton_input api a env label handle target = .ok (.Ok (some hit))) :
    ∃ input, Resolves api a env handle input ∧ input.range = none ∧
      SingletonInput api.termsTreeInst a env input label target hit := by
  unfold singleton_input at run
  read_some run as input with resolved
  cases hr : input.range
  case some => simp [hr, core.option.Option.is_some] at run
  case none =>
    refine ⟨input, inputSound resolved, hr, ?_⟩
    have noRange : core.option.Option.is_some input.range = false := by rw [hr]; rfl
    simp only [noRange, Bool.false_eq_true, ite_false, lift, bind_ok] at run
    read_result run as isState with stateName
    cases isState
    case true => simp at run
    case false =>
      simp only [Bool.false_eq_true, ite_false] at run
      read_result run as slot with field
      read_result run as pair with originRead
      have sameOrigin : pair.1 = input.origin := by
        cases origin : input.origin <;> rw [origin] at originRead
        all_goals
          obtain rfl := (Result.ok_injective originRead).symm
          rfl
      have isActive : pair.2 = true ↔ input.origin = .Active := by
        cases origin : input.origin <;> rw [origin] at originRead
        all_goals
          obtain rfl := (Result.ok_injective originRead).symm
          simp
      obtain ⟨origin, active⟩ := pair
      dsimp only at sameOrigin isActive run
      subst origin
      have same : { input with origin := input.origin } = input := by cases input; rfl
      rw [same] at run
      cases active
      case true =>
        cases slot with
        | some slot => exact singletonProjectionSound (.inl (isActive.mp rfl)) field run
        | none =>
          have allowed : MetadataAllowed input label := fun _ => noField field
          read_result run as virtual with virtualField
          cases virtual
          case true => simp at run
          case false =>
            simp only [Bool.false_eq_true, ite_false] at run
            read_result run as value with readValue
            cases value
            case true =>
              rw [readValue] at run
              simp only [bind_ok, ↓reduceIte] at run
              refine singletonMetadataSound (value := true) allowed (by rw [byteEq _ _ readValue]; rfl) ?_ run
              input_value_shape
            case false =>
              simp only [Bool.false_eq_true, ite_false] at run
              read_result run as covenant with readCovenant
              cases covenant
              case true =>
                rw [readValue] at run
                simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at run
                refine singletonMetadataSound (value := false) allowed (by rw [byteEq _ _ readCovenant]; rfl) ?_ run
                intro verified
                exact callSound verified
              case false => cases authored : input.authored <;> simp [authored] at run
      case false =>
        have allowed : MetadataAllowed input label := fun h => (Bool.false_ne_true (isActive.mpr h)).elim
        read_result run as value with readValue
        cases value
        case true =>
          rw [readValue] at run
          simp only [bind_ok, ↓reduceIte] at run
          refine singletonMetadataSound (value := true) allowed (by rw [byteEq _ _ readValue]; rfl) ?_ run
          input_value_shape
        case false =>
          simp only [Bool.false_eq_true, ite_false] at run
          read_result run as covenant with readCovenant
          cases covenant
          case true =>
            rw [readValue] at run
            simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at run
            refine singletonMetadataSound (value := false) allowed (by rw [byteEq _ _ readCovenant]; rfl) ?_ run
            intro verified
            exact callSound verified
          case false =>
            simp only [Bool.false_eq_true, ite_false] at run
            cases slot with
            | some slot =>
              refine singletonProjectionSound (.inr ⟨?_, ?_⟩) field run
              · exact fun eq => noByteEq readValue (congrArg Slice.val (bytesInjective (right := valueLabel) eq))
              · exact fun eq => noByteEq readCovenant (congrArg Slice.val (bytesInjective (right := covenantLabel) eq))
            | none =>
              cases authored : input.authored
              · simp [authored] at run
              · simp only [authored, ↓reduceIte] at run
                read_result run as virtual with virtualField
                cases virtual <;> simp at run

/-! ## Indexed input fields -/

private theorem cacheIndexSound {target relative : E} {cache : Slice U8}
    (run : range.cache_index tree a target cache = .ok (some relative)) :
    CacheIndex tree a target cache relative := by
  unfold range.cache_index at run
  read_result run as h with observed
  read_true run with tag
  have kind : h.kind = .Index := by kind_from tag on h.kind
  simp only [bind_ok, decide_eq_true_eq] at run
  obtain ⟨arity, run⟩ := acceptedIf run
  read_true run with named
  obtain ⟨binding, child, bindingName⟩ := childIdentSound named
  exact ⟨binding, ⟨h, observed, kind, arity⟩, child, bindingName, positionalSound run⟩

private theorem completeSuffix {fields : alloc.vec.Vec InputField} {start stop : Usize}
    (startBound : start.val ≤ fields.val.length)
    (run : range.complete_loop fields start = .ok stop) :
    stop = fields.len ↔
      ∀ j, start.val ≤ j → ∀ field, fields.val[j]? = some field → field.access ≠ .Unavailable := by
  rw [range.complete_loop.eq_1] at run
  by_cases inside : start < fields.len
  · rw [ite_eq_left inside] at run
    have bound : start.val < fields.val.length := by
      simpa [UScalar.lt_equiv, alloc.vec.Vec.len_val] using inside
    read_result run as field with entry
    have selected : fields.val[start.val]? = some field := ReaderProof.sliceIndex entry
    by_cases unavailable : field.access = .Unavailable
    · rw [unavailable] at run
      have eq : start = stop := by simpa using run
      subst stop
      refine ⟨fun eq => (ne_of_lt inside eq).elim, ?_⟩
      intro all
      exact (all _ le_rfl _ selected unavailable).elim
    · read_result run as tag with tested
      have skip : tag = false := by
        cases access : field.access <;> simp_all
      subst tag
      simp only [Bool.false_eq_true, ite_false] at run
      read_result run as next with advanced
      have nextVal := stepIndex advanced
      rw [completeSuffix (by omega) run]
      constructor
      · intro suffix j lower earlier found
        by_cases atStart : j = start.val
        · subst j
          rw [selected] at found
          exact (Option.some.inj found) ▸ unavailable
        · exact suffix j (by omega) earlier found
      · intro suffix j lower
        exact suffix j (by omega)
  · rw [ite_eq_right inside] at run
    have eq : start = stop := Result.ok_injective run
    subst stop
    have startEq : start.val = fields.val.length := by
      have bound : fields.val.length ≤ start.val := by
        simpa [UScalar.lt_equiv, alloc.vec.Vec.len_val] using inside
      omega
    have atEnd : start = fields.len :=
      UScalar.eq_of_val_eq (by simpa only [alloc.vec.Vec.len_val] using startEq)
    refine ⟨fun _ j lower field found => ?_, fun _ => atEnd⟩
    have valid := (List.getElem?_eq_some_iff.mp found).1
    omega
termination_by fields.val.length - start.val
decreasing_by omega

private theorem completeSpec {input : Input} {flag : Bool}
    (run : range.complete input = .ok flag) : Complete input ↔ flag = true := by
  unfold range.complete at run
  by_cases authored : input.authored = true
  · rw [ite_eq_left authored] at run
    cases origin : input.origin with
    | Active =>
      rw [origin] at run
      have eq : false = flag := by simpa using run
      simp [Complete, origin, eq.symm]
    | External index binding readsState direct =>
      cases readsState
      · rw [origin] at run
        have eq : false = flag := by simpa using run
        simp [Complete, origin, eq.symm]
      · rw [origin] at run
        simp only [bind_ok, ↓reduceIte] at run
        read_result run as stop with finished
        have stopTest : decide (stop = input.fields.len) = flag := Result.ok_injective run
        rw [← stopTest, decide_eq_true_eq, completeSuffix (by simp) finished]
        simp only [Complete, authored, origin, true_and, InputOrigin.External.injEq]
        constructor
        · rintro ⟨_, all⟩ j lower field selected
          exact all field (List.mem_iff_getElem?.mpr ⟨j, selected⟩)
        · intro all
          refine ⟨⟨index, binding, direct, rfl, rfl, rfl⟩, ?_⟩
          intro field member
          obtain ⟨j, selected⟩ := List.mem_iff_getElem?.mp member
          exact all j (Nat.zero_le _) field selected
  · rw [ite_eq_right authored] at run
    have eq : false = flag := Result.ok_injective run
    simp [Complete, authored, eq.symm]

private theorem equalBytes {left right : Slice U8}
    (h : core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)
      left right = .ok false) : left = right := by
  simp only [core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default] at h
  obtain ⟨same, compared, h⟩ := bindOk h
  cases same <;> simp at h
  exact byteEq left right compared

private theorem rangedMetadataSound {input : Input} {r : InputRange}
    {label : Slice U8} {index target : E} {hit : Matched E} {value : Bool} {shapeCheck : Result Bool}
    (named : if value then bytes label = spelling "value" else bytes label = spelling "cov_id")
    (retained : shapeCheck = .ok true → if value then Shape tree a target .InputValue 1#usize
      else Named tree a target .Call 1#usize (spelling "OpInputCovenantId"))
    (run : (do
      let matched ← shapeCheck
      if matched then
        let child ← positional tree a target 0#usize
        match child with
        | none => .ok none
        | some slot => input_slot tree a r index slot
      else .ok none) = .ok (some hit)) :
    RangedInput tree a input r label index target hit := by
  read_true run with shape
  read_some run as slot with child
  cases value
  · exact .covenant named (retained shape) (positionalSound child) (inputSlotSound run)
  · exact .value named (retained shape) (positionalSound child) (inputSlotSound run)

set_option maxHeartbeats 1000000 in
private theorem rangedInputSound {input : Input} {r : InputRange}
    {label : Slice U8} {index target : E} {hit : Matched E}
    (run : range.input_field tree a input r label index target = .ok (some hit)) :
    RangedInput tree a input r label index target hit := by
  unfold range.input_field at run
  simp only [lift, bind_ok] at run
  read_result run as value with readValue
  cases value
  case true =>
    simp only [readValue, bind_ok, ↓reduceIte] at run
    refine rangedMetadataSound (value := true) (by rw [byteEq _ _ readValue]; rfl) ?_ run
    input_value_shape
  case false =>
    simp only [Bool.false_eq_true, ite_false] at run
    read_result run as covenant with readCovenant
    cases covenant
    case true =>
      simp only [readValue, bind_ok, ↓reduceIte, Bool.false_eq_true] at run
      refine rangedMetadataSound (value := false) (by rw [byteEq _ _ readCovenant]; rfl) ?_ run
      intro verified
      exact callSound verified
    case false =>
      simp only [Bool.false_eq_true, ite_false] at run
      read_some run as slot with selected
      read_result run as unavailable with access
      cases unavailable
      case true => simp at run
      case false =>
        simp only [Bool.false_eq_true, ite_false] at run
        have available : slot.access ≠ .Unavailable := by
          intro h
          simp [h] at access
        have notValue : bytes label ≠ spelling "value" := fun eq =>
          noByteEq readValue (congrArg Slice.val (bytesInjective (right := valueLabel) eq))
        have notCovenant : bytes label ≠ spelling "cov_id" := fun eq =>
          noByteEq readCovenant (congrArg Slice.val (bytesInjective (right := covenantLabel) eq))
        read_result run as complete with completeness
        cases complete
        case true =>
          simp only [↓reduceIte] at run
          read_result run as h with observed
          read_true run with tag
          have kind : h.kind = .Field := by kind_from tag on h.kind
          read_result run as different with compared
          cases different
          case true => simp at run
          case false =>
            simp only [Bool.false_eq_true, ite_false] at run
            have arity : h.arity = 1#usize := by
              by_contra neq
              simp [bne_iff_ne.mpr neq] at run
            simp only [arity, bne_self_eq_false, Bool.false_eq_true, ite_false] at run
            read_some run as cache with cacheRead
            read_some run as relative with indexed
            obtain ⟨checked, children, digest⟩ := checkedIndexSound run
            exact .field (findFieldSound selected) available notValue notCovenant
              (Or.inl ⟨(completeSpec completeness).mpr rfl,
                ⟨h, observed, kind, arity, congrArg bytes (equalBytes compared)⟩,
                cache, positionalSound cacheRead, cacheIndexSound indexed⟩) checked children digest
        case false =>
          simp only [Bool.false_eq_true, ite_false] at run
          read_some run as relative with indexed
          have incomplete : ¬ Complete input := fun h => Bool.false_ne_true ((completeSpec completeness).mp h)
          obtain ⟨checked, children, digest⟩ := checkedIndexSound run
          exact .field (findFieldSound selected) available notValue notCovenant
            (Or.inr ⟨incomplete, cacheIndexSound indexed⟩) checked children digest

/-! ## Indexed output fields -/

private theorem rangedOutputSound {output : Output} {index target : E} {hit : Matched E}
    (run : range.output_value tree a output.location index target = .ok (some hit)) :
    RangedOutput tree a output index target hit := by
  unfold range.output_value at run
  read_result run as h with observed
  read_true run with tag
  have kind : h.kind = .OutputValue := by kind_from tag on h.kind
  simp only [bind_ok, decide_eq_true_eq] at run
  obtain ⟨arity, run⟩ := acceptedIf run
  read_some run as location with child
  refine ⟨location, ?_⟩
  have shape : Shape tree a target .OutputValue 1#usize := ⟨h, observed, kind, arity⟩
  cases whereAt : output.location <;> rw [whereAt] at run <;> try (solve | simp at run)
  case Authorized r =>
    simp only [lift, bind_ok] at run
    read_true run with operation
    read_some run as binding with inputChild
    read_result run as active with activeHead
    read_true run with activeTag
    have activeKind : active.kind = .ActiveInputIndex := by kind_from activeTag on active.kind
    simp only [bind_ok, decide_eq_true_eq] at run
    obtain ⟨activeArity, run⟩ := acceptedIf run
    read_some run as ordinal with ordinalChild
    read_some run as relative with offsetRead
    exact ⟨r, relative, shape, positionalSound child,
      .authorized (callSound operation) (positionalSound inputChild)
        ⟨active, activeHead, activeKind, activeArity⟩ (positionalSound ordinalChild)
        (offsetSound offsetRead), checkedIndexSound run⟩
  case Observed r covenant =>
    simp only [lift, bind_ok] at run
    read_some run as relative with slot
    obtain ⟨binding, ordinal, operation, child0, named, child1, shifted⟩ := covenantSlotSound slot
    exact ⟨r, relative, shape, positionalSound child,
      .observed operation child0 named child1 shifted, checkedIndexSound run⟩
  case Spawned r cache =>
    read_some run as relative with indexed
    exact ⟨r, relative, shape, positionalSound child,
      .spawned (cacheIndexSound indexed), checkedIndexSound run⟩

private theorem rangedOutputBranch {env : Environment} {label : Slice U8} {array index target : E}
    {hit : Matched E}
    (run : (do
      let value ← same_name label valueLabel
      if value then
        let found ← range.output api a env array
        match found with
        | none => .ok (core.result.Result.Ok none)
        | some output =>
          match output.location with
          | .Single _ | .Dynamic _ => .ok (core.result.Result.Ok none)
          | .Authorized _ | .Observed _ _ | .Spawned _ _ =>
            let matched ← range.output_value api.termsTreeInst a output.location index target
            checked matched Error.Output
      else .ok (core.result.Result.Ok none)) = .ok (.Ok (some hit))) :
    RangedField api a env label array index target hit := by
  read_true run with labelRead
  read_some run as output with resolved
  have identified := outputSound resolved
  have value : bytes label = spelling "value" := by rw [byteEq _ _ labelRead]; rfl
  cases location : output.location <;> rw [location] at run <;> try (solve | simp at run)
  all_goals
    read_result run as matched with retained
    rw [checkedSome run] at retained
    exact .output identified value (rangedOutputSound (by simpa only [location] using retained))

/-- The indexed field leaf establishes the selected range and the precise
index pair and required helper returned to the recursive checker. -/
theorem rangedSound {env : Environment} {label : Slice U8} {array index target : E}
    {hit : Matched E}
    (run : ranged_field api a env label array index target = .ok (.Ok (some hit))) :
    RangedField api a env label array index target hit := by
  unfold ranged_field at run
  read_result run as resolved with lookup
  cases resolved with
  | none =>
    simp only [lift, bind_ok] at run
    exact rangedOutputBranch run
  | some input =>
    dsimp only at run
    cases hr : input.range <;> rw [hr] at run
    case none =>
      simp only [lift, bind_ok] at run
      exact rangedOutputBranch run
    case some r =>
      read_result run as matched with retained
      rw [checkedSome run] at retained
      exact .input (inputSound lookup) hr (rangedInputSound retained)

/-- The field matcher reads its receiver and establishes its field
read rule using the environment and the retained Sil tree. -/
theorem fieldSound {env : Environment} {source target : E} {h : Head} {hit : Matched E}
    (observed : api.termsTreeInst.head a source = .ok h)
    (run : field api a env source target = .ok (.Ok (some hit))) :
    ∃ handle, Child api.termsTreeInst a source 0#usize handle ∧
      QualifiedField api a env handle h.name target hit := by
  unfold field at run
  rw [observed, bind_ok] at run
  read_some run as handle with child
  refine ⟨handle, positionalSound child, ?_⟩
  read_result run as binding with opened
  cases binding with
  | some binding =>
    read_result run as matchesBinding with retained
    obtain ⟨rfl, empty⟩ := atomSound run
    exact .opened (openedMemberSound opened) (identSound retained) empty
  | none =>
    read_result run as indexed with indexRead
    rcases indexed with _ | ⟨array, index⟩
    · read_result run as output with resolved
      cases output with
      | none =>
        obtain ⟨input, identified, singleton, retained⟩ := singletonInputSound run
        exact .singletonInput identified singleton retained
      | some output => exact .singletonOutput (outputSound resolved) (singletonOutputSound run)
    · obtain ⟨shape, first, second⟩ := indexedSound indexRead
      exact .ranged shape first second (rangedSound run)

/-- Acceptance of the top-level access checker on a field preserves the
resolved declaration, the retained projection, and the index obligations. -/
theorem sound : FieldReadSpec.Sound := by
  intro A T S E api a env source target h hit observed kind run
  unfold check.access.check at run
  rw [observed, bind_ok, kind] at run
  obtain ⟨handle, child, qualified⟩ := fieldSound observed run
  exact ⟨h, handle, observed, kind, child, qualified⟩

end FieldRead
