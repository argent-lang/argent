import TransportSpec
import ReaderProof

open Aeneas Aeneas.Std Aeneas.Std.WP Validator ReaderProof
open Validator.check

namespace Transport

private theorem advance {i next : Usize}
    (step : (i + 1#usize : Result Usize) = .ok next) : next.val = i.val + 1 := by
  have arithmetic := UScalar.add_equiv i (1#usize)
  rw [step] at arithmetic
  simpa using arithmetic.2.1

-- An accepted scan supplies the obligation at any live position at or after
-- its starting cursor. Induct on the distance to that position.
private theorem scanPosition (stop : Nat) (accepts : Usize → Prop) (checked : Nat → Prop)
    (step : ∀ i : Usize, i.val < stop → accepts i →
      checked i.val ∧ ∃ next, next.val = i.val + 1 ∧ accepts next)
    (cursor : Usize) (k : Nat) (remaining : cursor.val ≤ k) (live : k < stop)
    (accepted : accepts cursor) : checked k := by
  generalize distance : k - cursor.val = n
  induction n generalizing cursor with
  | zero =>
    have same : cursor.val = k := by omega
    exact same ▸ (step cursor (by omega) accepted).1
  | succ n ih =>
    obtain ⟨_, next, moved, rest⟩ := step cursor (by omega) accepted
    exact ih next (by omega) rest (by omega)

private theorem inBounds {items : List α} {i : Nat} {x : α}
    (h : items[i]? = some x) : i < items.length :=
  (List.getElem?_eq_some_iff.mp h).1

private theorem guardTrue {b : Bool} {next : Result Bool}
    (accepted : (if b then next else .ok false) = .ok true) :
    b = true ∧ next = .ok true := by
  cases b <;> simp_all

private theorem byteLists {left right : Slice U8} {b : Bool}
    (compared : transport.same left right = .ok b) :
    b = true ↔ left.val = right.val := by
  have spec := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8
    left right (fun _ _ => by simp [spec_ok])
  rw [transport.same] at compared
  simpa only [compared, spec_ok, Slice.eq_iff] using spec

private theorem vecDeref (xs : alloc.vec.Vec α) : xs.deref = xs.slice := by
  apply (Slice.eq_iff _ _).mpr
  simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]

private theorem actorLookup {app : transport.App} {i : Usize} {actor : transport.Actor}
    (read : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice transport.Actor)
      app.actors.deref i = .ok (some actor)) :
    app.actors.val[i.val]? = some actor := by
  rw [vecDeref] at read
  exact Result.ok_injective read

private theorem vecIndex {α : Type*} {xs : alloc.vec.Vec α} {i : Usize} {x : α}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) xs i = .ok x) :
    xs.val[i.val]? = some x :=
  sliceIndex (s := xs.slice) read

private theorem fieldSound (app : transport.App) (entry : transport.Entry)
    (input : transport.Actor) (facts : transition.Materialized) (field : transport.PhysicalField)
    (assignment : transition.Field) (wrapped : Bool) (wraps : wrapped = true → Wrapped facts)
    (accepted : transport.establishes_field app entry input field assignment wrapped = .ok true) :
    FieldObligation app entry input facts field assignment := by
  unfold transport.establishes_field at accepted
  obtain ⟨same, compared, accepted⟩ := bindOk accepted
  obtain ⟨same, accepted⟩ := guardTrue accepted
  refine ⟨?_, ?_⟩
  · simpa only [vecDeref, alloc.vec.Vec.val] using (byteLists compared).mp same
  · intro routing
    cases role : field.role with
    | Storage => exact (routing role).elim
    | Template _ | Table _ _ _ | Commitment _ _ =>
      simp only [role, bind_ok] at accepted
      obtain ⟨wrapped, assigned⟩ := guardTrue accepted
      exact ⟨wraps wrapped, by simpa only [← role] using assigned⟩

-- The layout check visits the physical fields and assignments in lockstep.
private theorem layoutSound (app : transport.App) (entry : transport.Entry)
    (input target : transport.Actor) (facts : transition.Materialized)
    (accepted : transport.establishes app entry input target facts = .ok true) :
    LayoutObligations app entry input target facts := by
  unfold transport.establishes at accepted
  dsimp only at accepted
  split at accepted
  · simp at accepted
  rename_i equal
  have sameLength : target.fields.val.length = facts.layout.fields.val.length := by
    simpa using equal
  obtain ⟨wrapped, readWrap, accepted⟩ := bindOk accepted
  have wraps : wrapped = true → Wrapped facts := by
    intro yes
    subst wrapped
    unfold Wrapped
    split at readWrap
    · split at readWrap
      · obtain ⟨same, compared, negated⟩ := bindOk readWrap
        have different : same ≠ true := by simpa using negated
        exact Or.inr (Or.inr (fun equal => different ((byteLists compared).mpr (by
          simpa only [vecDeref, alloc.vec.Vec.val] using equal))))
      · exact Or.inr (Or.inl (by simpa using ‹¬ facts.layout.storage_physical_identity = true›))
    · exact Or.inl (by simpa using ‹¬ facts.layout.source_storage_identity = true›)
  refine ⟨sameLength, ?_⟩
  intro k field atField
  obtain ⟨current, assignment, seen, atAssignment, obligation⟩ := scanPosition
    target.fields.val.length
    (fun i => transport.establishes_loop app entry input target.fields facts.layout.fields wrapped i
      = .ok true)
    (fun i => ∃ current assignment, target.fields.val[i]? = some current ∧
      facts.layout.fields.val[i]? = some assignment ∧
      FieldObligation app entry input facts current assignment)
    (by
      intro i live h
      rw [transport.establishes_loop.eq_1,
        ite_eq_left (show i < target.fields.len from live)] at h
      obtain ⟨current, readField, h⟩ := bindOk h
      obtain ⟨assignment, readAssignment, h⟩ := bindOk h
      obtain ⟨yes, checked, h⟩ := bindOk h
      obtain ⟨rfl, h⟩ := guardTrue h
      obtain ⟨next, inc, h⟩ := bindOk h
      exact ⟨⟨current, assignment, vecIndex readField, vecIndex readAssignment,
        fieldSound app entry input facts current assignment wrapped wraps checked⟩,
        next, advance inc, h⟩)
    0#usize k (by simp) (inBounds atField) accepted
  have same : current = field := Option.some.inj (seen.symm.trans atField)
  exact ⟨assignment, atAssignment, same ▸ obligation⟩

private theorem materializesAtSound (app : transport.App) (entry : transport.Entry)
    (input : transport.Actor) (id : Usize) (facts : transition.Materialized)
    (accepted : transport.establishes_for app entry input id facts = .ok true) :
    MaterializesAt app entry input id facts := by
  unfold transport.establishes_for at accepted
  obtain ⟨target, read, accepted⟩ := bindOk accepted
  cases target with
  | none => simp at accepted
  | some target =>
    exact ⟨target, actorLookup read, layoutSound app entry input target facts accepted⟩

private theorem allVariantsSound (app : transport.App) (entry : transport.Entry)
    (input : transport.Actor) (variants : Slice Usize) (facts : transition.Materialized)
    (accepted : transport.all_variants app entry input variants facts = .ok true) :
    ∀ k : Nat, k < variants.val.length →
      ∃ id, variants.val[k]? = some id ∧ MaterializesAt app entry input id facts := by
  intro k live
  apply scanPosition variants.val.length
    (fun i => transport.all_variants_loop app entry input variants facts i = .ok true)
    (fun i => ∃ id, variants.val[i]? = some id ∧ MaterializesAt app entry input id facts)
    ?_ 0#usize k (by simp) live accepted
  intro i live h
  rw [transport.all_variants_loop.eq_1, ite_eq_left (show i < variants.len from live)] at h
  obtain ⟨id, read, h⟩ := bindOk h
  obtain ⟨yes, checked, h⟩ := bindOk h
  obtain ⟨rfl, h⟩ := guardTrue h
  obtain ⟨next, inc, rest⟩ := bindOk h
  exact ⟨⟨id, sliceIndex read, materializesAtSound app entry input id facts checked⟩,
    next, advance inc, rest⟩

private theorem scriptKind (route : transition.Route) (current : transition.CurrentActor) :
    transport.script_route route current = .ok (ScriptKind route current) := by
  cases location : route.location <;> cases state : route.state <;>
    cases empty : current.empty_self <;>
    simp [transport.script_route, transition.current_script, ScriptKind, location, state, empty,
      core.option.Option.is_some] <;> split <;> simp_all

private theorem staticTemplateSound (app : transport.App) (entry : transport.Entry)
    (input : transport.Actor) (id : Usize) (proof : transition.Proof)
    (accepted : transport.static_template app entry input id proof = .ok true) :
    StaticTemplate app entry input id proof := by
  cases proof with
  | Current => simpa [transport.static_template, StaticTemplate] using accepted
  | Input _ _ _ _ _ template | Witness _ _ template =>
    cases template with
    | Binding binding => simpa [transport.static_template, StaticTemplate, vecDeref] using accepted
    | Expanded _ _ => simp [transport.static_template] at accepted

private theorem staticSound (app : transport.App) (entry : transport.Entry)
    (input : transport.Actor) (id : Usize) (route : transition.Route)
    (accepted : transport.static_route app entry input id route = .ok true) :
    StaticObligations app entry input id route := by
  unfold transport.static_route at accepted
  obtain ⟨target, lookup, accepted⟩ := bindOk accepted
  cases target with
  | none => simp at accepted
  | some target =>
    refine ⟨target, actorLookup lookup, ?_⟩
    cases output : route.output with
    | ExactSelf => simpa [output] using accepted
    | Foreign _ => simp [output] at accepted
    | Current current =>
      simp only [output] at accepted
      rw [scriptKind, bind_ok] at accepted
      cases script : ScriptKind route current with
      | none =>
        simp only [script]
        cases materialized : current.materialized with
        | none => simp [script, materialized] at accepted
        | some facts =>
          cases selector : facts.selector with
          | some _ => simp [script, materialized, selector, core.option.Option.is_none] at accepted
          | none =>
            simp [script, materialized, selector, core.option.Option.is_none] at accepted
            obtain ⟨yes, template, accepted⟩ := bindOk accepted
            obtain ⟨rfl, accepted⟩ := guardTrue accepted
            exact ⟨facts, rfl, selector, staticTemplateSound app entry input id _ template,
              layoutSound app entry input target facts accepted⟩
      | some kind =>
        simp only [script]
        cases kind with
        | ActiveInput =>
          by_cases caller : id = entry.caller
          · exact ⟨caller, by
              simpa [script, caller, alloc.vec.Vec.is_empty] using accepted⟩
          · simp [script, caller] at accepted
        | Fixed => simpa [script, alloc.vec.Vec.is_empty] using accepted

-- The guards compare cast scalars. Both casts preserve the mathematical
-- ordinal on the accepted branch, because the signed operand is nonnegative.
private theorem ordinalValue (signed : I64) (unsigned : Usize) (nonnegative : 0 ≤ signed.val)
    (equal : IScalar.hcast .U64 signed = UScalar.cast .U64 unsigned) :
    signed.val = (unsigned.val : Int) := by
  have signedFits : signed.val ≤ UScalar.max .U64 := by scalar_tac
  have unsignedFits : unsigned.val ≤ UScalar.max .U64 := by
    have bound := unsigned.hBounds
    cases System.Platform.numBits_eq <;> simp_all [U64.max_eq] <;> omega
  have signedValue := (spec_ok _).mp
    (IScalar.hcast_inBounds_spec .U64 signed ⟨nonnegative, signedFits⟩)
  have unsignedValue := (spec_ok _).mp (UScalar.cast_inBounds_spec .U64 unsigned unsignedFits)
  rw [equal, unsignedValue] at signedValue
  exact signedValue.symm

private theorem selectorSound (app : transport.App) (entry : transport.Entry)
    (input : transport.Actor) (variants : Slice Usize) (fixed : Option Usize)
    (route : transition.Route)
    (accepted : transport.selector_route app entry input variants fixed route = .ok true) :
    ∃ current facts selector, route.output = .Current current ∧
      ScriptKind route current = none ∧ current.materialized = some facts ∧
      facts.selector = some selector ∧
      SelectorObligations app entry input variants fixed facts selector := by
  unfold transport.selector_route at accepted
  cases output : route.output
  case ExactSelf | Foreign => simp [output] at accepted
  rename_i current
  simp only [output] at accepted
  rw [scriptKind, bind_ok] at accepted
  cases script : ScriptKind route current
  case some => simp [script, core.option.Option.is_some] at accepted
  simp only [script, core.option.Option.is_some] at accepted
  cases materialized : current.materialized
  case none => simp [materialized] at accepted
  rename_i facts
  cases selected : facts.selector
  case none => simp [materialized, selected] at accepted
  rename_i selector
  refine ⟨current, facts, selector, rfl, script, materialized, selected, ?_⟩
  cases proof : facts.proof
  case Current | Input => simp [materialized, selected, proof] at accepted
  rename_i pre suf template
  cases template
  case Expanded => simp [materialized, selected, proof] at accepted
  rename_i binding
  simp only [materialized, selected, proof] at accepted
  obtain ⟨same, compared, accepted⟩ := bindOk accepted
  obtain ⟨same, accepted⟩ := guardTrue accepted
  have names : binding.val = selector.template.val := by
    simpa only [vecDeref, alloc.vec.Vec.val] using (byteLists compared).mp same
  by_cases negative : selector.variants < 0#i64
  · simp [negative] at accepted
  rw [ite_eq_right negative] at accepted
  simp only [lift, bind_ok] at accepted
  split at accepted
  · simp at accepted
  rename_i equal
  have eq : IScalar.hcast .U64 selector.variants = UScalar.cast .U64 variants.len := by
    simpa only [bne_iff_ne, not_not] using equal
  have count := ordinalValue selector.variants variants.len (by simpa using negative) eq
  obtain ⟨found, table, accepted⟩ := bindOk accepted
  cases found with
  | none => simp at accepted
  | some family =>
    dsimp only at accepted
    by_cases few : variants.len < 2#usize
    · simp [few] at accepted
    rw [ite_eq_right few] at accepted
    obtain ⟨yes, slotPrefix, accepted⟩ := bindOk accepted
    obtain ⟨rfl, accepted⟩ := guardTrue accepted
    have minimum : 2 ≤ variants.val.length := by
      change ¬ variants.val.length < 2 at few
      omega
    suffices obligations :
        OrdinalAgreement variants.val fixed selector.value ∧
        (∀ k, k < variants.val.length → Selects selector.value k →
          ∃ id, variants.val[k]? = some id ∧
            MaterializesAt app entry input id facts) from
      ⟨⟨pre, suf, binding, proof, names⟩, by simpa using count, minimum,
        ⟨family, by simpa only [vecDeref] using table, slotPrefix⟩,
        obligations.1, obligations.2⟩
    cases fixed with
    | none =>
      cases value : selector.value with
      | Fixed _ => simp [value] at accepted
      | Binding _ =>
        simp only [value] at accepted
        exact ⟨trivial, fun k live _ =>
          allVariantsSound app entry input variants facts accepted k live⟩
    | some position =>
      cases value : selector.value with
      | Binding _ => simp [value] at accepted
      | Fixed n =>
        simp only [value] at accepted
        by_cases nonnegative : n ≥ 0#i64
        · have nonnegativeVal : 0 ≤ n.val := by simpa using nonnegative
          by_cases equal : IScalar.hcast .U64 n = UScalar.cast .U64 position
          · have numeral := ordinalValue n position nonnegativeVal equal
            by_cases live : position < variants.len
            · simp [nonnegative, equal, live] at accepted
              obtain ⟨id, read, checked⟩ := bindOk accepted
              refine ⟨⟨numeral, live⟩, ?_⟩
              intro k _ selected
              have atPos : k = position.val := by
                change n.val = (k : Int) at selected
                omega
              exact ⟨id, atPos.symm ▸ sliceIndex read,
                materializesAtSound app entry input id facts checked⟩
            · simp [nonnegative, equal, live] at accepted
          · simp [nonnegative, equal] at accepted
        · simp [nonnegative] at accepted

/-- A single accepted edge establishes the obligations of its dispatch. -/
theorem edgeSound (app : transport.App) (entry : transport.Entry) (route : transport.Route)
    (accepted : transport.edge app entry route = .ok true) : RouteEdge app entry route := by
  unfold transport.edge at accepted
  obtain ⟨input, read, accepted⟩ := bindOk accepted
  cases input with
  | none => simp at accepted
  | some input =>
    refine ⟨input, actorLookup read, ?_⟩
    cases destinations : route.destinations with
    | Static id =>
      simp only [destinations] at accepted
      exact staticSound app entry input id route.recipe accepted
    | Selector variants fixed =>
      simp only [destinations, vecDeref] at accepted
      exact selectorSound app entry input variants.slice fixed route.recipe accepted

private theorem entrySound (app : transport.App) (entry : transport.Entry)
    (accepted : transport.invalid_route app entry = .ok none) :
    ∀ (r : Nat) route, entry.routes.val[r]? = some route → RouteEdge app entry route := by
  intro r route atRoute
  obtain ⟨current, read, obligation⟩ := scanPosition entry.routes.val.length
    (fun i => transport.invalid_route_loop app entry i = .ok none)
    (fun i => ∃ current, entry.routes.val[i]? = some current ∧ RouteEdge app entry current)
    (by
      intro i live h
      rw [transport.invalid_route_loop.eq_1, ite_eq_left (show i < entry.routes.len from live)] at h
      obtain ⟨current, read, h⟩ := bindOk h
      obtain ⟨yes, edge, h⟩ := bindOk h
      cases yes with
      | false => simp at h
      | true =>
        obtain ⟨next, inc, rest⟩ := bindOk h
        exact ⟨⟨current, vecIndex read, edgeSound app entry current edge⟩, next, advance inc, rest⟩)
    0#usize r (by simp) (inBounds atRoute) accepted
  have same : current = route := Option.some.inj (read.symm.trans atRoute)
  exact same ▸ obligation

/-- Success of the extracted transport checker establishes the per-edge
obligations at every supplied entry and route position. -/
theorem sound (app : transport.App) (entries : Slice transport.Entry)
    (accepted : check.transport.check app entries = .ok (.Ok ())) : Covers app entries := by
  intro e entry atEntry
  obtain ⟨current, read, covered⟩ := scanPosition entries.val.length
    (fun i => transport.check_loop app entries i = .ok (.Ok ()))
    (fun i => ∃ current, entries.val[i]? = some current ∧
      ∀ (r : Nat) route, current.routes.val[r]? = some route → RouteEdge app current route)
    (by
      intro i live h
      rw [transport.check_loop.eq_1, ite_eq_left (show i < entries.len from live)] at h
      obtain ⟨current, read, h⟩ := bindOk h
      obtain ⟨invalid, checked, h⟩ := bindOk h
      cases invalid with
      | some _ => simp at h
      | none =>
        obtain ⟨next, inc, rest⟩ := bindOk h
        exact ⟨⟨current, sliceIndex read, entrySound app current checked⟩, next, advance inc, rest⟩)
    0#usize e (by simp) (inBounds atEntry) accepted
  have same : current = entry := Option.some.inj (read.symm.trans atEntry)
  exact same ▸ covered

end Transport
