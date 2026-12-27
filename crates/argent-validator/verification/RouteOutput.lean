import RouteOutputSpec
import Transport
import Assign
import ReaderProof

open Aeneas Aeneas.Std Aeneas.Std.WP Validator ReaderProof
open Validator.check

namespace RouteOutput

private theorem inBounds {items : List α} {i : Nat} {item : α}
    (read : items[i]? = some item) : i < items.length :=
  (List.getElem?_eq_some_iff.mp read).1

private theorem uniqueIndex {rows : List α} {key : α → β} {i j : Nat} {left right : α}
    (unique : (rows.map key).Nodup) (atLeft : rows[i]? = some left)
    (atRight : rows[j]? = some right) (same : key left = key right) : i = j := by
  have mappedLeft : (rows.map key)[i]? = some (key left) := by simp [List.getElem?_map, atLeft]
  have mappedRight : (rows.map key)[j]? = some (key right) := by simp [List.getElem?_map, atRight]
  obtain ⟨_, leftKey⟩ := List.getElem?_eq_some_iff.mp mappedLeft
  obtain ⟨_, rightKey⟩ := List.getElem?_eq_some_iff.mp mappedRight
  exact unique.getElem_inj_iff.mp (leftKey.trans (same.trans rightKey.symm))

private theorem sameBytes (left right : Slice U8) :
    ∃ yes, transport.same left right = .ok yes ∧ (yes = true ↔ left.val = right.val) := by
  have spec := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8
    left right (fun _ _ => by simp [spec_ok])
  obtain ⟨yes, checked, compared⟩ := specReturn spec
  exact ⟨yes, checked, compared.trans (Slice.eq_iff _ _)⟩

private theorem advanced {i next : Usize}
    (step : (i + 1#usize : Result Usize) = .ok next) : next.val = i.val + 1 := by
  have arithmetic := UScalar.add_equiv i (1#usize)
  rw [step] at arithmetic
  simpa using arithmetic.2.1

private theorem indexed {xs : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) xs i = .ok x) :
    xs.val[i.val]? = some x :=
  sliceIndex (s := xs.slice) h

private theorem vecDeref (xs : alloc.vec.Vec α) : xs.deref = xs.slice := by
  apply (Slice.eq_iff _ _).mpr
  simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]

private theorem lookedUp {app : transport.App} {id : Usize} {row : transport.Actor}
    (h : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice transport.Actor)
      app.actors.deref id = .ok (some row)) :
    app.actors.val[id.val]? = some row := by
  rw [vecDeref] at h
  exact Result.ok_injective h

private theorem availableFrom (app : transport.App) (entry : transport.Entry)
    (input : transport.Actor) (key : Slice U8) (i : Usize) (family : Assign.Family)
    (accepted : transport.providers.available_table_loop app entry input key i = .ok (some family)) :
    family ∈ app.families.val ∧ transport.providers.table app entry input family key = .ok true := by
  rw [transport.providers.available_table_loop.eq_1] at accepted
  by_cases live : i.val < app.families.val.length
  · rw [ite_eq_left (show i < app.families.len from live)] at accepted
    obtain ⟨candidate, found, accepted⟩ := bindOk accepted
    obtain ⟨yes, checked, accepted⟩ := bindOk accepted
    cases yes with
    | true =>
      have same : candidate = family := by simpa using accepted
      subst candidate
      exact ⟨List.mem_iff_getElem?.mpr ⟨i.val, indexed found⟩, checked⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at accepted
      obtain ⟨next, step, rest⟩ := bindOk accepted
      have moved := advanced step
      exact availableFrom app entry input key next family rest
  · rw [ite_eq_right (show ¬i < app.families.len from live)] at accepted
    simp at accepted
termination_by app.families.val.length - i.val
decreasing_by omega

/-- The returned family is an app row whose table provider accepted this
exact retained operand. -/
theorem availableTable {app : transport.App} {entry : transport.Entry} {input : transport.Actor}
    {key : Slice U8} {family : Assign.Family}
    (accepted : transport.providers.available_table app entry input key = .ok (some family)) :
    family ∈ app.families.val ∧ transport.providers.table app entry input family key = .ok true :=
  availableFrom app entry input key 0#usize family accepted

private theorem familyAt (rows : alloc.vec.Vec Assign.Family)
    (unique : (rows.val.map fun row => row.id.val).Nodup)
    (family : Assign.Family) (k : Nat) (atFamily : rows.val[k]? = some family)
    (i : Usize) (before : i.val ≤ k) :
    transport.providers.family_loop rows family.id.deref i = .ok (some family) := by
  have live : i.val < rows.val.length := Nat.lt_of_le_of_lt before (inBounds atFamily)
  have maxLength : rows.val.length ≤ Usize.max := by scalar_tac
  have spec := alloc.vec.Vec.index_usize_spec rows i live
  obtain ⟨row, read, readRow⟩ := specReturn spec
  have atRow : rows.val[i.val]? = some row := by
    rw [List.getElem?_eq_getElem live]
    exact congrArg some readRow.symm
  obtain ⟨yes, checked, equal⟩ := sameBytes row.id.deref family.id.deref
  rw [transport.providers.family_loop.eq_1, ite_eq_left (show i < rows.len from live)]
  change alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Assign.Family) rows i =
      .ok row at read
  rw [read, bind_ok]
  dsimp only
  rw [checked, bind_ok]
  cases yes with
  | true =>
    have same := uniqueIndex unique atRow atFamily
      (by simpa only [vecDeref, alloc.vec.Vec.val] using equal.mp rfl)
    have atSame : rows.val[i.val]? = some family := by rw [same, atFamily]
    have rowEq := Option.some.inj (atRow.symm.trans atSame)
    simp [rowEq]
  | false =>
    have different : i.val ≠ k := by
      intro same
      rw [same, atFamily] at atRow
      cases Option.some.inj atRow
      exact Bool.false_ne_true (equal.mpr rfl)
    have room : i.val + (1#usize).val ≤ Usize.max := by simp; omega
    obtain ⟨next, step, moved⟩ := specReturn (Usize.add_spec (x := i) (y := 1#usize) room)
    have position : next.val = i.val + 1 := by simpa using moved
    simp only [Bool.false_eq_true, ↓reduceIte, step, bind_ok]
    exact familyAt rows unique family k atFamily next (by omega)
termination_by k - i.val
decreasing_by omega

private theorem selectsAppFamily {app : transport.App} {family : Assign.Family}
    (unique : (app.families.val.map fun row => row.id.val).Nodup)
    (member : family ∈ app.families.val) : Assign.SelectsFamily app app.name family.id family := by
  obtain ⟨k, found⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨yes, read, equal⟩ := sameBytes app.name.deref app.name.deref
  unfold Assign.SelectsFamily transport.providers.family
  dsimp only
  rw [read, equal.mpr rfl, bind_ok, ite_eq_left rfl]
  exact familyAt app.families unique family k found 0#usize (by simp)

private theorem prefixAt (app : transport.App) (variants : Slice Usize)
    (slots : alloc.vec.Vec Assign.Name) (k : Nat) (id : Usize)
    (atVariant : variants.val[k]? = some id) (i : Usize) (before : i.val ≤ k)
    (accepted : transport.providers.slot_prefix_loop app variants slots i = .ok true) :
    ∃ row key, app.actors.val[id.val]? = some row ∧
      slots.val[k]? = some key ∧ row.name.val = key.val := by
  have live : i.val < variants.val.length := Nat.lt_of_le_of_lt before (inBounds atVariant)
  rw [transport.providers.slot_prefix_loop.eq_1,
    ite_eq_left (show i < variants.len from live)] at accepted
  obtain ⟨actor, read, accepted⟩ := bindOk accepted
  obtain ⟨found, lookup, accepted⟩ := bindOk accepted
  cases found with
  | none => simp at accepted
  | some row =>
    obtain ⟨key, readSlot, accepted⟩ := bindOk accepted
    obtain ⟨yes, checked, accepted⟩ := bindOk accepted
    cases yes with
    | false => simp at accepted
    | true =>
      simp only [↓reduceIte] at accepted
      obtain ⟨yes, same, equivalent⟩ := sameBytes row.name.deref key.deref
      have comparison : row.name.val = key.val := by
        simpa only [vecDeref, alloc.vec.Vec.val] using
          equivalent.mp (Result.ok_injective (same.symm.trans checked))
      by_cases here : i.val = k
      · have readActor := sliceIndex read
        rw [here, atVariant] at readActor
        have actorEq := Option.some.inj readActor
        subst actor
        exact ⟨row, key, lookedUp lookup, here ▸ indexed readSlot, comparison⟩
      · obtain ⟨next, step, rest⟩ := bindOk accepted
        have moved := advanced step
        exact prefixAt app variants slots k id atVariant next (by omega) rest
termination_by k - i.val
decreasing_by omega

/-- A successful prefix check compares each requested actor ordinal's
app name with the corresponding family slot name. -/
theorem slotPrefix {app : transport.App} {variants : Slice Usize} {family : Assign.Family}
    (accepted : transport.providers.slot_prefix app variants family = .ok true)
    {i : Nat} {id : Usize} (atVariant : variants.val[i]? = some id) :
    ∃ row key, app.actors.val[id.val]? = some row ∧
      family.slots.val[i]? = some key ∧ row.name.val = key.val := by
  unfold transport.providers.slot_prefix at accepted
  dsimp only at accepted
  split at accepted
  · simp at accepted
  · exact prefixAt app variants family.slots i id atVariant 0#usize (by simp) accepted

private theorem checkedFields
    {app : transport.App} {entry : transport.Entry} {input : transport.Actor}
    {p : Lineage.Plan} {familyId : List U8 → List U8 → Lineage.Family}
    {bindings : Assign.Bindings} {id : Nat} {row : transport.Actor}
    {facts : transition.Materialized}
    (layout : AppLayout app p familyId)
    (reads : Assign.CheckedBindings app entry input p entry.caller.val familyId bindings)
    (atActor : app.actors.val[id]? = some row)
    (fields : Transport.LayoutObligations app entry input row facts) :
    id ∈ p.actors ∧ ∀ i role, p.role id i = some role →
      ∃ recipe, recipes bindings facts i = some recipe ∧ recipe.Checked p entry.caller.val role := by
  refine ⟨layout.actor atActor, ?_⟩
  intro i role hasRole
  rw [layout.role atActor i] at hasRole
  cases atField : row.fields.val[i]? with
  | none => simp [atField] at hasRole
  | some field =>
    have resolves : Assign.lineageRole familyId field.role = some role := by
      simpa only [atField, Option.bind_some] using hasRole
    have routing : field.role ≠ .Storage := by
      intro storage
      simp [Assign.lineageRole, storage] at resolves
    obtain ⟨assignment, atAssignment, _, checked⟩ := fields.2 i field atField
    obtain ⟨recipe, mapped, valid⟩ :=
      (Assign.assigned_sound (checked routing).2).checked_recipe reads resolves
    exact ⟨recipe, by simp [recipes, atAssignment, mapped], valid⟩

private theorem staticTargetSound
    {app : transport.App} {entry : transport.Entry} {input : transport.Actor}
    {p : Lineage.Plan} {familyId : List U8 → List U8 → Lineage.Family}
    {bindings : Assign.Bindings} {id : Usize} {proof : transition.Proof}
    (reads : Assign.CheckedBindings app entry input p entry.caller.val familyId bindings)
    (checked : Transport.StaticTemplate app entry input id proof) :
    ∃ target, staticTarget bindings id proof = some target ∧
      target.Checked p entry.caller.val ∧
      ∀ actor, target.Chooses entry.caller.val actor → actor = id.val := by
  cases proof with
  | Current =>
    have caller : id = entry.caller := checked
    exact ⟨.current, rfl, trivial, fun _ chosen => chosen.trans (congrArg UScalar.val caller.symm)⟩
  | Input _ _ _ _ _ template | Witness _ _ template =>
    cases template with
    | Expanded _ _ => exact False.elim checked
    | Binding key =>
      have provided : transport.providers.template app entry input id key.deref = .ok true := by
        rw [vecDeref]
        exact checked
      obtain ⟨read, resolved, valid⟩ := reads.template provided
      exact ⟨.named id.val read, by simp [staticTarget, Assign.Bindings.template, resolved],
        valid, fun _ chosen => chosen⟩

private theorem variantAt {variants : List Usize} {i : Nat} {actor : Lineage.Actor}
    (atActor : (variants.map UScalar.val)[i]? = some actor) :
    ∃ id : Usize, variants[i]? = some id ∧ id.val = actor := by
  rw [List.getElem?_map] at atActor
  cases read : variants[i]? with
  | none => simp [read] at atActor
  | some id => exact ⟨id, rfl, by simpa [read] using atActor⟩

private theorem selectedSlot
    {app : transport.App} {p : Lineage.Plan} {familyId : List U8 → List U8 → Lineage.Family}
    {family : Assign.Family} {variants : Slice Usize} {i : Nat} {id : Usize}
    (layout : AppLayout app p familyId) (member : family ∈ app.families.val)
    (prefixChecked : transport.providers.slot_prefix app variants family = .ok true)
    (atVariant : variants.val[i]? = some id) :
    (p.members (familyId app.name.val family.id.val))[i]? = some id.val := by
  obtain ⟨row, key, atActor, atSlot, sameName⟩ := slotPrefix prefixChecked atVariant
  let members := p.members (familyId app.name.val family.id.val)
  have ordered := layout.slots member
  have slotBound := inBounds atSlot
  have memberBound : i < members.length := ordered.length_eq ▸ slotBound
  obtain ⟨other, atOther, otherName⟩ := ordered.get slotBound memberBound
  have slotName : family.slots.val[i] = key :=
    (List.getElem?_eq_some_iff.mp atSlot).2
  change other.name.val = (family.slots.val[i]).val at otherName
  rw [slotName] at otherName
  have same : members[i] = id.val :=
    uniqueIndex layout.actorNames atOther atActor (otherName.trans sameName.symm)
  exact (List.getElem?_eq_getElem memberBound).trans (congrArg some same)

private theorem selectsValue (values : Operands) (value : transition.Ordinal)
    (nonnegative : 0 ≤ values.select value) :
    Transport.Selects value (values.select value).toNat := by
  cases value with
  | Binding _ => trivial
  | Fixed n => exact (Int.toNat_of_nonneg nonnegative).symm

private theorem selectorSound
    {app : transport.App} {entry : transport.Entry} {input : transport.Actor}
    {h : Lineage.Hashes} {p : Lineage.Plan} {familyId : List U8 → List U8 → Lineage.Family}
    {bindings : Assign.Bindings} {values : Operands} {variants : Slice Usize}
    {fixed : Option Usize} {facts : transition.Materialized} {selector : transition.Selector}
    (layout : AppLayout app p familyId)
    (reads : Assign.CheckedBindings app entry input p entry.caller.val familyId bindings)
    (obligations : Transport.SelectorObligations app entry input variants fixed facts selector) :
    ∃ target, selectorTarget bindings values variants.val selector = some target ∧
      (Lineage.Output.materialized target (recipes bindings facts)).Checked h p entry.caller.val := by
  obtain ⟨family, available, ordered⟩ := obligations.table
  obtain ⟨member, provided⟩ := availableTable available
  have selected := selectsAppFamily layout.familyNames member
  obtain ⟨read, resolved, valid⟩ := reads.table (binding := selector.table) selected
    (by simpa only [vecDeref] using provided)
  refine ⟨.selected (variants.val.map UScalar.val) read (values.select selector.value),
    by simp [selectorTarget, Assign.Bindings.table, resolved], ⟨?_, ?_⟩⟩
  · refine ⟨familyId app.name.val family.id.val, valid, ?_⟩
    intro i actor found
    obtain ⟨id, atVariant, rfl⟩ := variantAt found
    exact selectedSlot layout member ordered atVariant
  · intro actor chosen
    obtain ⟨nonnegative, atVariant⟩ := chosen
    obtain ⟨id, found, rfl⟩ := variantAt atVariant
    obtain ⟨resolvedId, resolvedAt, row, atActor, fields⟩ :=
      obligations.destinations _ (inBounds found) (selectsValue values selector.value nonnegative)
    have same := Option.some.inj (resolvedAt.symm.trans found)
    subst resolvedId
    exact checkedFields layout reads atActor fields

private theorem fixedLocal {route : transition.Route} {current : transition.CurrentActor}
    (script : Transport.ScriptKind route current = some .Fixed) :
    ∃ key, current.fixed = some key := by
  cases found : current.fixed with
  | none =>
    simp only [Transport.ScriptKind, found, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at script
    split at script <;> simp at script
  | some key => exact ⟨key, rfl⟩

/-- Every checked edge projects to a checked lineage operation. Materialized
outputs use the same recipes across all destinations of a selector. -/
theorem edgeSound
    {app : transport.App} {entry : transport.Entry} {route : transport.Route}
    {h : Lineage.Hashes} {p : Lineage.Plan} {familyId : List U8 → List U8 → Lineage.Family}
    {bindings : Assign.Bindings} {values : Operands}
    (layout : AppLayout app p familyId)
    (bindingsChecked : ∀ input, app.actors.val[entry.caller.val]? = some input →
      Assign.CheckedBindings app entry input p entry.caller.val familyId bindings)
    (fixedChecked : FixedOperands h p values route)
    (edge : Transport.RouteEdge app entry route) :
    ∃ output, project bindings values route = some output ∧ output.Checked h p entry.caller.val := by
  obtain ⟨input, atInput, dispatch⟩ := edge
  have reads := bindingsChecked input atInput
  cases destinations : route.destinations with
  | Static id =>
    rw [destinations] at dispatch
    obtain ⟨row, atActor, checked⟩ := dispatch
    cases out : route.recipe.output with
    | ExactSelf => exact ⟨.exact, by simp [project, destinations, out], trivial⟩
    | Foreign _ =>
      rw [out] at checked
      exact False.elim checked
    | Current current =>
      cases script : Transport.ScriptKind route.recipe current with
      | some kind =>
        cases kind with
        | ActiveInput => exact ⟨.exact, by simp [project, destinations, out, script], trivial⟩
        | Fixed =>
          have empty : row.fields.val = [] := by simpa only [out, script] using checked
          obtain ⟨key, fixed⟩ := fixedLocal script
          obtain ⟨width, decode⟩ := layout.empty atActor empty
          refine ⟨.fixed id.val (values.script key.val),
            by simp [project, destinations, out, script, fixed],
            ⟨layout.actor atActor, width, decode, ?_, fixedChecked id current key destinations out script fixed⟩⟩
          intro i
          simp [layout.role atActor i, empty]
      | none =>
        simp only [out, script] at checked
        obtain ⟨facts, materialized, _, template, fields⟩ := checked
        obtain ⟨target, mapped, valid, chooses⟩ := staticTargetSound reads template
        refine ⟨.materialized target (recipes bindings facts),
          by simp [project, destinations, out, script, materialized, mapped], ⟨valid, ?_⟩⟩
        intro actor chosen
        rw [chooses actor chosen]
        exact checkedFields layout reads atActor fields
  | Selector variants fixed =>
    rw [destinations] at dispatch
    obtain ⟨current, facts, selector, out, _, materialized, selected, obligations⟩ := dispatch
    obtain ⟨target, mapped, checked⟩ := selectorSound (h := h) (values := values) layout reads obligations
    have projection : selectorTarget bindings values variants.val selector = some target := mapped
    exact ⟨.materialized target (recipes bindings facts),
      by simp [project, destinations, out, materialized, selected, projection], checked⟩

/-- App-wide transport acceptance checks the projected output at every entry
and route position. -/
theorem sound : Sound := by
  intro app entries h p familyId bindings layout bindingsChecked accepted
    e entry atEntry r route atRoute values fixedChecked
  exact edgeSound layout (bindingsChecked e entry · atEntry) fixedChecked
    (Transport.sound app entries accepted e entry atEntry r route atRoute)

/-- An execution of the projected operation at a covered position can use
the same operation's checked fields in the lineage step. -/
theorem Covers.checked {h : Lineage.Hashes} {p : Lineage.Plan}
    {entries : Slice transport.Entry} {bindings : Nat → Assign.Bindings}
    (coverage : Covers h p entries bindings)
    {e r : Nat} {entry : transport.Entry} {route : transport.Route} {values : Operands}
    {output : Lineage.Output} (atEntry : entries.val[e]? = some entry)
    (atRoute : entry.routes.val[r]? = some route) (fixed : FixedOperands h p values route)
    (projected : project (bindings e) values route = some output) :
    output.Checked h p entry.caller.val := by
  obtain ⟨checked, same, valid⟩ := coverage e entry atEntry r route atRoute values fixed
  have equals := Option.some.inj (same.symm.trans projected)
  exact equals ▸ valid

end RouteOutput
