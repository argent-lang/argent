import LineageSpec

namespace Lineage

/-- The checked byte slice picks the hash at the corresponding ordinal. -/
theorem slot_ordered (template : Actor → Bytes)
    (width : ∀ actor, (template actor).length = 32)
    (actors : List Actor) (i : Nat) (actor : Actor) (atIndex : actors[i]? = some actor) :
    slot (actors.flatMap template) i = some (template actor) := by
  induction i generalizing actors with
  | zero =>
    cases actors with
    | nil => simp at atIndex
    | cons first rest =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atIndex
      subst first
      have cut : (template actor ++ rest.flatMap template).take 32 = template actor := by
        rw [← width actor, List.take_append_length]
      simp [slot, cut, width]
  | succ i ih =>
    cases actors with
    | nil => simp at atIndex
    | cons first rest =>
      have offset : (i + 1) * 32 = (template first).length + i * 32 := by
        rw [width]
        omega
      simpa only [slot, List.flatMap_cons, offset, List.drop_length_add_append] using
        ih rest (List.getElem?_cons_succ.symm.trans atIndex)

theorem TableRead.sound {h : Hashes} {p : Plan} {seen : Presented}
    {env : Env} {owner : Actor} {family : Family} {read : TableRead} {bytes : Bytes}
    (binding : Binding h p seen) (context : ContextOK h p owner env.fields)
    (presented : seen.Witnesses env)
    (checked : read.Checked p owner family) (readValue : read.eval h env = some bytes) :
    bytes = p.table h family := by
  cases read with
  | field id =>
    exact Option.some.inj (readValue.symm.trans (context id (.table family) checked))
  | opening id witness width =>
    obtain ⟨fieldRole, tableWidth⟩ := checked
    have stored := context id (.commitment family) fieldRole
    cases witnessValue : env.witness witness with
    | none => simp [TableRead.eval, stored, witnessValue] at readValue
    | some table =>
      simp only [TableRead.eval, stored, witnessValue, Plan.value] at readValue
      change (if table.length = width ∧ h.table table = h.table (p.table h family)
        then some table else none) = some bytes at readValue
      split at readValue
      · rename_i verified
        exact (Option.some.inj readValue).symm.trans
          (binding.opensTable family table (presented witness table witnessValue)
            (verified.1.trans tableWidth) verified.2)
      · simp at readValue

theorem TemplateRead.sound {h : Hashes} {p : Plan} {seen : Presented}
    {env : Env} {owner actor : Actor} {read : TemplateRead} {bytes : Bytes}
    (binding : Binding h p seen) (context : ContextOK h p owner env.fields)
    (presented : seen.Witnesses env)
    (checked : read.Checked p owner actor) (readValue : read.eval h env = some bytes) :
    bytes = h.template (p.frame actor) := by
  cases read with
  | field id =>
    exact Option.some.inj (readValue.symm.trans (context id (.template actor) checked))
  | slot table i =>
    obtain ⟨family, tableRole, ordered⟩ := checked
    cases tableValue : table.eval h env with
    | none => simp [TemplateRead.eval, tableValue] at readValue
    | some contents =>
      have anchored := table.sound binding context presented tableRole tableValue
      have selected := slot_ordered (fun a => h.template (p.frame a)) binding.templateWidth
        (p.members family) i actor ordered
      rw [TemplateRead.eval, tableValue, Option.bind_some, anchored, Plan.table, selected] at readValue
      exact (Option.some.inj readValue).symm

/-- The same template read also authenticates frame bytes used by a peer
read, when the input builtin checks that hash on those bytes. -/
theorem TemplateRead.authenticates {h : Hashes} {p : Plan} {seen : Presented}
    {env : Env} {owner actor : Actor} {read : TemplateRead} {frame : Frame}
    (binding : Binding h p seen) (context : ContextOK h p owner env.fields)
    (presented : seen.Witnesses env) (known : actor ∈ p.actors) (observed : seen.frame frame)
    (checked : read.Checked p owner actor) (hashCheck : read.eval h env = some (h.template frame)) :
    frame = p.frame actor :=
  binding.opensFrame actor known frame observed (read.sound binding context presented checked hashCheck)

private theorem assemble_sound {h : Hashes} {p : Plan} {seen : Presented}
    {env : Env} {owner : Actor} {parts : List TemplateRead} {actors : List Actor} {bytes : Bytes}
    (binding : Binding h p seen) (context : ContextOK h p owner env.fields)
    (presented : seen.Witnesses env)
    (ordered : Assembles p owner parts actors) (readValue : assemble h env parts = some bytes) :
    bytes = actors.flatMap (fun actor => h.template (p.frame actor)) := by
  induction parts generalizing actors bytes with
  | nil =>
    cases actors with
    | nil => exact (Option.some.inj readValue).symm
    | cons _ _ => exact False.elim ordered
  | cons read rest ih =>
    cases actors with
    | nil => exact False.elim ordered
    | cons actor actors =>
      obtain ⟨correctRead, correctRest⟩ := ordered
      cases firstValue : read.eval h env with
      | none => simp [assemble, firstValue] at readValue
      | some first =>
        cases restValue : assemble h env rest with
        | none => simp [assemble, firstValue, restValue] at readValue
        | some tail =>
          have firstCorrect := read.sound binding context presented correctRead firstValue
          have tailCorrect := ih correctRest restValue
          simp [assemble, firstValue, restValue, ← firstCorrect, ← tailCorrect] at readValue ⊢
          exact readValue.symm

theorem TableValue.sound {h : Hashes} {p : Plan} {seen : Presented}
    {env : Env} {owner : Actor} {family : Family} {value : TableValue} {bytes : Bytes}
    (binding : Binding h p seen) (context : ContextOK h p owner env.fields)
    (presented : seen.Witnesses env)
    (checked : value.Checked p owner family) (readValue : value.eval h env = some bytes) :
    bytes = p.table h family := by
  cases value with
  | read table => exact table.sound binding context presented checked readValue
  | assemble parts => exact assemble_sound binding context presented checked readValue

theorem Recipe.sound {h : Hashes} {p : Plan} {seen : Presented}
    {env : Env} {owner : Actor} {role : Role} {recipe : Recipe} {bytes : Bytes}
    (binding : Binding h p seen) (context : ContextOK h p owner env.fields)
    (presented : seen.Witnesses env)
    (checked : recipe.Checked p owner role) (readValue : recipe.eval h env = some bytes) :
    bytes = p.value h role := by
  cases recipe with
  | carry id => exact Option.some.inj (readValue.symm.trans (context id role checked))
  | template read =>
    cases role <;> simp only [Recipe.Checked] at checked
    case template actor => exact read.sound binding context presented checked readValue
    all_goals contradiction
  | table value =>
    cases role <;> simp only [Recipe.Checked] at checked
    case table family => exact value.sound binding context presented checked readValue
    all_goals contradiction
  | commit value =>
    cases role <;> simp only [Recipe.Checked] at checked
    case commitment family =>
      cases tableValue : value.eval h env with
      | none => simp [Recipe.eval, tableValue] at readValue
      | some table =>
        have anchored := value.sound binding context presented checked tableValue
        simp only [Recipe.eval, tableValue, Option.map_some, Option.some.injEq] at readValue
        exact readValue.symm.trans (congrArg h.table anchored)
    all_goals contradiction

theorem evaluateFields_sound {h : Hashes} {p : Plan} {seen : Presented}
    {env : Env} {owner actor : Actor} {recipes : Recipes}
    (binding : Binding h p seen) (context : ContextOK h p owner env.fields)
    (presented : seen.Witnesses env)
    (checked : ∀ field role, p.role actor field = some role →
      ∃ recipe, recipes field = some recipe ∧ recipe.Checked p owner role)
    (evaluated : ∀ field role, p.role actor field = some role →
      ∃ bytes, evaluateFields h env recipes field = some bytes) :
    ContextOK h p actor (evaluateFields h env recipes) := by
  intro field role declared
  obtain ⟨recipe, code, correct⟩ := checked field role declared
  obtain ⟨bytes, result⟩ := evaluated field role declared
  have readValue : recipe.eval h env = some bytes := by
    simpa [evaluateFields, code] using result
  exact result.trans (congrArg some (recipe.sound binding context presented correct readValue))

theorem Target.sound {h : Hashes} {p : Plan} {seen : Presented}
    {env : Env} {owner : Actor} {target : Target} {frame : Frame}
    (binding : Binding h p seen) (context : ContextOK h p owner env.fields)
    (presented : seen.Witnesses env) (observed : seen.frame frame)
    (checked : target.Checked p owner) (passed : target.Passes h p env owner frame)
    (admitted : ∀ actor, target.Chooses owner actor → actor ∈ p.actors) :
    ∃ actor, target.Chooses owner actor ∧ frame = p.frame actor := by
  cases target with
  | current => exact ⟨owner, rfl, passed⟩
  | named actor expected =>
    exact ⟨actor, rfl, expected.authenticates binding context presented (admitted actor rfl)
      observed checked passed⟩
  | selected variants table ordinal =>
    obtain ⟨nonnegative, inBounds, selected⟩ := passed
    obtain ⟨family, tableChecked, prefixOrder⟩ := checked
    have variant : variants[ordinal.toNat]? = some variants[ordinal.toNat] :=
      List.getElem?_eq_getElem inBounds
    have choice : (.selected variants table ordinal : Target).Chooses owner variants[ordinal.toNat] :=
      ⟨nonnegative, variant⟩
    have expected : (.slot table ordinal.toNat : TemplateRead).Checked p owner variants[ordinal.toNat] :=
      ⟨family, tableChecked, prefixOrder ordinal.toNat _ variant⟩
    exact ⟨_, choice, TemplateRead.authenticates binding context presented
      (admitted _ choice) observed expected selected⟩

private theorem Frame.sameState {frame : Frame} {s t : Bytes}
    (same : frame.redeem s = frame.redeem t) : s = t := by
  unfold Frame.redeem at same
  exact (List.append_right_inj frame.pre).mp ((List.append_left_inj frame.post).mp same)

/-- Disjoint frames make every accepted input interpretation agree. -/
theorem Unambiguous.compatible {p : Plan} (unique : Unambiguous p) : Compatible p := by
  intro a knownA b knownB s t widthA widthB sameScript
  have sameActor := unique a knownA b knownB s t widthA widthB sameScript
  subst b
  rw [Frame.sameState sameScript]
  exact ⟨rfl, rfl⟩

/-- The spent lock and actual input execution recover the established
context. A field read by the active actor has its root's expected value. -/
theorem Active.sound {h : Hashes} {p : Plan} {seen : Presented} {coin : Coin}
    {actor : Actor} {env : Env}
    (binding : Binding h p seen) (compatible : Compatible p) (correct : CoinOK h p coin)
    (active : Active h p seen coin actor env) :
    CoinOKFor h p actor coin ∧ ContextOK h p actor env.fields := by
  obtain ⟨intended, known, original, originalFields, originalWidth, originalDecode, lock, expected⟩ :=
    correct
  obtain ⟨state, width, stateDecode, observed, stateLock⟩ := active.opensInput
  have sameScript := binding.opensLock intended known original ((p.frame actor).redeem state)
    originalWidth observed (stateLock.symm.trans lock)
  obtain ⟨roles, decoders⟩ :=
    compatible actor active.knownActor intended known state original width originalWidth sameScript
  have sameFields := Option.some.inj (originalDecode.symm.trans (decoders.symm.trans stateDecode))
  subst originalFields
  have activeContext : ContextOK h p actor env.fields := by
    intro field role declared
    exact expected field role (roles ▸ declared)
  exact ⟨⟨active.knownActor, state, env.fields, width, stateDecode, stateLock, activeContext⟩, activeContext⟩

/-- The checked code establishes the chosen output actor and the full
compiler-owned context in the state committed by its locking script. -/
theorem Output.sound {h : Hashes} {p : Plan} {seen : Presented} {env : Env}
    {owner : Actor} {input output : Coin} {code : Output}
    (binding : Binding h p seen) (correct : CoinOKFor h p owner input)
    (context : ContextOK h p owner env.fields) (presented : seen.Witnesses env)
    (checked : code.Checked h p owner) (passed : code.Passes h p seen env owner input output) :
    ∃ actor, code.Chooses owner actor ∧ CoinOKFor h p actor output := by
  cases code with
  | exact =>
    obtain ⟨known, state, fields, width, decoded, lock, expected⟩ := correct
    exact ⟨owner, rfl, known, state, fields, width, decoded, passed.trans lock, expected⟩
  | fixed actor constantLock =>
    obtain ⟨known, width, decoded, noFields, lock⟩ := checked
    refine ⟨actor, rfl, known, [], fun _ => none, width.symm, decoded, passed.trans lock, ?_⟩
    intro field role declared
    rw [noFields field] at declared
    contradiction
  | materialized target recipes =>
    obtain ⟨targetChecked, fieldsChecked⟩ := checked
    obtain ⟨frame, state, observed, hashCheck, lock, materialized⟩ := passed
    obtain ⟨actor, chosen, frameCorrect⟩ := target.sound binding context presented observed
      targetChecked hashCheck (fun actor chosen => (fieldsChecked actor chosen).1)
    obtain ⟨known, fieldsChecked⟩ := fieldsChecked actor chosen
    obtain ⟨width, decoded, evaluated⟩ := materialized actor chosen
    rw [frameCorrect] at lock
    exact ⟨actor, chosen, known, state, evaluateFields h env recipes, width, decoded, lock,
      evaluateFields_sound binding context presented fieldsChecked evaluated⟩

theorem Tx.authorized_slot {tx : Tx} {output : Continuation} (member : output ∈ tx.outputs) :
    ∃ i : Nat, (tx.authorized output.owner)[i]? = some output.coin := by
  apply List.mem_iff_getElem?.mp
  apply List.mem_map_of_mem
  exact List.mem_filter.mpr ⟨member, by simp⟩

/-- The continuation at any real authorized slot has the actor selected by
its checked route. The slot is local to the authorizing input. -/
theorem TypedStep.output_sound {h : Hashes} {p : Plan} {seen : Presented}
    {live : List Coin} {tx : Tx} {input slot : Nat} {output : Coin}
    (binding : Binding h p seen) (compatible : Compatible p)
    (before : Initialized h p live) (step : TypedStep h p seen live tx)
    (spent : input ∈ tx.spends) (atSlot : (tx.authorized input)[slot]? = some output) :
    ∃ actor, CoinOKFor h p actor output ∧
      ∃ coin ∈ live, coin.outpoint = input ∧
        ∃ (owner : Actor) (env : Env) (code : Output),
          Active h p seen coin owner env ∧ code.Checked h p owner ∧
          code.Passes h p seen env owner coin output ∧ code.Chooses owner actor := by
  obtain ⟨coin, member, outpoint, owner, env, active, covers⟩ := step.executes input spent
  obtain ⟨correct, context⟩ := active.sound binding compatible (before coin member)
  obtain ⟨code, checked, passed⟩ := covers slot output atSlot
  obtain ⟨actor, chosen, correct⟩ := code.sound binding correct context active.witnesses checked passed
  exact ⟨actor, correct, coin, member, outpoint, owner, env, code, active, checked, passed, chosen⟩

theorem TypedStep.preserves {h : Hashes} {p : Plan} {seen : Presented}
    {live : List Coin} {tx : Tx}
    (binding : Binding h p seen) (compatible : Compatible p)
    (before : Initialized h p live) (step : TypedStep h p seen live tx) :
    Initialized h p (tx.after live) := by
  intro coin member
  rcases List.mem_append.mp member with surviving | created
  · exact before coin (List.mem_filter.mp surviving).1
  · obtain ⟨output, inTx, same⟩ := List.mem_map.mp created
    subst coin
    obtain ⟨slot, atSlot⟩ := Tx.authorized_slot inTx
    obtain ⟨actor, correct, _⟩ :=
      step.output_sound binding compatible before (step.substrate.owned output inTx) atSlot
    exact ⟨actor, correct⟩

/-- App-wide route identity from correct genesis. An ordinary transaction
preserves the invariant for all unspent outputs and every newly authorized
continuation. An authorized handoff starts the invariant under the newly
checked root over the entire post-handoff live set. -/
theorem sound : Sound := by
  intro h seen authority genesis root initial live history
  induction history with
  | genesis initialized => exact initialized
  | typed _ binding compatible step ih => exact step.preserves binding compatible ih
  | migrate _ handoff _ => exact handoff.initialized

namespace Tests

private def first : Bytes := List.replicate 32 3
private def second : Bytes := List.replicate 32 9
private def orderedTable : Bytes := first ++ second

private def fixture (h : Hashes) (witness : Bytes) : Env :=
  ⟨fun
    | 0 => some first
    | 1 => some second
    | 2 => some (h.table orderedTable)
    | _ => none,
   fun i => if i = 0 then some witness else none⟩

example (h : Hashes) :
    (Recipe.commit (.assemble [.field 0, .field 1])).eval h (fixture h []) =
      some (h.table orderedTable) := rfl

example (h : Hashes) :
    (TemplateRead.slot (.opening 2 0 64) 1).eval h (fixture h orderedTable) = some second := by
  simp [TemplateRead.eval, TableRead.eval, fixture, orderedTable, first, second, slot]

example (h : Hashes) :
    (TemplateRead.slot (.field 0) 1).eval h (fixture h []) = none := by
  simp [TemplateRead.eval, fixture, TableRead.eval, first, slot]

example (h : Hashes) (different : h.table (second ++ first) ≠ h.table orderedTable) :
    (TableRead.opening 2 0 64).eval h (fixture h (second ++ first)) = none := by
  simp [TableRead.eval, fixture, different]

/-- The checked table assembly uses every actor in the family's order. -/
example (p : Plan) (owner : Actor) {left right : Actor} (distinct : left ≠ right)
    (firstRole : p.role owner 0 = some (.template left))
    (secondRole : p.role owner 1 = some (.template right)) :
    Assembles p owner [.field 0, .field 1] [left, right] ∧
      ¬ Assembles p owner [.field 1, .field 0] [left, right] := by
  simp [Assembles, TemplateRead.Checked, firstRole, secondRole, Ne.symm distinct]

private def firstOutput : Coin := ⟨17, [3]⟩
private def secondOutput : Coin := ⟨18, [9]⟩
private def thirdOutput : Coin := ⟨19, [13]⟩

/-- An input can authorize multiple outputs separated by a different owner's
output. Each input uses its own ordinal sequence. -/
example :
    let tx : Tx := ⟨[4, 8], [⟨4, firstOutput⟩, ⟨8, secondOutput⟩, ⟨4, thirdOutput⟩]⟩
    (tx.authorized 4)[1]? = some thirdOutput ∧ (tx.authorized 8)[1]? = none :=
  ⟨rfl, rfl⟩

private def migrationPlan (actors : List Actor) : Plan where
  actors := actors
  frame actor := ⟨[UInt8.ofNat actor], []⟩
  width _ := 0
  role _ _ := none
  decode _ _ := some (fun _ => none)
  members _ := []
  openLineage actor := actor == 0

private def migrationCoin (h : Hashes) (actor : Actor) (outpoint : Nat) : Coin :=
  ⟨outpoint, h.lock [UInt8.ofNat actor]⟩

private theorem migrationCoin_ok (h : Hashes) {actor : Actor} {actors : List Actor}
    (admitted : actor ∈ actors) (outpoint : Nat) :
    CoinOK h (migrationPlan actors) (migrationCoin h actor outpoint) := by
  refine ⟨actor, admitted, [], fun _ => none, rfl, rfl, rfl, ?_⟩
  intro _ _ impossible
  contradiction

/-- The migrating input is replaced while a V1 output survives. The
authorized V2 output can be closed. Both are admitted by the new root. -/
example (h : Hashes) :
    Initialized h (migrationPlan [0, 1]) [migrationCoin h 0 8, migrationCoin h 1 17] := by
  let original := migrationPlan [0]
  let next := migrationPlan [0, 1]
  let spent := migrationCoin h 0 4
  let survivor := migrationCoin h 0 8
  let output := migrationCoin h 1 17
  let tx : Tx := ⟨[4], [⟨4, output⟩]⟩
  let seen : Presented := ⟨fun _ => False, fun _ => False, fun bytes => bytes = [0]⟩
  let authority : Authority := ⟨fun _ actor _ input => actor = 0 ∧ input = 4,
    fun _ root _ input => root.actors = [0, 1] ∧ input = 4⟩
  have before : Initialized h original [spent, survivor] := by
    intro coin member
    simp at member
    rcases member with rfl | rfl
    · exact migrationCoin_ok h (by simp) 4
    · exact migrationCoin_ok h (by simp) 8
  have handoff : Handoff h original next seen authority [spent, survivor] tx := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro input member
      have eq : input = 4 := List.mem_singleton.mp member
      subst input
      exact ⟨spent, by simp, rfl⟩
    · intro continuation member
      change continuation ∈ [⟨4, output⟩] at member
      rw [List.mem_singleton.mp member]
      exact List.mem_singleton.mpr rfl
    · let env : Env := ⟨fun _ => none, fun _ => none⟩
      refine ⟨4, by simp [tx], spent, by simp, rfl, 0, env, output, ?_,
        rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      refine ⟨by simp [original, migrationPlan], ⟨[], rfl, rfl, rfl, rfl⟩, ?_⟩
      intro i bytes absent
      contradiction
    · change Initialized h next [survivor, output]
      intro coin member
      simp at member
      rcases member with rfl | rfl
      · exact migrationCoin_ok h (by simp) 8
      · exact migrationCoin_ok h (by simp) 17
  exact sound (.migrate (.genesis original [spent, survivor] before) handoff)

example {h : Hashes} {p next : Plan} {seen : Presented} {authority : Authority}
    {live : List Coin} {tx : Tx} (closed : ∀ actor, p.openLineage actor = false) :
    ¬ Handoff h p next seen authority live tx := by
  intro step
  obtain ⟨_, _, _, _, _, actor, _, _, _, opened, _⟩ := step.handoff
  simp [closed actor] at opened

end Tests
end Lineage
