import FieldRunSpec
import StateRun

open Aeneas Aeneas.Std Validator TermRun AccessSpec FieldReadSpec
open Validator.check.access (Environment Input InputField InputRange Output Matched Syntax)

namespace FieldRun

variable {A Ty S E V : Type} {api : Syntax A Ty S E} {a : A} {env : Environment}
  {domain : Domain V} {w : World V} {pre : SlotRun.Prelude V} {src dst : Eval E V}
  {e handle target array index : E} {label : Slice U8} {value : V} {hit : Matched E}
  {input : Input} {out : Output} {range : InputRange}

local notation "tree" => api.termsTreeInst

private theorem outputMember (resolved : ResolvesOutput api a env handle out) :
    out ∈ env.outputs.val := by
  obtain ⟨_, _, _, _, _, _, _, _, _, found, _⟩ := resolved
  exact List.mem_of_getElem? found

private theorem fieldMember {f : InputField} (selected : SelectsField input label f) :
    f ∈ input.fields.val := by
  obtain ⟨_, found, _⟩ := selected
  exact List.mem_of_getElem? found

private theorem sameIndex {i j : Nat} (eq : domain.num i = domain.num j) : i = j :=
  Int.ofNat_inj.mp (domain.num_inj eq)

variable (ctx : Context api a env domain w src pre dst)
include ctx

private theorem opened (site : At api a e handle label) {binding : alloc.vec.Vec U8}
    (resolved : OpenedMember api a env handle label binding)
    (named : Named tree a target .Ident 0#usize (bytes binding.deref)) (run : dst target value) :
    src e value := by
  obtain ⟨loc, opened, input, f, id, components, read, first, active, selected, access,
    row, key, indexed, same, _⟩ := resolved
  have component := List.mem_of_getElem? indexed
  have bound := ctx.records.component (List.mem_of_getElem? active) (ctx.aligned.first active)
    (fieldMember selected) access component
  rw [Option.some.inj ((ctx.slots.ident named run).symm.trans bound), same]
  exact ctx.source.opened site read first active selected ⟨id, components, key, binding, access, component, same⟩

private theorem singleInput (site : At api a e handle label)
    (resolved : Resolves api a env handle input) (single : input.range = none)
    (checked : SingletonInput tree a env input label target hit) (run : dst target value) :
    src e value := by
  have member := SlotRun.member resolved
  have atInput : InputAt api a env domain w src handle input (w.inputs.single input) :=
    .single resolved single
  cases checked with
  | projection priority selected projection _ =>
    have result := StateRun.projection ctx.records ctx.slots ctx.states member single
      (fieldMember selected) projection run
    unfold StateRun.slotValue at result
    have ⟨_, _, same, _⟩ := selected
    rw [result, same]
    refine ctx.source.projection site atInput priority selected ?_
    intro unavailable
    simp [Projection, unavailable] at projection
  | value priority spelling shape child index _ =>
    obtain ⟨slot, read, found⟩ := ctx.target.read (.input shape child) run
    have eq := sameIndex (SlotRun.singleton ctx.inputs ctx.slots member single index read)
    subst slot
    exact ctx.source.metadata site atInput (fun _ => priority) (.inl ⟨spelling, found⟩)
  | covenant priority spelling shape child index _ =>
    obtain ⟨slot, read, found⟩ := ctx.target.covenant shape child run
    have eq := sameIndex (SlotRun.singleton ctx.inputs ctx.slots member single index read)
    subst slot
    exact ctx.source.metadata site atInput (fun _ => priority) (.inr ⟨spelling, found⟩)

private theorem singleOutput (site : At api a e handle label)
    (resolved : ResolvesOutput api a env handle out)
    (checked : SingletonOutput tree a out label target hit) (run : dst target value) :
    src e value := by
  have mem := outputMember resolved
  cases checked with
  | value location spelling indexed _ =>
    obtain ⟨operand, read, named⟩ := indexed
    obtain ⟨slot, success, found⟩ := ctx.target.read (.indexed read) run
    have eq := sameIndex (Option.some.inj ((ctx.slots.ident named success).symm.trans (ctx.aligned.single mem location)))
    subst slot
    exact ctx.source.output site (.single resolved location) (.inl ⟨spelling, found⟩)
  | script location spelling indexed _ =>
    obtain ⟨operand, read, named⟩ := indexed
    obtain ⟨slot, success, found⟩ := ctx.target.read (.indexed read) run
    have eq := sameIndex (Option.some.inj ((ctx.slots.ident named success).symm.trans (ctx.aligned.single mem (.inr location))))
    subst slot
    exact ctx.source.output site (.single resolved (.inr location))
      (.inr ⟨spelling, ⟨_, location⟩, found⟩)

/-- Reading a single field cache also recovers the source index. Each
entry belongs to the input selected at that relative position. -/
private theorem cachedField {f : InputField} {relative : E}
    (member : input ∈ env.inputs.val) (ranged : input.range = some range)
    (partialState : ¬ Complete input) (fieldAt : f ∈ input.fields.val) (available : f.access ≠ .Unavailable)
    (cache : CacheIndex tree a target f.cache.deref relative)
    (guarded : CheckedIndex tree a range.position index relative hit)
    (pair : ∀ x y, hit.pair = some (x, y) → Preserves src dst x y)
    (run : dst target value) :
    ∃ q slot, src index (domain.num q) ∧ SlotRun.Selected domain w.inputs range q slot ∧
      value = w.records.field (w.records.state slot) (bytes f.name.deref) := by
  obtain ⟨binding, shape, base, named, subscript⟩ := cache
  obtain ⟨values, q, read, checked, sub⟩ := ctx.states.index shape base subscript run
  obtain ⟨lo, hi, actual⟩ := ctx.bounds member ranged guarded pair checked
  obtain ⟨slot, cache, selected, lookup, entry⟩ :=
    ctx.aligned.cache member ranged partialState fieldAt available lo hi
  cases Option.some.inj ((ctx.slots.ident named read).symm.trans lookup)
  exact ⟨q, slot, actual, selected, Option.some.inj (sub.symm.trans entry)⟩

private theorem rangedInput (site : At api a e handle label)
    (shape : Shape tree a handle .Index 2#usize) (left : Child tree a handle 0#usize array)
    (right : Child tree a handle 1#usize index) (resolved : Resolves api a env array input)
    (ranged : input.range = some range)
    (checked : RangedInput tree a input range label index target hit)
    (pair : ∀ x y, hit.pair = some (x, y) → Preserves src dst x y) (run : dst target value) :
    src e value := by
  have member := SlotRun.member resolved
  have readSlot : ∀ {expr slot}, RangedSlot tree a range index expr hit →
      dst expr (domain.num (slot : Nat)) → InputAt api a env domain w src handle input slot := by
    intro expr slot checkedSlot read
    obtain ⟨q, actual, indexValue, selected, eq⟩ :=
      SlotRun.rangedSlot ctx.inputs ctx.slots ctx.bounds member ranged checkedSlot pair read
    rw [sameIndex eq]
    exact .ranged shape left right resolved ranged indexValue selected
  cases checked with
  | value spelling read child slot =>
    obtain ⟨_, readIndex, found⟩ := ctx.target.read (.input read child) run
    exact ctx.source.metadata site (readSlot slot readIndex) (by simp [ranged]) (.inl ⟨spelling, found⟩)
  | covenant spelling read child slot =>
    obtain ⟨_, readIndex, found⟩ := ctx.target.covenant read child run
    exact ctx.source.metadata site (readSlot slot readIndex) (by simp [ranged]) (.inr ⟨spelling, found⟩)
  | field selected available notValue notCov access guarded _ _ =>
    have priority : ProjectionAllowed input label := .inr ⟨notValue, notCov⟩
    rcases access with ⟨complete, named, obj, child, cache⟩ | ⟨partialState, cache⟩
    · obtain ⟨_, read, result⟩ := ctx.states.field named child run
      obtain ⟨q, slot, indexValue, chosen, state⟩ :=
        StateRun.cached ctx.records ctx.slots ctx.states ctx.bounds member ranged
          (StateRun.complete complete) cache guarded pair read
      rw [result, state]
      exact ctx.source.projection site (.ranged shape left right resolved ranged indexValue chosen)
        priority selected available
    · obtain ⟨q, slot, indexValue, chosen, result⟩ :=
        cachedField ctx member ranged partialState (fieldMember selected) available cache guarded pair run
      have ⟨_, _, same, _⟩ := selected
      rw [result, same]
      exact ctx.source.projection site (.ranged shape left right resolved ranged indexValue chosen)
        priority selected available

private theorem rangedOutput (site : At api a e handle label)
    (shape : Shape tree a handle .Index 2#usize) (left : Child tree a handle 0#usize array)
    (right : Child tree a handle 1#usize index) (resolved : ResolvesOutput api a env array out)
    (isValue : bytes label = spelling "value")
    (checked : RangedOutput tree a out index target hit)
    (pair : ∀ x y, hit.pair = some (x, y) → Preserves src dst x y) (run : dst target value) :
    src e value := by
  obtain ⟨location, r, relative, read, child, access, guarded, _, _⟩ := checked
  obtain ⟨slot, atSlot, found⟩ := ctx.target.read (.output read child) run
  refine ctx.source.output site (slot := slot) (out := out) ?_ (.inl ⟨isValue, found⟩)
  have member := outputMember resolved
  generalize loc : out.location = mode at access
  cases access with
  | authorized call base active operand offset =>
    have ranged : ValuesSpec.OutputRange out _ := .inl loc
    obtain ⟨actual, i, k, baseValue, ordinal, position, result⟩ :=
      ctx.target.authorized call base operand atSlot
    rw [sameIndex (ctx.slots.active active baseValue), ctx.aligned.active] at position
    obtain ⟨q, checkedIndex, sum⟩ := SlotRun.offset ctx.slots offset ordinal
    obtain ⟨lo, hi, indexValue⟩ := ctx.outputs member ranged guarded pair checkedIndex
    refine .ranged shape left right resolved ranged indexValue lo hi ?_
    have start := ctx.aligned.start member ranged
    rw [sameIndex result]
    simp only [outputSlots, loc, List.getElem?_drop]
    convert position using 2
    omega
  | observed call base named operand offset =>
    have ranged : ValuesSpec.OutputRange out _ := .inr (.inl ⟨_, loc⟩)
    obtain ⟨actual, i, k, baseValue, ordinal, position, result⟩ :=
      ctx.target.observed call base operand atSlot
    rw [Option.some.inj ((ctx.slots.ident named baseValue).symm.trans
      (ctx.aligned.observed member loc))] at position
    obtain ⟨q, checkedIndex, sum⟩ := SlotRun.offset ctx.slots offset ordinal
    obtain ⟨lo, hi, indexValue⟩ := ctx.outputs member ranged guarded pair checkedIndex
    refine .ranged shape left right resolved ranged indexValue lo hi ?_
    have start := ctx.aligned.start member ranged
    rw [sameIndex result]
    simp only [outputSlots, loc, List.getElem?_drop]
    convert position using 2
    omega
  | spawned cache =>
    have ranged : ValuesSpec.OutputRange out _ := .inr (.inr ⟨_, loc⟩)
    obtain ⟨binding, access, base, named, subscript⟩ := cache
    obtain ⟨values, q, baseValue, readIndex, sub⟩ := ctx.states.index access base subscript atSlot
    obtain ⟨lo, hi, indexValue⟩ := ctx.outputs member ranged guarded pair readIndex
    obtain ⟨array, actual, lookup, entry, position⟩ := ctx.aligned.spawned member loc lo hi
    cases Option.some.inj ((ctx.slots.ident named baseValue).symm.trans lookup)
    refine .ranged shape left right resolved ranged indexValue lo hi ?_
    rw [sameIndex (Option.some.inj (sub.symm.trans entry))]
    simpa only [outputSlots, loc] using position

omit ctx in
/-- Each successful qualified read selects the source field or transaction
metadata at the declared input or output, including indexed reads. -/
theorem field {terms : check.values.Terms A Ty S E} {x y : E}
    (sem : Laws terms a env domain src dst)
    (read : FieldReadSpec.Field terms.accessSyntaxInst a env x y hit)
    (children : Values.AccessChildren terms a (Preserves src dst) x y hit) :
    Preserves src dst x y := by
  obtain ⟨w, pre, ctx⟩ := sem
  obtain ⟨h, handle, observed, kind, child, qualified⟩ := read
  have site : At terms.accessSyntaxInst a x handle h.name := ⟨h, observed, kind, child, rfl⟩
  intro value run
  cases qualified with
  | opened resolved named _ => exact opened ctx site resolved named run
  | singletonInput resolved single checked => exact singleInput ctx site resolved single checked run
  | singletonOutput resolved checked => exact singleOutput ctx site resolved checked run
  | ranged shape left right resolved =>
    cases resolved with
    | input member ranged checked =>
      exact rangedInput ctx site shape left right member ranged checked children.1 run
    | output member isValue checked =>
      exact rangedOutput ctx site shape left right member isValue checked children.1 run

end FieldRun
