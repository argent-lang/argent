import StateRunSpec
import SlotRun

open Aeneas Aeneas.Std Validator AccessSpec TermRun
open Validator.check.access (Environment Input InputField InputRange Matched)
open Validator.check.terms (Tree Head)
open Validator.check.values (Terms)

namespace StateRun

variable {A Ty S E V : Type} {tree : Tree A Ty S E} {a : A} {env : Environment}
  {domain : Domain V} {bindings : SlotRun.Bindings V} {pre : SlotRun.Prelude V}
  {records : Records V} {src dst : Eval E V} {input : Input} {e : E} {value : V}

private theorem named {k n label}
    (h : StateReadSpec.Named tree a e k n label) : Named tree a e k n (bytes label) := by
  obtain ⟨view, read, kind, arity, rfl⟩ := h
  exact ⟨view, read, kind, arity, rfl⟩

private theorem resolves {api : check.access.Syntax A Ty S E}
    (h : StateReadSpec.Resolves api a env e input) : Resolves api a env e input := by
  obtain ⟨shape, site, id, read, ⟨row, atRow, first⟩, decl⟩ := h
  exact ⟨shape, site, row, id, read, atRow, first, decl⟩

private theorem projectionShape {field : InputField}
    (h : StateReadSpec.Projection tree a env input field e) :
    FieldReadSpec.Projection tree a env input field e := by
  unfold StateReadSpec.Projection at h
  unfold FieldReadSpec.Projection
  cases access : field.access <;> rw [access] at h
  case Unavailable => exact h
  case Physical label =>
    cases origin : input.origin <;> rw [origin] at h
    case Active => exact named h
    case External =>
      obtain ⟨reads, fieldRead, receiver, child, ident⟩ := h
      exact ⟨reads, named fieldRead, receiver, child, named ident⟩
  case Opened id components =>
    obtain ⟨state, decl, record, fields⟩ := h
    refine ⟨state, decl, named record, ?_⟩
    intro i bound
    obtain ⟨label, binding, child, component, read, ident⟩ := fields i bound
    exact ⟨label, binding, child, component, read, named ident⟩

private theorem position {X : Type} {xs : alloc.vec.Vec X} {x : X} (h : x ∈ xs.val) :
    ∃ i : Usize, i.val < xs.val.length ∧ xs.val[i.val]? = some x := by
  obtain ⟨j, cell⟩ := List.mem_iff_getElem?.mp h
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp cell
  have bound : xs.val.length ≤ Usize.max := by
    change xs.len.val ≤ Usize.max
    scalar_tac
  have room : j < 2 ^ UScalarTy.Usize.numBits := by
    rw [← UScalar.max_USize_eq, UScalar.max] at bound
    omega
  refine ⟨Usize.ofNatCore j room, ?_⟩
  rw [Usize.ofNatCore_val_eq]
  exact ⟨lt, cell⟩

variable (aligned : Aligned env domain bindings pre records)
  (slots : SlotRun.Target tree a domain pre dst)
  (target : Target tree a domain records dst)

include aligned slots target

/-- A projection is justified by the selected physical binding or, for
an opened field, by all component values in its nominal layout. -/
theorem projection {field : InputField}
    (member : input ∈ env.inputs.val) (single : input.range = none)
    (fieldAt : field ∈ input.fields.val)
    (read : FieldReadSpec.Projection tree a env input field e) (run : dst e value) :
    value = slotValue bindings records input field := by
  unfold FieldReadSpec.Projection at read
  cases access : field.access <;> rw [access] at read
  case Unavailable => exact False.elim read
  case Physical label =>
    cases origin : input.origin <;> rw [origin] at read
    case Active =>
      exact Option.some.inj ((slots.ident read run).symm.trans
        (aligned.active member single fieldAt access origin))
    case External =>
      obtain ⟨rfl, fieldRead, receiver, child, ident⟩ := read
      obtain ⟨raw, evaluated, rfl⟩ := target.field fieldRead child run
      obtain ⟨expected, bound, actual⟩ := aligned.external member single fieldAt access origin
      cases Option.some.inj ((slots.ident ident evaluated).symm.trans bound)
      exact actual
  case Opened id components =>
    obtain ⟨decl, found, shape, fields⟩ := read
    obtain ⟨typed, projected⟩ := target.record shape run
    obtain ⟨expected, labels⟩ := aligned.opened member single fieldAt access found
    apply records.ext typed expected
    rw [labels]
    intro label present
    obtain ⟨⟨key, binding⟩, belongs, rfl⟩ := List.mem_map.mp present
    obtain ⟨i, bound, cell⟩ := position belongs
    obtain ⟨key', binding', child, actual, readChild, ident⟩ := fields i bound
    cases Option.some.inj (actual.symm.trans cell)
    exact Option.some.inj ((slots.ident ident (projected bound readChild)).symm.trans
      (aligned.component member single fieldAt access belongs))

private theorem materialized (member : input ∈ env.inputs.val) (single : input.range = none)
    (authored : input.authored = true)
    (read : StateReadSpec.Materialized tree a env input e) (run : dst e value) :
    value = records.state (bindings.single input) := by
  cases read with
  | binding origin ident =>
    exact Option.some.inj ((slots.ident (named ident) run).symm.trans
      (aligned.direct member single authored origin))
  | fields _ decl record fields =>
    obtain ⟨typed, children⟩ := target.record (named record) run
    obtain ⟨expected, labels⟩ := aligned.layout member single authored decl
    apply records.ext typed expected
    rw [labels]
    intro label present
    obtain ⟨field, belongs, rfl⟩ := List.mem_map.mp present
    obtain ⟨i, bound, cell⟩ := position belongs
    obtain ⟨actual, child, atField, readChild, part⟩ := fields i bound
    cases Option.some.inj (atField.symm.trans cell)
    exact projection aligned slots target member single belongs (projectionShape part)
      (children bound readChild)

omit aligned slots target in
theorem complete (full : FieldReadSpec.Complete input) : StateReadSpec.CompleteRange input := by
  refine ⟨full.1, full.2.1, ?_⟩
  intro i bound
  exact ⟨_, List.getElem?_eq_getElem bound, full.2.2 _ (List.getElem_mem bound)⟩

/-- The cache lookup uses a checked relative index. The same index
selects the source input in its covenant's transaction list. -/
theorem cached {range : InputRange} {source relative : E} {hit : Matched E}
    (bounds : SlotRun.Bounds tree a env domain src dst bindings)
    (member : input ∈ env.inputs.val) (ranged : input.range = some range)
    (full : StateReadSpec.CompleteRange input)
    (cache : FieldReadSpec.CacheIndex tree a e range.authored_cache.deref relative)
    (index : CheckedIndex tree a range.position source relative hit)
    (pair : ∀ x y, hit.pair = some (x, y) → Preserves src dst x y) (run : dst e value) :
    ∃ q slot, src source (domain.num q) ∧ SlotRun.Selected domain bindings range q slot ∧
      value = records.state slot := by
  obtain ⟨binding, shape, base, ident, subscript⟩ := cache
  obtain ⟨values, q, read, checked, sub⟩ := target.index shape base subscript run
  obtain ⟨lo, hi, actual⟩ := bounds member ranged index pair checked
  obtain ⟨slot, array, selected, lookup, entry⟩ := aligned.cache member ranged full lo hi
  cases Option.some.inj ((slots.ident ident read).symm.trans lookup)
  exact ⟨q, slot, actual, selected, Option.some.inj (sub.symm.trans entry)⟩

omit aligned slots target

variable {terms : Terms A Ty S E} {x y : E} {hit : Matched E} {h : Head}

/-- Successful singleton and complete-range reads return the state of
the input selected by the source handle. -/
theorem state (sem : Laws terms a env domain src dst)
    (read : terms.accessSyntaxInst.termsTreeInst.head a x = .ok h) (kind : h.kind = .Call)
    (label : bytes h.name = spelling "state")
    (checked : StateReadSpec.StateRead terms.accessSyntaxInst a env x y hit)
    (children : Values.AccessChildren terms a (Preserves src dst) x y hit) :
    Preserves src dst x y := by
  obtain ⟨bindings, pre, records, aligned, handles, slots, bounds, source, target⟩ := sem
  intro result run
  cases checked with
  | singleton observed arity child resolved authored single stateRead _ =>
    cases Result.ok_injective (read.symm.trans observed)
    have found := resolves resolved
    rw [materialized aligned slots target (SlotRun.member found) single authored stateRead run]
    exact source ⟨h, read, kind, arity, label⟩ child (handles.singleton found single)
  | ranged observed arity child shape base subscript resolved ranged full index cache ident
      relative checked _ _ =>
    cases Result.ok_injective (read.symm.trans observed)
    have found := resolves resolved
    obtain ⟨q, slot, actual, selected, rfl⟩ :=
      cached aligned slots target bounds (SlotRun.member found) ranged full
        ⟨_, index, cache, named ident, relative⟩ checked children.1 run
    exact source ⟨h, read, kind, arity, label⟩ child
      (handles.indexed shape base subscript found ranged actual selected)

end StateRun
