import SlotRunSpec

open Aeneas Aeneas.Std Validator TermRun AccessSpec
open Validator.check.access (Environment Input InputRange Matched)
open Validator.check.terms (Tree)

namespace SlotRun

variable {A Ty S E V : Type} {tree : Tree A Ty S E} {a : A} {env : Environment}
  {domain : Domain V} {bindings : Bindings V} {pre : Prelude V} {src dst : Eval E V}

theorem member {api : check.access.Syntax A Ty S E} {handle : E} {input : Input}
    (resolved : Resolves api a env handle input) : input ∈ env.inputs.val := by
  obtain ⟨_, _, _, _, _, _, _, found⟩ := resolved
  exact List.mem_of_getElem? found

/-- A singleton uses either the active input or the prelude's index binding. -/
theorem singleton {input : Input} {e : E} {value : V}
    (aligned : Aligned env domain bindings pre) (target : Target tree a domain pre dst)
    (decl : input ∈ env.inputs.val) (single : input.range = none)
    (index : ValuesSpec.InputIndex tree a input e) (run : dst e value) :
    value = domain.num (bindings.single input) := by
  have bound := aligned.singleton decl single
  unfold ValuesSpec.InputIndex at index
  cases origin : input.origin <;> simp only [origin] at index bound
  case Active => rw [target.active index run, bound]
  case External => exact Option.some.inj ((target.ident index run).symm.trans bound)

/-- Remove the optional literal offset from a successful integer evaluation. -/
theorem offset {ordinal relative : E} {start k : Int} (target : Target tree a domain pre dst)
    (shape : Offset tree a ordinal relative start) (run : dst ordinal (domain.num k)) :
    ∃ q, dst relative (domain.num q) ∧ k = start + q := by
  unfold Offset at shape
  split at shape
  · rename_i zero
    subst ordinal
    exact ⟨k, run, by rw [zero, Int.zero_add]⟩
  · obtain ⟨base, add, left, literal, right⟩ := shape
    obtain ⟨l, q, first, second, total⟩ := target.add add left right run
    exact ⟨q, second, by rw [total, target.literal literal first]⟩

/-- Recover the actual transaction slot and the bounded source subscript
from the two arguments of the covenant input lookup. -/
theorem rangedSlot {input : Input} {range : InputRange} {index e : E} {hit : Matched E} {value : V}
    (aligned : Aligned env domain bindings pre) (target : Target tree a domain pre dst)
    (bounds : Bounds tree a env domain src dst bindings)
    (decl : input ∈ env.inputs.val) (ranged : input.range = some range)
    (checked : RangedSlot tree a range index e hit)
    (pair : ∀ x y, hit.pair = some (x, y) → Preserves src dst x y) (run : dst e value) :
    ∃ q slot, src index (domain.num q) ∧ Selected domain bindings range q slot ∧ value = domain.num slot := by
  obtain ⟨cov, ordinal, relative, call, left, named, right, shape, guarded, _, _⟩ := checked
  obtain ⟨id, slots, i, slot, covenant, location, inputs, atI, result⟩ := target.input call left right run
  obtain ⟨start, bound, _⟩ := aligned.ranged decl ranged
  obtain rfl := Option.some.inj ((target.ident named covenant).symm.trans bound)
  obtain ⟨q, argument, position⟩ := offset target shape location
  obtain ⟨lo, hi, indexValue⟩ := bounds decl ranged guarded pair argument
  refine ⟨q, slot, indexValue, ⟨lo, hi, slots, inputs, ?_⟩, result⟩
  rw [List.getElem?_drop, List.getElem?_drop]
  have ordinalEq : (if range.current then 1 else 0) + (range.position.start.val.toNat + q.toNat) = i := by
    unfold firstSlot at position
    cases current : range.current <;> simp [current] at position ⊢ <;> omega
  rw [ordinalEq, atI]

/-- In both receiver forms the source handle denotes the transaction
input selected by the retained expression. -/
theorem consumed {terms : check.values.Terms A Ty S E} {x y : E} {hit : Matched E}
    (sem : Laws terms a env domain src dst)
    (access : ValuesSpec.ConsumedAccess terms.accessSyntaxInst a env x y hit)
    (children : Values.AccessChildren terms a (Preserves src dst) x y hit) :
    Preserves src dst x y := by
  obtain ⟨bindings, pre, aligned, source, target, bounds⟩ := sem
  intro value run
  cases access with
  | singleton resolved single index _ =>
    rw [singleton aligned target (member resolved) single index run]
    exact source.singleton resolved single
  | ranged checked =>
    obtain ⟨handle, index, input, range, shape, left, right, resolved, ranged, slot⟩ := checked
    obtain ⟨q, actual, read, selected, rfl⟩ :=
      rangedSlot aligned target bounds (member resolved) ranged slot children.1 run
    exact source.indexed shape left right resolved ranged read selected

end SlotRun
