import ParamRunSpec

open Aeneas Aeneas.Std Validator
open Validator.check.values (Local Scope)
open FrameRun (State Related)
open Statements (Bytes visibleLocals)
open LayoutRun (ids labels)

namespace ParamRun

private theorem index {count : Usize} {n : Nat} (h : n < count.val) :
    ∃ i : Usize, i.val = n := by
  have fits : n < 2 ^ UScalarTy.Usize.numBits := Nat.lt_trans h count.hBounds
  exact ⟨Usize.ofNatCore n fits, Usize.ofNatCore_val_eq fits⟩

private theorem column {K : Type} {keys : List K} {locals : List Local} {count : Usize}
    (pick : Local → K) (length : keys.length = count.val)
    (size : locals.length = count.val)
    (atIndex : ∀ i : Usize, i.val < count.val → ∃ decl,
      locals[i.val]? = some decl ∧ keys[i.val]? = some (pick decl)) :
    keys = locals.map pick := by
  apply List.ext_getElem?
  intro n
  rw [List.getElem?_map]
  by_cases inside : n < count.val
  · obtain ⟨i, rfl⟩ := index inside
    obtain ⟨decl, found, installed⟩ := atIndex i inside
    rw [found, installed]
    rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    rfl

variable {A B M F C Entry Input Output Auth Route S E Ty Id Err SourceEntry EntryModel Key V : Type}
variable {syntaxApi : check.functions.Syntax A F C Entry Input Output Auth Route S E}
variable {values : check.values.Values B F Ty S E}
variable {helpers : check.values.Helpers M S Id Err SourceEntry EntryModel Key}
variable {a : A} {v : B} {model : M} {key : Key} {target : F} {scope : Scope} {count : Usize}
variable {args : List V} {globals : Bytes → Option V} {l : State Usize V} {r : State Bytes V}
variable (checked : ValueGate.ParametersInScope syntaxApi values helpers a v model key target scope count)

include checked

private theorem visible : visibleLocals scope = scope.locals.val := by
  unfold visibleLocals
  rw [checked.active, List.take_of_length_le checked.size.le]

private theorem position (i : Usize) (inside : i.val < count.val) :
    ∃ decl ty, scope.locals.val[i.val]? = some decl ∧
      helpers.parameter model key i = .ok (some decl.source) ∧
      syntaxApi.astProgramInst.param a target i = .ok (some (decl.target.deref, ty)) := by
  obtain ⟨id, label, _, ty, _, _, decl, source, retained, _, _, _, _, found,
    resolved, spelling, _⟩ := checked.parameter i inside
  have same : decl.target.deref = label :=
    Slice.ext _ _ (by simpa [alloc.vec.Vec.deref] using spelling)
  exact ⟨decl, ty, found, resolved.symm ▸ source, same.symm ▸ retained⟩

/-- Uniqueness of the active source IDs follows from the resolver's
parameter reads, independently of collisions among retained spellings. -/
theorem active (distinct : Distinct helpers model key count) : BindingRun.Active scope := by
  constructor
  · rw [checked.active, checked.size]
  intro n m x y hn hm hx hy eq
  rw [checked.active] at hn hm
  obtain ⟨i, rfl⟩ := index hn
  obtain ⟨j, rfl⟩ := index hm
  obtain ⟨_, _, atI, lhs, _⟩ := position checked i hn
  obtain ⟨_, _, atJ, rhs, _⟩ := position checked j hm
  rw [hx] at atI
  rw [hy] at atJ
  cases atI
  cases atJ
  rw [eq] at lhs
  exact congrArg UScalar.val (distinct hn hm lhs rhs)

/-- Independent installations on the actual argument list give related
initial stacks and stores for the checked body. -/
theorem start (distinct : Distinct helpers model key count)
    (left : Source helpers model key count args globals l)
    (right : Target syntaxApi a target count args globals r) :
    Related scope l r := by
  constructor
  · unfold ids
    rw [visible checked]
    apply column _ left.length checked.size
    intro i inside
    obtain ⟨decl, _, found, read, _⟩ := position checked i inside
    obtain ⟨id, get, installed⟩ := left.parameter i inside
    rw [read] at get
    cases Option.some.inj (Result.ok_injective get)
    exact ⟨decl, found, installed⟩
  · unfold labels
    rw [visible checked]
    apply column _ right.length checked.size
    intro i inside
    obtain ⟨decl, _, found, _, read⟩ := position checked i inside
    obtain ⟨label, _, get, installed⟩ := right.parameter i inside
    rw [read] at get
    cases Option.some.inj (Result.ok_injective get)
    exact ⟨decl, found, installed⟩
  · rw [left.frame, right.frame]
    have size : args.length = scope.used.val := by rw [checked.active, left.arity]
    exact ⟨active checked distinct, size, size, fun _ _ => rfl, fun _ => rfl⟩

/-- Checked parameter coverage supplies all source binders once a Sil
call has provided the correct number of actual arguments. -/
theorem install (distinct : Distinct helpers model key count)
    (right : Target syntaxApi a target count args globals r) :
    ∃ l, Source helpers model key count args globals l ∧ Related scope l r := by
  let state : State Usize V := ⟨scope.locals.val.map (·.source), ⟨args, globals⟩⟩
  have left : Source helpers model key count args globals state := by
    refine ⟨right.arity, by simp [state, checked.size], ?_, rfl⟩
    intro i inside
    obtain ⟨decl, _, found, read, _⟩ := position checked i inside
    exact ⟨decl.source, read, by simp [state, found]⟩
  exact ⟨state, left, start checked distinct left right⟩

end ParamRun
