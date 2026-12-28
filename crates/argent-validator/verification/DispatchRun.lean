import DispatchRunSpec

open Aeneas Aeneas.Std Validator TermRun
open Validator.check.values (Terms Names Site)
open Validator.check.values.dispatch (Method Receiver)

namespace DispatchRun

variable {A Ty S E M Key V : Type} {terms : Terms A Ty S E} {names : Names M Key}
  {a : A} {model : M} {key : Key} {domain : Domain V} {src dst : Eval E V}
  {R consumed : E → E → Prop} {service : Service V}

/-- The child evaluated at a position is the same child the checker read. -/
private theorem uniqueOperand {e x y : E} {i : Usize}
    (left : Values.Operand terms a e i x) (right : Values.Operand terms a e i y) : x = y := by
  obtain ⟨_, first⟩ := left
  obtain ⟨_, second⟩ := right
  exact congrArg Prod.snd (Option.some.inj (Result.ok_injective (first.symm.trans second)))

private theorem argument {x y : E} {width : Option Usize} {value : V}
    (rules : Target terms names a model key domain dst service) (ih : Children src dst R)
    (checked : Values.Arg terms a R x y width) (run : dst y value) :
    Argument terms a domain src x width value := by
  rcases checked with ⟨ordinary, pair⟩ | ⟨h, n, rfl, read, string, size, literal⟩
  · exact .ordinary ordinary (ih x y pair value run)
  · rw [rules.literal literal run]
    exact .literal read string size

/-- Successful evaluation of the chosen reader yields a source invocation
with the same transaction receiver, ordered arguments and reply. A consumed
handle uses its independently established input slot. -/
theorem request {source target : E} {h : check.terms.Head} {site : Site} {method : Method}
    (rules : Target terms names a model key domain dst service)
    (ih : Children src dst R) (handles : Children src dst consumed)
    (read : Values.head terms a source = .ok h) (call : h.kind = .Call)
    (located : terms.term_site a source = .ok site)
    (resolved : names.method model key site = .ok (some method))
    (checked : Values.Dispatch terms names a model key R consumed source target method)
    {result} (run : dst target result) :
    ∃ m actual args, Request terms names a model key domain src source method m actual args ∧
      service method m actual args result := by
  obtain ⟨l, r, first, second, kind, same, arity, recv, checkedArgs⟩ := checked
  obtain rfl := Result.ok_injective (first.symm.trans read)
  obtain ⟨other, x, y, receiver, again, left, right, classification, selected⟩ := recv
  obtain rfl := Result.ok_injective (again.symm.trans second)
  have pair : other.name = reader method (mode receiver) ∧ Preserves src dst x y := by
    cases receiver with
    | Covenant => exact ⟨selected.1, ih x y selected.2⟩
    | BoundInput => exact ⟨selected.1, ih x y selected.2⟩
    | Consumed => exact ⟨selected.1, handles x y selected.2⟩
  obtain ⟨actual, args, evaluated, slot, size, ordered, reply⟩ :=
    rules.call ⟨site, resolved⟩ second kind pair.1 arity right run
  refine ⟨_, actual, args, ⟨_, _, _, _, read, call, located, resolved, by rw [same, arity],
    left, classification, rfl, pair.2 actual evaluated, slot, size, ?_⟩, reply⟩
  intro i positive bound
  obtain ⟨arg, retained, width, srcAt, dstAt, widthAt, checkedArg⟩ :=
    checkedArgs i positive (by omega)
  obtain ⟨operand, value, operandAt, valueAt, doneArg⟩ := ordered i positive bound
  obtain rfl := uniqueOperand dstAt operandAt
  exact ⟨arg, value, srcAt, valueAt, width, widthAt, argument rules ih checkedArg doneArg⟩

theorem dispatch {source target : E} {h : check.terms.Head} {site : Site} {method : Method}
    (sem : Laws terms names a model key domain src dst)
    (ih : Children src dst R) (handles : Children src dst consumed)
    (read : Values.head terms a source = .ok h) (call : h.kind = .Call)
    (located : terms.term_site a source = .ok site)
    (resolved : names.method model key site = .ok (some method))
    (checked : Values.Dispatch terms names a model key R consumed source target method) :
    Preserves src dst source target := by
  obtain ⟨service, introCall, rules⟩ := sem
  intro result run
  obtain ⟨_, _, _, sent, reply⟩ := request rules ih handles read call located resolved checked run
  exact introCall sent reply

end DispatchRun
