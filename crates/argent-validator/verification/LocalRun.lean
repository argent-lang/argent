import LocalRunSpec
import StateRun

open Aeneas Aeneas.Std Validator AccessSpec TermRun
open Validator.check.access (Environment Matched)
open Validator.check.values (Terms)

namespace LocalRun

variable {A Ty S E V : Type} {terms : Terms A Ty S E} {a : A} {env : Environment}
  {domain : Domain V} {src dst : Eval E V} {x y : E} {hit : Matched E}
  (sem : Laws terms a env domain src dst)

include sem

/-- The projection from declaration zero selects the resolved field
of the transaction's active input. -/
theorem activeField {h : check.terms.Head}
    (read : terms.accessSyntaxInst.termsTreeInst.head a x = .ok h) (kind : h.kind = .Ident)
    (active : ValuesSpec.ActiveField terms.accessSyntaxInst a env x y hit) :
    Preserves src dst x y := by
  obtain ⟨bindings, pre, records, aligned, slots, states, source, target, fields⟩ := sem
  obtain ⟨site, label, input, field, atSite, first, zero, selected, projected, _⟩ := active
  obtain ⟨origin, single⟩ := aligned.first zero
  have member := List.mem_iff_getElem?.mpr ⟨_, zero⟩
  have current := slots.singleton member single
  rw [origin] at current
  obtain ⟨row, found, same, _⟩ := selected
  have belongs := List.mem_iff_getElem?.mpr ⟨row, found⟩
  intro value run
  rw [StateRun.projection states target fields member single belongs projected run,
    StateRun.slotValue, ← current, same]
  exact source.field read kind atSite first

/-- The retained identifier denotes the count of precisely the input
or output range selected by the source handle. -/
theorem count (access : ValuesSpec.RangeCount terms.accessSyntaxInst a env x y hit) :
    Preserves src dst x y := by
  obtain ⟨bindings, pre, records, aligned, slots, _, source, target, _⟩ := sem
  intro value run
  cases access with
  | input read kind child resolved ranged ident _ =>
    have lookup := (slots.ranged (SlotRun.member resolved) ranged).2.2
    have actual := target.ident ident run
    simp [bytes, alloc.vec.Vec.deref, alloc.vec.Vec.val] at actual lookup
    rw [Option.some.inj (actual.symm.trans lookup)]
    exact source.input read kind child resolved ranged
  | output read kind child resolved ranged ident _ =>
    have result := source.output read kind child resolved ranged
    obtain ⟨_, _, _, _, row, _, _, _, _, found, _⟩ := resolved
    have lookup := aligned.output (List.mem_iff_getElem?.mpr ⟨row, found⟩) ranged
    rw [Option.some.inj ((target.ident ident run).symm.trans lookup)]
    exact result

end LocalRun
