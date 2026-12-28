import BindRunSpec
import ControlContextSpec

open Aeneas Aeneas.Std Validator Statements ControlRun

namespace BindSlice

/-- The statement reader and the generic operand and binder readers
are projections of the same syntax tree. -/
structure Readers {A S E Ty : Type} (api : ast.Sil A S E) (a : A) (d : View S E Ty) : Prop where
  declaration : ∀ {s label e}, api.stmt a s = .ok (.Let label .Int (some e)) →
    d.command s = .ok (.Let true) ∧ d.operand s 0#usize = .ok (some e) ∧
    ∃ binder, d.binder s 0#usize = .ok (some binder) ∧ binder.name = label
  guard : ∀ {s e}, api.stmt a s = .ok (.Require e) →
    d.command s = .ok .Require ∧ d.operand s 0#usize = .ok (some e)

end BindSlice
