import Validator

open Aeneas Aeneas.Std Validator

namespace Incoming

variable {A F C Entry Input Output Auth Route S E : Type*}
    (program : ast.Program A F C Entry Input Output Auth Route S E) (a : A)

/-- A field or parameter of the selected contract and entry, read
at an in-bounds declaration position. -/
def Declared (contract : C) (fn : F) (label : Slice U8) : Prop :=
  (∃ count, program.fields_len a contract = .ok count ∧
    ∃ i : Usize, i.val < count.val ∧ program.field a contract i = .ok (some label)) ∨
  (∃ count, program.params_len a fn = .ok count ∧
    ∃ i : Usize, ∃ ty, i.val < count.val ∧ program.param a fn i = .ok (some (label, ty)))

/-- The incoming prefix preserves every field and parameter reported by
the two declaration lists. Both counts and each lookup succeeded. -/
structure Checked (contract : C) (fn : F) (body : Slice S) (stop : Usize) : Prop where
  bounded : stop.val ≤ body.val.length
  fields : ∃ count, program.fields_len a contract = .ok count ∧
    ∀ i : Usize, i.val < count.val → ∃ label, program.field a contract i = .ok (some label) ∧
      check.prelude.unchanged program.SourceInst.SilInst a body stop label = .ok true
  params : ∃ count, program.params_len a fn = .ok count ∧
    ∀ i : Usize, i.val < count.val → ∃ label ty, program.param a fn i = .ok (some (label, ty)) ∧
      check.prelude.unchanged program.SourceInst.SilInst a body stop label = .ok true

def Sound : Prop :=
  ∀ {A F C Entry Input Output Auth Route S E : Type*}
    {program : ast.Program A F C Entry Input Output Auth Route S E} {a : A}
    {contract : C} {fn : F} {body : Slice S} {stop : Usize},
    check.prelude.incoming program a contract fn body stop = .ok true →
    Checked program a contract fn body stop

end Incoming
