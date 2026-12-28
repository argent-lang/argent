import ValuesSpec

open Aeneas Aeneas.Std Validator

namespace TermRun

/-! For one transaction and one program point, evaluate a source value in
its Sil representation. Only successful executions have a result. The
direction is important: rejection of a legal transaction is a separate issue. -/

abbrev Eval (E V : Type) := E → V → Prop

def Preserves (src dst : Eval E V) (left right : E) : Prop :=
  ∀ value, dst right value → src left value

def Children (src dst : Eval E V) (R : E → E → Prop) : Prop :=
  ∀ x y, R x y → Preserves src dst x y

/-- A common value domain for the transaction. The three constructors
represent Sil values. An unrecognized covenant identifier has no input
list. A recognized covenant may have no inputs in this transaction. -/
structure Domain (V : Type) where
  flag : Bool → V
  num : Int → V
  bytes : List U8 → V
  inputs : V → Option (List Nat)
  flag_inj : Function.Injective flag
  num_inj : Function.Injective num

end TermRun
