import BindSpec

open Aeneas Aeneas.Std Validator ReaderBind

namespace PackedField

variable {A S E : Type*} (sil : ast.Sil A S E) (a : A)

/-- Casts wrapping one storage field. An actor uses the byte encoding only
after the three distinguished scalar types have been ruled out. -/
def Encoding (field : check.helpers.StorageField) (e value : E) : Prop :=
  let typ := field.type_name.val
  match field.dimension with
  | .Dynamic => False
  | .Fixed => typ = opcode "byte" ∧ UnaryCall sil a e "byte[]" value
  | .Scalar =>
    if typ = opcode "int" then UnaryCall sil a e "__as_cast_byte[8]" value
    else if typ = opcode "temporal" then
      ∃ inner, UnaryCall sil a e "__as_cast_byte[8]" inner ∧ UnaryCall sil a inner "int" value
    else if typ = opcode "bool" then
      ∃ inner, UnaryCall sil a e "__as_cast_byte[1]" inner ∧ UnaryCall sil a inner "__as_cast_int" value
    else
      (field.actor_type = true ∨
        typ ∈ ["byte", "pubkey", "sig", "datasig", "cov_id", "p2sh"].map opcode) ∧
      UnaryCall sil a e "byte[]" value

/-- The first component is the parameter identifier. Each subsequent
component selects a field of the preceding expression, in order. -/
inductive Projection : List (List U8) → E → Prop where
  | root {e label} : sil.expr a e = .ok (.Ident label) → Projection [label.val] e
  | field {path source e label} :
      Projection path source → sil.expr a e = .ok (.Field source label) →
      Projection (path ++ [label.val]) e

end PackedField
