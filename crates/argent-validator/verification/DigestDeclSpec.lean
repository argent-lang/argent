import HelperSpec
import InventorySpec

open Aeneas Aeneas.Std Validator

namespace DigestDeclSpec

def parameterName (bytes : Slice U8) : List U8 :=
  bytes.val ++ ("_value".toUTF8.data.toList.map fun b =>
    U8.ofNat b.toNat (Nat.le_of_lt_succ (UInt8.toNat_lt b)))

variable {A Func Contract Entry Input Output Auth Route S E D State : Type*}
variable (api : check.helpers.Syntax A Func Contract Entry Input Output Auth Route S E) (a : A)
variable (layout : check.helpers.DigestLayout D State) (d : D)

/-- The only parameter has the authored type of the state selected by the
helper name. The path for checking the single return expression starts
at that parameter. -/
structure Declaration (f : Func) (bytes : Slice U8) (state : State)
    (payload : E) (path : Slice (alloc.vec.Vec U8)) : Prop where
  named : api.astProgramInst.func_name a f = .ok bytes
  reserved : Inventory.DigestName bytes
  plain : HelperSpec.Plain api a f 1#usize
  result : api.return_type a f 0#usize = .ok (some .Bytes32)
  binding : layout.state_for_helper d bytes = .ok (some state)
  authored : ∃ ty, layout.authored_type d state = .ok (some ty) ∧
    api.custom_parameter_type a f 0#usize = .ok (some ty)
  parameter : ∃ label ty, api.astProgramInst.param a f 0#usize = .ok (some (label, ty)) ∧
    label.val = parameterName bytes
  code : ∃ body s args, api.astProgramInst.body a f = .ok body ∧ body.val = [s] ∧
    api.statement a s = .ok (.Return args) ∧ args.val = [payload]
  root : path.val.map alloc.vec.Vec.val = [parameterName bytes]

end DigestDeclSpec
