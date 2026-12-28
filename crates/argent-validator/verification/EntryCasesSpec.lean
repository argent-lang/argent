import BindSpec
import StatementsSpec

open Aeneas Aeneas.Std Validator

namespace EntryCases

/-- The source marker consumes no retained statement. Its argument count
does not enter the marker test. -/
def Marker {S E Ty : Type} (d : Statements.View S E Ty) (s : S) : Prop :=
  ∃ label count, d.command s = .ok (.Call label count) ∧
    label.val = ReaderBind.opcode "unrestricted"

/-- The source custom type selects the input binding expansion. -/
def Binding {B S E : Type} (bindings : check.bind.Syntax B S E) (a : B) (s : S) : Prop :=
  ∃ ty, bindings.custom_type a s = .ok (some ty) ∧ ty.val = ReaderBind.opcode "p2sh_input"

end EntryCases
