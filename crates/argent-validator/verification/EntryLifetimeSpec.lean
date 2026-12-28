import BindSliceSpec

open Aeneas Aeneas.Std Validator

namespace EntryLifetime

/-- The command reader counts one direct declaration for an initialized
p2sh_input let. It may classify the initializer as a binding call.
The binder's spelling and its counterpart are checked separately. -/
def One {B S E Ty : Type} (api : check.bind.Syntax B S E) (a : B)
    (d : Statements.View S E Ty) (source : List S) : Prop :=
  ∀ {s custom label ty init}, s ∈ source →
    api.custom_type a s = .ok (some custom) → custom.val = ReaderBind.opcode "p2sh_input" →
    api.astSilInst.stmt a s = .ok (.Let label ty (some init)) →
    ∃ cmd, d.command s = .ok cmd ∧ Lifetime.blockCount cmd = 1

end EntryLifetime
