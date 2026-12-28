import ExitKindSpec
import ReaderProof

open Aeneas Aeneas.Std Validator
open LedgerProjection (positions)

namespace ExitKind

theorem sound : Sound := by
  intro b k resolved tx i permit
  rcases permit.1 with ⟨delegate, zero⟩ | ⟨leader, source, checked, allowed⟩
  · exact .delegate delegate (List.length_eq_zero_iff.mp zero)
  unfold check.outputs.declared at checked
  obtain ⟨mode, read, result⟩ := ReaderProof.bindOk checked
  cases mode with
  | None =>
    cases Option.some.inj (Result.ok_injective result)
    change ((positions i tx.outputs).length : Int) = 0 at allowed
    exact .none leader read (List.length_eq_zero_iff.mp (by omega))
  | Dynamic handle =>
    cases Option.some.inj (Result.ok_injective result)
    change ((positions i tx.outputs).length : Int) = 1 at allowed
    obtain ⟨q, eq⟩ := List.length_eq_one_iff.mp (show (positions i tx.outputs).length = 1 by omega)
    exact .handoff leader read eq
  | Outputs handles => exact .typed leader read

end ExitKind
