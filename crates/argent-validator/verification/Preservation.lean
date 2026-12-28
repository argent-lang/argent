import PreservationSpec
import Statements
import Values

open Aeneas Aeneas.Std Validator

namespace Preservation

/-- Instantiate both premises of the statement proof with proofs about the
actual extracted comparators, including recursive access checks. -/
theorem sound {A V M F C Entry Input Output Auth Route VF Ty S E Key : Type}
    (syntaxApi : check.functions.Syntax A F C Entry Input Output Auth Route S E)
    (api : check.values.Values V VF Ty S E) (names : check.values.Names M Key)
    (a : A) (v : V) (model : M) (key : Key) :
    Checked syntaxApi api names a v model key := by
  have terms : Statements.TermSound api names v model key (Term api names v model key) :=
    fun scope _ _ h => Values.soundWithAccess api.TermsInst names v model key scope h
  have types : Statements.TypeSound api names v model key (Declared api names v model key) :=
    fun _ _ _ h => Values.typeSound h
  exact ⟨terms, types,
    Statements.headSound syntaxApi api names a v model key _ _ terms types,
    Statements.statementSound syntaxApi api names a v model key _ _ terms types,
    Statements.sound syntaxApi api names a v model key _ _ terms types⟩

end Preservation
