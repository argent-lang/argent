import CheckedTransactionSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)
open DelegatePair (Input)
open LedgerProjection (Transaction spentAt)

namespace DynamicExit

variable {b : Build}

/-- Look up the invoked name on its own source actor. This predicate
does not inspect the outputs, their count, or the next trust root. -/
def Declares (target : Invoked.Target b) : Prop :=
  ∃ entries decl label handle,
    b.dispatch.ModelInst.entries b.model target.owner = .ok (.Ok entries) ∧
    decl ∈ entries.val ∧ b.api.func_name b.reader target.fn = .ok label ∧
    b.api.SourceInst.entry_name b.reader decl = .ok label ∧
    b.api.SourceInst.kind b.reader decl = .ok .Leader ∧
    b.api.SourceInst.emits b.reader decl = .ok (.Dynamic handle)

/-- Only tracked spends count. Extra entries in the run table cannot
truncate the checked history. -/
def Called (tx : Transaction) (runs : Nat → Option (Input b)) : Prop :=
  ∃ i coin e, spentAt tx i = some coin ∧ runs i = some e ∧ Declares e.t

/-- The declared stopping point agrees with an actual matched handoff.
A one-output typed transfer can never stop the induction by count alone. -/
def Sound : Prop :=
  ∀ {b : Build} {h p seen tx} {runs : Nat → Option (Input b)},
    SelectedEntries.SourceNamesUnique b →
    (∀ {i coin e}, spentAt tx i = some coin → runs i = some e → Invoked.Selected e.t) →
    CheckedSpend.All h p seen tx runs →
    (Called tx runs ↔ CheckedTransaction.Boundary h p seen tx runs)

end DynamicExit
