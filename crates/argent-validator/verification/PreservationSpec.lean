import ValuesSpec
import StatementsSpec

open Aeneas Aeneas.Std Validator

namespace Preservation

variable {A V M F C Entry Input Output Auth Route VF Ty S E Key : Type}
    (syntaxApi : check.functions.Syntax A F C Entry Input Output Auth Route S E)
    (api : check.values.Values V VF Ty S E) (names : check.values.Names M Key)
    (a : A) (v : V) (model : M) (key : Key)

/-- Expression fidelity includes the concrete lowering rules for accesses. -/
def Term (scope : check.values.Scope) (source target : E) : Prop :=
  Values.Fidelity api.TermsInst names v model key scope
    (ValuesSpec.Access api.TermsInst.accessSyntaxInst v) source target

/-- The declaration site determines which type lowering is permitted. -/
def Declared (source : Ty) (site : check.values.Site) (target : Ty) : Prop :=
  Values.TypeFidelity api.TermsInst names v model key site source target

/-- Use the same names and lexical context for statements and their operands. -/
abbrev view :=
  Statements.view (syntaxApi.command a) api names v model key
    (Term api names v model key) (Declared api names v model key)

local notation "d" => view syntaxApi api names a v model key

/-- Each successful comparison implies a structural relation on the two trees.
The head check leaves child blocks to the enclosing traversal. -/
structure Checked : Prop where
  term : ∀ scope l r,
    check.values.term.equivalent api.TermsInst names v model key scope l r = .ok true →
    Term api names v model key scope l r
  declared : ∀ l site r,
    check.values.types.equivalent api.TermsInst names v model key l site r = .ok true →
    Declared api names v model key l site r
  head : ∀ {l r : S} {before after},
    check.values.statements.statement_head syntaxApi api names a v model key before l r =
      .ok (true, after) →
    ∃ x y, syntaxApi.command a l = .ok x ∧ syntaxApi.command a r = .ok y ∧
      Statements.Head d l r x y before after
  statement : ∀ {before after} {l r : S},
    check.values.statements.statement syntaxApi api names a v model key before l r =
      .ok (true, after) →
    Statements.Walk d (.statement l r) before after
  block : ∀ {before after} {l r : Slice S},
    check.values.statements.block syntaxApi api names a v model key before l r =
      .ok (true, after) →
    Statements.Walk d (.block l.val r.val) before after

end Preservation
