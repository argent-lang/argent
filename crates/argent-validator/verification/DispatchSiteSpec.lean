import EntryValueSpec

open Aeneas Aeneas.Std Validator TermRun
open check.values (Names Scope Terms)
open check.values.dispatch (Method)

namespace DispatchSite

/-- A resolved call at the root of the compared expression. The three
reserved spellings select dedicated builtins before method dispatch. -/
def Root {A Ty S E M K : Type} (terms : Terms A Ty S E) (names : Names M K)
    (a : A) (model : M) (key : K) (x : E) (method : Method) : Prop :=
  ∃ h site, Values.head terms a x = .ok h ∧ h.kind = .Call ∧
    terms.term_site a x = .ok site ∧ names.method model key site = .ok (some method) ∧
    h.name ≠ check.values.term.CO_SPENT ∧
    AccessSpec.bytes h.name ≠ AccessSpec.spelling "state" ∧
    AccessSpec.bytes h.name ≠ AccessSpec.spelling "digest"

/-- The actual term comparison supplies the receiver, argument comparisons
and consumed-input checks. Retain the service relation when descending
into the operands, including nested calls. -/
def Sound : Prop :=
  ∀ {A Ty S E M K V : Type} {terms : Terms A Ty S E} {names : Names M K}
    {a : A} {model : M} {key : K} {scope : Scope} {domain : Domain V}
    {src dst : Eval E V} {service : DispatchRun.Service V} {x y method result},
    check.values.term.equivalent terms names a model key scope x y = .ok true →
    Root terms names a model key x method →
    EntryValue.Point terms names a model key scope domain src dst x →
    DispatchRun.Source terms names a model key domain src service →
    DispatchRun.Target terms names a model key domain dst service →
    dst y result →
    src x result ∧ ∃ m receiver args,
      DispatchRun.Request terms names a model key domain src x method m receiver args ∧
      service method m receiver args result

end DispatchSite
