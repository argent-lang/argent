import LiveCallSpec

open Aeneas Aeneas.Std Validator TermRun
open Selection (Build)
open LedgerProjection (Transaction)
open check.terms (Kind)
open check.values.dispatch (Method)

namespace NestedCall

/-- The successful evaluation either selected the call or returned the
short-circuit constant. The constant cases need no right operand result. -/
inductive RightOutcome (observed : Bool → Prop) : Kind → Bool → Bool → Prop where
  | shortAnd : RightOutcome observed .And false false
  | shortOr : RightOutcome observed .Or true true
  | reachedAnd {b} : observed b → RightOutcome observed .And true b
  | reachedOr {b} : observed b → RightOutcome observed .Or false b

/-- A dispatch call is the immediate right operand of a source conjunction
or disjunction. Compare the enclosing expression at one entry point and
retain the same transaction, value codec and evaluations for both operands. -/
def Sound : Prop :=
  ∀ {c : Build} {V : Type} {k : EntryPath.Cut c} {tx : Transaction} {wire : WireValue.Codec V}
    {active schema src dst contract helpers scope x y left right op method result},
    LiveCall.Context k tx wire active schema src dst contract helpers →
    check.values.term.equivalent c.values.TermsInst c.names k.bodyFacts.readers.values
      c.model k.bodyFacts.key scope x y = .ok true →
    (op = .And ∨ op = .Or) →
    LogicRun.Binary c.values.TermsInst k.bodyFacts.readers.values x op left right →
    DispatchSite.Root c.values.TermsInst c.names k.bodyFacts.readers.values c.model
      k.bodyFacts.key right method →
    EntryValue.Point c.values.TermsInst c.names k.bodyFacts.readers.values c.model k.bodyFacts.key
      scope wire.domain src dst x →
    dst y result →
    ∃ first out, result = wire.domain.flag out ∧ src left (wire.domain.flag first) ∧
      src x result ∧ RightOutcome
        (fun b => LiveCall.Observed k tx wire active schema src right method (wire.domain.flag b))
        op first out

end NestedCall
