import ServedTraceSpec
import ReplySpec

open Aeneas Aeneas.Std Validator
open Selection (Build)
open DelegatePair (Input)
open LedgerProjection (Transaction)

namespace MatchedReply

/-- Use the transaction's absolute input order. Both ends interpret the
same values. Their local names for record types can still differ. -/
def world {V : Type} (tx : Transaction) (wire : WireValue.Codec V) (active : Nat)
    (schema : check.values.dispatch.Method → check.codec.Method) : DispatchLink.World V :=
  ⟨wire, active, tx.sigScripts, schema⟩

/-- A matching source service on this input ran on the caller's values
and produced the result the caller actually read. External scripts need
not have a matched entry or even an Argent source. -/
def Answers {b : Build} (tx : Transaction) (e : Input b) (i : Nat) (caller : check.codec.Method)
    (args : List e.d.V) (result : e.d.V) : Prop :=
  ∀ {h p seen runs coin entries resolved k} {position : Usize} {node stmts answer service},
    CheckedSpend.Matched h p seen tx runs i coin e entries resolved k →
    k.xs.val[position.val]? = some node →
    b.source.authored k.bodyFacts.readers.source node = .ok (.Serve stmts answer) →
    b.source.serve k.bodyFacts.readers.source position node = .ok (some service) →
    ReaderBus.Serves b.reader b.api.SourceInst k.xs position →
    WireAlias.Compatible e.d.effects.wire service.method caller →
    ServedTrace.Ran h p tx i e k position service stmts answer args result

def Sound : Prop :=
  ∀ {b : Build} {tx : Transaction} {e : Input b} {active i}
    {schema : check.values.dispatch.Method → check.codec.Method} {method mode receiver args result},
    InputSelect.Selected e.d.effects.wire active (DispatchLink.target mode) receiver i →
    DispatchLink.service (world tx e.d.effects.wire active schema) method mode receiver args result →
    Answers tx e i (schema method) args result

end MatchedReply
