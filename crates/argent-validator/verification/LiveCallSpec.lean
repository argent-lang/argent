import DispatchSiteSpec
import MatchedReplySpec

open Aeneas Aeneas.Std Validator TermRun
open Selection (Build)
open DelegatePair (Input)
open LedgerProjection (Transaction)
open check.values.dispatch (Method)

namespace LiveCall

/-- State the caller's result before choosing a server program. A server
can interpret this request when its representation of values and codec
match. The equality transports values between two typed input records. -/
def Explains {V : Type} (tx : Transaction) (wire : WireValue.Codec V) (i : Nat)
    (method : check.codec.Method) (args : List V) (result : V) : Prop :=
  ∀ {b : Build} (e : Input b) (same : V = e.d.V),
    (same ▸ wire : WireValue.Codec e.d.V) = e.d.effects.wire →
    MatchedReply.Answers tx e i method (same ▸ args) (same ▸ result)

variable {c : Build} {V : Type} (k : EntryPath.Cut c) (tx : Transaction) (wire : WireValue.Codec V)
    (active : Nat) (schema : Method → check.codec.Method)
    (src dst : Eval c.Expr V)

/-- Local laws at the caller's program point. Method lookup and generated
readers use this entry's adapters. The helper check for the enclosing
contract is a separate compiler check. -/
structure Context (contract : c.CodecContract) (helpers : Slice check.codec.Helper) : Prop where
  checked : check.codec.check c.codec k.bodyFacts.readers.codec contract helpers = .ok true
  catalog : DispatchLink.Catalog helpers c.names c.model k.bodyFacts.key
    (MatchedReply.world tx wire active schema)
  source : DispatchRun.Source c.values.TermsInst c.names k.bodyFacts.readers.values c.model
    k.bodyFacts.key wire.domain src
    (DispatchLink.service (MatchedReply.world tx wire active schema))
  target : DispatchLink.Target c.codec k.bodyFacts.readers.codec contract c.values.TermsInst c.names
    k.bodyFacts.readers.values c.model k.bodyFacts.key (MatchedReply.world tx wire active schema) dst

/-- The selected input and read are unconditional. If that input runs a
matching Argent service, its actual source replay explains this result. -/
def Observed (x : c.Expr) (method : Method) (result : V) : Prop :=
  src x result ∧ ∃ mode receiver args j script,
    DispatchRun.Request c.values.TermsInst c.names k.bodyFacts.readers.values c.model
      k.bodyFacts.key wire.domain src x method mode receiver args ∧
    InputSelect.Selected wire active (DispatchLink.target mode) receiver j ∧
    tx.sigScripts[j]? = some script ∧
    WireReader.Observed wire (schema method) script args result ∧
    Explains tx wire j (schema method) args result

/-- A root call in a checked entry term. The caller and server can come
from different builds. They must use one transaction and value codec. -/
def Sound : Prop :=
  ∀ {c : Build} {V : Type} {k : EntryPath.Cut c} {tx : Transaction} {wire : WireValue.Codec V}
    {active schema src dst contract helpers scope x y method result},
    Context k tx wire active schema src dst contract helpers →
    check.values.term.equivalent c.values.TermsInst c.names k.bodyFacts.readers.values
      c.model k.bodyFacts.key scope x y = .ok true →
    DispatchSite.Root c.values.TermsInst c.names k.bodyFacts.readers.values c.model
      k.bodyFacts.key x method →
    EntryValue.Point c.values.TermsInst c.names k.bodyFacts.readers.values c.model k.bodyFacts.key
      scope wire.domain src dst x →
    dst y result →
    Observed k tx wire active schema src x method result

end LiveCall
