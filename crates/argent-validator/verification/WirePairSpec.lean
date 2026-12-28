import WireReaderSpec
import WireServerSpec
import ReaderSpec

open Aeneas Aeneas.Std Validator
open check.codec (Method)

namespace WirePair

/-- The prelude sees the wire header, selector and total length.
The codec also knows the parameter and result schemas. -/
def header (method : Method) : check.bus.Method where
  method_id := method.method_id
  push_header := method.push_header
  statement_len := method.statement_len

/-- A frame is a fact about bytes. In particular, the rest of the input
script need not be empty. -/
structure Frame (method : Method) (script data : List U8) : Prop where
  length : data.length = method.statement_len.val
  first : ∃ rest, script = method.push_header.val ++ data ++ rest
  selected : Bus.selected data (Array.to_slice method.method_id)

/-- Both calls see one complete input script. The server sees its first
push as the bus. A source serve position determines the method used by
the prelude reader in this entry. -/
structure Served {A Func Contract Decl Input Output Auth Route S E M Id Err Entry EntryModel : Type}
    (api : ast.Program A Func Contract Decl Input Output Auth Route S E)
    (a : A) (target : Func) (dispatchApi : check.bus.Dispatch M Auth Id Err Entry EntryModel)
    (dispatch : M) (entry : EntryModel) (body : Slice Auth) (script bus : List U8)
    (position : Usize) (method : Method) : Prop where
  enabled : dispatchApi.ModelInst.has_bus dispatch = .ok true
  accepted : check.bus.check api dispatchApi a dispatch entry body target = .ok true
  runs : ReaderBus.Execution api a target script bus
  site : ReaderBus.Serves a api.SourceInst body position
  signature : dispatchApi.method_at dispatch entry position = .ok (some (header method))

/-- Given a common typed schema and value representation, both ends
must agree on every argument and on the return value. The proof obtains
the two offsets independently from the successful codec observations.
This claim requires a matching service on the selected input. -/
def Sound : Prop :=
  ∀ {A Func Contract Decl Input Output Auth Route S E M Id Err Entry EntryModel V : Type}
    (api : ast.Program A Func Contract Decl Input Output Auth Route S E)
    (a : A) (target : Func) (dispatchApi : check.bus.Dispatch M Auth Id Err Entry EntryModel)
    (dispatch : M) (entry : EntryModel) (body : Slice Auth) (script bus : List U8)
    (position : Usize) (method : Method) (c : WireValue.Codec V)
    {sent received : List V} {provided returned : V},
    Served api a target dispatchApi dispatch entry body script bus position method →
    WireReader.Observed c method script sent returned →
    WireServer.Observed c method bus received provided →
    received = sent ∧ returned = provided

end WirePair
