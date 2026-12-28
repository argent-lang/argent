import IdentityShellSpec

open Aeneas Aeneas.Std Validator
open Validator.check
open Lineage (Bytes)
open IdentityShell (Row)

namespace StorageCodec

def push (payload : Bytes) : Bytes := PhysicalSpan.pushHeader payload.length ++ payload

/-- The primitive encoder supplies one explicit data push per source
field, in declaration order. Its law mentions no physical layout,
generated names, decoder or route. -/
def Encodes {V : Type} (codec : RouteCoin.Codec V) (src : shell.Source) (source : V → Prop) : Prop :=
  ∀ value, source value → ∀ bytes, codec.encode value bytes →
    ∃ payloads : List Bytes,
      payloads.map List.length = src.fields.val.map (fun f => f.packed_len.val) ∧
      (∀ payload ∈ payloads, (push payload).length ≤ 1_000_000) ∧
      bytes = payloads.flatMap push

/-- A source-side encoding law suffices for the physical operand of an
identity route. In particular the encoder need not establish that the
contract constructor, storage and source widths coincide. -/
def Sound : Prop :=
  ∀ {V : Type} {codec : RouteCoin.Codec V} {r : Row}
    {facts : transition.Materialized} {source : V → Prop},
    IdentityShell.Accepted r → IdentityShell.Projection r facts →
    TransitionsSpec.IdentityLayout facts → Encodes codec r.source source →
    InlineCoin.Storage codec r.physical.val facts source

end StorageCodec
