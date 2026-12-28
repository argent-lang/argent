import WireServerSpec

open Aeneas Aeneas.Std Validator
open Validator.check.codec (Method Schema Field)
open WireValue (Codec Fields)

namespace WireAlias

variable {V : Type} (c : Codec V)

mutual
  /-- Struct names may vary between actors. The fields retain their names,
  positions and wire schemas, and the value codec identifies both records. -/
  inductive Aligned : Schema → Schema → Prop where
    | same (schema : Schema) : Aligned schema schema
    | record {left right : alloc.vec.Vec U8} {lhs rhs : Fields} :
        (lhs.val.map fun f => f.name.val) = (rhs.val.map fun f => f.name.val) →
        (∀ values, c.record left.val ((lhs.val.map fun f => f.name.val).zip values) =
          c.record right.val ((lhs.val.map fun f => f.name.val).zip values)) →
        AlignedList (lhs.val.map Field.schema) (rhs.val.map Field.schema) →
        Aligned (.Struct left lhs) (.Struct right rhs)

  inductive AlignedList : List Schema → List Schema → Prop where
    | nil : AlignedList [] []
    | cons : Aligned head other → AlignedList tail rest → AlignedList (head :: tail) (other :: rest)
end

/-- Both sides use the same bytes and values for a dispatch, even when
the compiler uses different names for the corresponding record types. -/
structure Compatible (server caller : Method) : Prop where
  methodId : server.method_id.val = caller.method_id.val
  pushHeader : server.push_header.val = caller.push_header.val
  statementLen : server.statement_len = caller.statement_len
  params : AlignedList c server.params.val caller.params.val
  result : Aligned c server.result caller.result

end WireAlias
