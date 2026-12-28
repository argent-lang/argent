import WireSpec
import TermRunSpec

open Aeneas Aeneas.Std Validator
open Validator.check.codec (Schema Method METHOD_ID_WIDTH)
open Wire (SchemaWidth SchemaWidths)

namespace WireValue

/-- Primitive value constructors and casts for the wire format. Only the
signed integer cast has a partial inverse premise. Boolean decoding is
specified at the two canonical bytes, leaving other inputs unconstrained. -/
structure Codec (V : Type) where
  domain : TermRun.Domain V
  byte : U8 → V
  record : List U8 → List (List U8 × V) → V
  cast : Int → Option (List U8)
  bin2Num : List U8 → Option Int
  integer : ∀ {n data}, cast n = some data → data.length = 8 → bin2Num data = some n
  bool : U8 → Bool
  zero : bool 0#u8 = false
  one : bool 1#u8 = true

variable {V : Type} (c : Codec V)

abbrev Fields := alloc.vec.Vec check.codec.Field

/-- Attach the declared field names in wire order. The sequence relations
below consume exactly one value per field. -/
def record (label : alloc.vec.Vec U8) (fields : Fields) (values : List V) : V :=
  c.record label.val ((fields.val.map fun f => f.name.val).zip values)

mutual
  /-- The sender concatenates canonical scalar encodings in declaration order.
  The byte and fixed byte array cases use their exact guarded widths. -/
  inductive Encode : Schema → V → List U8 → Prop where
    | bool (b : Bool) : Encode .Bool (c.domain.flag b) [if b then 1#u8 else 0#u8]
    | int : c.cast n = some data → data.length = 8 → Encode .Int (c.domain.num n) data
    | byte (b : U8) : Encode .Byte (c.byte b) [b]
    | fixed (size : Usize) (data : List U8) : data.length = size.val →
        Encode (.FixedBytes size) (c.domain.bytes data) data
    | structure (label : alloc.vec.Vec U8) (fields : Fields) :
        EncodeList (fields.val.map check.codec.Field.schema) values data →
        Encode (.Struct label fields) (record c label fields values) data

  inductive EncodeList : List Schema → List V → List U8 → Prop where
    | nil : EncodeList [] [] []
    | cons : Encode schema x first → EncodeList rest xs later →
        EncodeList (schema :: rest) (x :: xs) (first ++ later)
end

mutual
  /-- The receiver reads an exactly sized region, recursively splitting
  records by schema widths without consulting the sender's values. -/
  inductive Decode : Schema → List U8 → V → Prop where
    | bool (b : U8) : Decode .Bool [b] (c.domain.flag (c.bool b))
    | int : data.length = 8 → c.bin2Num data = some n → Decode .Int data (c.domain.num n)
    | byte (b : U8) : Decode .Byte [b] (c.byte b)
    | fixed (size : Usize) (data : List U8) : data.length = size.val →
        Decode (.FixedBytes size) data (c.domain.bytes data)
    | structure (label : alloc.vec.Vec U8) (fields : Fields) :
        DecodeList (fields.val.map check.codec.Field.schema) data values →
        Decode (.Struct label fields) data (record c label fields values)

  inductive DecodeList : List Schema → List U8 → List V → Prop where
    | nil : DecodeList [] [] []
    | cons : SchemaWidth schema n → Decode schema (data.take n) x →
        DecodeList rest (data.drop n) xs → DecodeList (schema :: rest) data (x :: xs)
end

/-- Both directions of a single dispatch. The reader supplies the arguments
and decodes the result at its header-adjusted offset. The server decodes the
bus after the method ID and supplies its answer. -/
structure Exchange (method : Method) (resultAt : Usize)
    (script bus arguments answer : List U8) (sent received : List V) (provided returned : V) : Prop where
  send : EncodeList c method.params.val sent arguments
  receive : DecodeList c method.params.val (bus.slice METHOD_ID_WIDTH.val resultAt.val) received
  reply : Encode c method.result provided answer
  read : Decode c method.result (script.slice (method.push_header.val.length + resultAt.val)
    (method.push_header.val.length + method.statement_len.val)) returned

def Sound : Prop :=
  ∀ {V : Type} {c : Codec V} {method : Method} {resultAt : Usize}
    {script bus arguments answer : List U8} {sent received : List V} {provided returned : V},
    Wire.PayloadBoundary method resultAt →
    Wire.FrameObservations method resultAt script bus arguments answer →
    Exchange c method resultAt script bus arguments answer sent received provided returned →
    Wire.FrameAgreement method resultAt script bus arguments answer ∧
      received = sent ∧ returned = provided

end WireValue
