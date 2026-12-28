import WireValueSpec

open Aeneas Aeneas.Std Validator
open Validator.check.codec (Schema Method FRAME)
open WireValue (Codec Decode DecodeList)
open TermRun (Eval)

namespace WireDecode

variable {A Field F C Entry Input Output Auth Route S E V : Type}
    (api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E) (a : A)

/-- Read the actual record constructor children, in syntax order. -/
inductive Members (eval : Eval E V) : List Field → List (List U8 × V) → Prop where
  | nil : Members eval [] []
  | cons : api.field_value a node = .ok (label, expr) → eval expr v →
      Members eval rest tail → Members eval (node :: rest) ((label.val, v) :: tail)

/-- Inversion rules for successful primitive evaluations on a named byte
buffer. A cast evaluates its own operand. The constructor rule observes
the actual labels and values without any schema information. -/
structure Laws (c : Codec V) (buffer : Slice U8) (data : List U8) (eval : Eval E V) : Prop where
  index : ∀ {e i v}, Wire.IndexedByte api a e buffer i → eval e v →
    ∃ b, data[i.val]? = some b ∧ v = c.byte b
  slice : ∀ {e i j v}, Wire.ByteSlice (Wire.sil api) a e buffer i j → eval e v →
    j.val ≤ data.length ∧ v = c.domain.bytes (data.slice i.val j.val)
  boolean : ∀ {e x v}, ast.unary (Wire.sil api) a e
      (Array.to_slice (Array.make 4#usize [98#u8, 111#u8, 111#u8, 108#u8])) = .ok (some x) →
    eval e v → ∃ u, eval x u ∧ ∀ b, u = c.byte b → v = c.domain.flag (c.bool b)
  integer : ∀ {e x v}, ast.unary (Wire.sil api) a e (Array.to_slice (Array.make 9#usize
      [79#u8, 112#u8, 66#u8, 105#u8, 110#u8, 50#u8, 78#u8, 117#u8, 109#u8])) = .ok (some x) →
    eval e v → ∃ u, eval x u ∧ ∀ bytes, u = c.domain.bytes bytes →
      ∃ n, c.bin2Num bytes = some n ∧ v = c.domain.num n
  fixed : ∀ {size cast e x v}, check.codec.decimal_name
      (Array.to_slice (Array.make 5#usize [98#u8, 121#u8, 116#u8, 101#u8, 91#u8]))
      size (Array.to_slice (Array.make 1#usize [93#u8])) = .ok cast →
    ast.unary (Wire.sil api) a e cast.deref = .ok (some x) →
    eval e v → ∃ u, eval x u ∧ ∀ bytes, u = c.domain.bytes bytes →
      bytes.length = size.val → v = c.domain.bytes bytes
  record : ∀ {e label fields v}, api.structure a e = .ok (some (label, fields)) →
    eval e v → ∃ members, Members api a eval fields.val members ∧ v = c.record label.val members

variable {Store : Type} (eval : Store → Eval E V) (put : Store → Slice U8 → V → Store)

/-- Execute a prefix of local initializations. Each capture records the
binder and value actually installed before continuing in the new store. -/
inductive Locals : Nat → List S → Store → List (Slice U8 × V) → Store → Prop where
  | nil : Locals 0 stmts st [] st
  | cons : api.«local» a stmt = .ok (some (label, kind, 0#usize, expr)) →
      eval st expr v → Locals n rest (put st label v) tail out →
      Locals (n + 1) (stmt :: rest) st ((label, v) :: tail) out

/-- The same bus remains available after an unrelated binder is installed. -/
structure Prelude (c : Codec V) (bus : Slice U8) (data : List U8) (ready : Store → Prop) : Prop where
  laws : ∀ st, ready st → Laws api a c bus data (eval st)
  keep : ∀ st label v, ready st → label ≠ bus → ready (put st label v)

structure Sound : Prop where
  value {A Field F C Entry Input Output Auth Route S E V : Type}
      {api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E} {a : A}
      {c : Codec V} {buffer : Slice U8} {data : List U8} {eval : Eval E V}
      {e : E} {schema : Schema} {first last : Usize} {v : V} :
    Laws api a c buffer data eval → Wire.Decoded api a buffer e schema first last →
    eval e v → Decode c schema (data.slice first.val last.val) v
  frame {A Field F C Entry Input Output Auth Route S E V : Type}
      {api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E} {a : A}
      {c : Codec V} {script : List U8} {eval : Eval E V} {method : Method}
      {e : E} {resultAt first last : Usize} {v : V} :
    Laws api a c FRAME (script.take last.val) eval →
    Wire.Decoded api a FRAME e method.result first last →
    first.val = method.push_header.val.length + resultAt.val →
    last.val = method.push_header.val.length + method.statement_len.val →
    eval e v → Decode c method.result (script.slice (method.push_header.val.length + resultAt.val)
      (method.push_header.val.length + method.statement_len.val)) v
  arguments {A Field F C Entry Input Output Auth Route S E V : Type}
      {api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E} {a : A}
      {c : Codec V}
      {Store : Type} {eval : Store → Eval E V} {put : Store → Slice U8 → V → Store}
      {bus : Slice U8} {data : List U8} {ready : Store → Prop}
      {binders : List (alloc.vec.Vec U8)} {params : List Schema} {stmts : List S}
      {first last : Usize} {before after : Store} {bound : List (Slice U8 × V)} :
    Prelude api a eval put c bus data ready → ready before →
    Wire.DecodedArguments api a bus binders params stmts first last →
    Locals api a eval put binders.length stmts before bound after →
    ready after ∧ bound.map Prod.fst = binders.map alloc.vec.Vec.deref ∧
      DecodeList c params (data.slice first.val last.val) (bound.map Prod.snd)

end WireDecode
