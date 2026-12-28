import WireValueSpec

open Aeneas Aeneas.Std Validator
open Validator.check.codec (Schema Method)
open WireValue (Codec Encode EncodeList)

namespace WireEncode

/-- A stable store during the generated guards and the packing expression.
Byte evaluation records the actual payload of an expression. -/
structure Machine (S E V : Type) where
  lookup : Slice U8 → Option V
  project : V → List U8 → V
  raw : V → Option (List U8)
  eval : TermRun.Eval E V
  packed : E → List U8 → Prop
  passed : S → Prop

variable {A S E V : Type} (view : ast.Sil A S E) (a : A)
    (c : Codec V) (m : Machine S E V)

/-- Invert the primitive operations in a successful evaluation. A byte
cast need only have its canonical value after the width check. -/
structure Operations : Prop where
  ident : ∀ {e root x}, view.expr a e = .ok (.Ident root) →
    m.eval e x → m.lookup root = some x
  field : ∀ {e p label v}, view.expr a e = .ok (.Field p label) →
    m.eval e v → ∃ x, m.eval p x ∧ m.project x label.val = v
  integer : ∀ {e x data}, ast.unary view a e (Wire.fixedCast 56#u8) = .ok (some x) →
    m.packed e data → ∃ v, m.eval x v ∧ ∀ n, v = c.domain.num n →
      c.cast n = some data ∧ data.length = 8
  boolean : ∀ {e cast x data}, ast.unary view a e (Wire.fixedCast 49#u8) = .ok (some cast) →
    ast.unary view a cast Wire.intCast = .ok (some x) →
    m.packed e data → ∃ v, m.eval x v ∧ ∀ b, v = c.domain.flag b →
      data = [if b then 1#u8 else 0#u8]
  raw : ∀ {e x data}, ast.unary view a e Wire.bytesCast = .ok (some x) →
    m.packed e data → ∃ v, m.eval x v ∧ m.raw v = some data
  byte : ∀ b data, m.raw (c.byte b) = some data → data.length = 1 → data = [b]
  fixed : ∀ bytes data, m.raw (c.domain.bytes bytes) = some data → data = bytes
  append : ∀ {e x y data}, view.expr a e = .ok (.Binary .Add x y) →
    m.packed e data → ∃ first rest, m.packed x first ∧ m.packed y rest ∧ data = first ++ rest
  literal : ∀ {e bytes data}, Wire.LiteralBytes view a e bytes → m.packed e data → data = bytes

/-- A width guard succeeds on the bytes it actually measures. -/
structure Laws : Prop extends Operations view a c m where
  length : ∀ {stmt test left right cast n}, view.stmt a stmt = .ok (.Require test) →
    view.expr a test = .ok (.Binary .Eq left right) →
    view.expr a left = .ok (.Length cast) → view.expr a right = .ok (.Int n) →
    m.passed stmt → ∃ data, m.packed cast data ∧ n.val = data.length

/-- Source shape and record reconstruction. The fixed byte array constructor
does not assume the declared width. A field name cannot contain the path separator. -/
inductive Typed : Schema → V → Prop where
  | int (n : Int) : Typed .Int (c.domain.num n)
  | bool (b : Bool) : Typed .Bool (c.domain.flag b)
  | byte (b : U8) : Typed .Byte (c.byte b)
  | fixed (n : Usize) (bytes : List U8) : Typed (.FixedBytes n) (c.domain.bytes bytes)
  | structure (label : alloc.vec.Vec U8) (fields : WireValue.Fields) (v : V) :
      v = WireValue.record c label fields (fields.val.map fun f => m.project v f.name.val) →
      (∀ f ∈ fields.val, 0#u8 ∉ f.name.val) →
      (∀ f ∈ fields.val, Typed f.schema (m.project v f.name.val)) →
      Typed (.Struct label fields) v

def Passed (body : Slice S) (first last : Usize) : Prop :=
  ∀ i stmt, first.val ≤ i → i < last.val → body.val[i]? = some stmt → m.passed stmt

/-- Actuals occupy the generated argument names in order. -/
def Arguments (method : Method) (args : List V) : Prop :=
  args.length = method.params.val.length ∧
  ∀ (i : Usize) schema root, method.params.val[i.val]? = some schema →
    check.codec.arg i = .ok root →
    ∃ v, args[i.val]? = some v ∧ m.lookup root.deref = some v ∧ Typed c m schema v

structure Sound : Prop where
  value {A S E V : Type} {view : ast.Sil A S E} {a : A} {c : Codec V} {m : Machine S E V}
      {body : Slice S} {first last : Usize} {root : Slice U8} {e : E} {schema : Schema}
      {v : V} {data : List U8} :
    Laws view a c m → Typed c m schema v → m.lookup root = some v →
    Wire.GuardedWidth view a body root [] schema first last → Passed m body first last →
    Wire.Encoded view a root [] e schema → m.packed e data → Encode c schema v data
  arguments {A S E V : Type} {view : ast.Sil A S E} {a : A} {c : Codec V} {m : Machine S E V}
      {body : Slice S} {first last : Usize} {method : Method} {args : List V}
      {e : E} {packed : List U8} :
    Laws view a c m → Arguments c m method args →
    Wire.GuardedArguments view a body 0 method.params.val first last → Passed m body first last →
    Wire.PackedPrefix view a method method.params.val.length e → m.packed e packed →
    ∃ data, packed = method.push_header.val ++ method.method_id.val ++ data ∧
      EncodeList c method.params.val args data

end WireEncode
