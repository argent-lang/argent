import DigestSpec
import PackedPayloadSpec

open Aeneas Aeneas.Std Validator ReaderBind
open Validator.check.access (Environment State StateField Packing)
open Validator.check.helpers (DigestLayout StorageField)
open DigestSpec.Execution (Primitives)

namespace PackedExecution

/-- The packing selected by the storage type, in the vocabulary of the
access reader. An unsupported type has no accepted cast. -/
def packingOf (storage : StorageField) : Packing :=
  let typ := storage.type_name.val
  match storage.dimension with
  | .Dynamic => .Unsupported
  | .Fixed => if typ = opcode "byte" then .Bytes else .Unsupported
  | .Scalar =>
    if typ = opcode "int" then .Int
    else if typ = opcode "temporal" then .Temporal
    else if typ = opcode "bool" then .Bool
    else if storage.actor_type = true ∨
        typ ∈ ["byte", "pubkey", "sig", "datasig", "cov_id", "p2sh"].map opcode
      then .Bytes else .Unsupported

variable {D H : Type*}

/-- Agreement of the two source readers on successful lookups. A state
handle from the helper layout can correspond to an access table index.
Expansions preserve that correspondence at the next level. -/
structure Correspondence (layout : DigestLayout D H) (d : D) (env : Environment)
    (link : H → Usize → Prop) : Prop where
  helper : ∀ {id : Usize} {decl : State} {state},
    env.states.val[id.val]? = some decl →
    layout.state_for_helper d decl.digest_helper.deref = .ok (some state) → link state id
  count : ∀ {state id} {n : Usize}, link state id →
    layout.fields_len d state = .ok (some n) →
    ∃ decl, env.states.val[id.val]? = some decl ∧ n.val = decl.fields.val.length
  fieldAt : ∀ {state id} {decl : State} {i : Usize} {storage : StorageField} {child},
    link state id → env.states.val[id.val]? = some decl →
    layout.field d state i = .ok (some storage) →
    layout.expansion d state storage.name = .ok (some child) →
    ∃ f, decl.fields.val[i.val]? = some f ∧ f.name.deref = storage.name ∧
      f.packing = packingOf storage ∧
      match child with
      | none => f.slot = if storage.virtual_slot then .Virtual else .Direct
      | some nested => ∃ j, f.slot = .Expanded j ∧ link nested j

def Agreement (layout : DigestLayout D H) (d : D) (env : Environment) : Prop :=
  ∃ link, Correspondence layout d env link

/-- Local laws for the Sil reader inside a helper invocation. The two
compound casts use the same primitive encodings as inline packing. -/
structure Evaluation {A S E : Type*} {V : Type} (sil : ast.Sil A S E) (a : A)
    (ops : Primitives V) (lookup : List U8 → V) (eval : E → V → Prop) : Prop where
  ident : ∀ {e label}, sil.expr a e = .ok (.Ident label) → eval e (lookup label.val)
  field : ∀ {e source label value}, sil.expr a e = .ok (.Field source label) →
    eval source value → eval e (ops.field value (DigestSpec.bytes label))
  empty : ∀ {e values}, sil.expr a e = .ok (.Array (.FixedBytes 0#usize) values) →
    values.val = [] → eval e (ops.array [])
  concat : ∀ {e left right xs ys}, sil.expr a e = .ok (.Binary .Add left right) →
    eval left (ops.array xs) → eval right (ops.array ys) → eval e (ops.array (xs ++ ys))
  integer : ∀ {e operand value}, UnaryCall sil a e "__as_cast_byte[8]" operand →
    eval operand value → eval e (ops.array (ops.encode .Int value))
  temporal : ∀ {e inner operand value}, UnaryCall sil a e "__as_cast_byte[8]" inner →
    UnaryCall sil a inner "int" operand → eval operand value → eval e (ops.array (ops.encode .Temporal value))
  boolean : ∀ {e inner operand value}, UnaryCall sil a e "__as_cast_byte[1]" inner →
    UnaryCall sil a inner "__as_cast_int" operand → eval operand value → eval e (ops.array (ops.encode .Bool value))
  bytes : ∀ {e operand value}, UnaryCall sil a e "byte[]" operand →
    eval operand value → eval e (ops.array (ops.encode .Bytes value))
  array : ∀ {e operand xs}, UnaryCall sil a e "byte[]" operand →
    eval operand (ops.array xs) → eval e (ops.array xs)
  hash : ∀ {e operand xs}, UnaryCall sil a e "blake3" operand →
    eval operand (ops.array xs) → eval e (ops.array (ops.blake3 xs))

end PackedExecution
