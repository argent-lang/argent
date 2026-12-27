import Validator

open Aeneas Aeneas.Std Validator
open Validator.check.backend

namespace Backend

abbrev Digest := Array U8 32#usize

/-- The end of the state span, interpreted in natural-number arithmetic. -/
def stateEnd (f : check.frames.CompiledFrame) : Nat := f.offset.val + f.len.val

/-- All generated physical fields form one leading block. The reader reaches
the end of the physical layout after accounting for generated and user fields. -/
def LeadingFields (api : Products P ActorId Err Expr) (products : P) (id : ActorId) (fields : Nat) : Prop :=
  ∃ total : Usize, fields ≤ total.val ∧
    api.physical_field_is_generated products id total = .ok (.Ok none) ∧
    ∀ i : Usize, i.val < total.val →
      api.physical_field_is_generated products id i = .ok (.Ok (some (decide (i.val < fields))))

/-- The concrete compilation argument at this position is a fixed byte
literal. Its encoding is the canonical data push supplied by the adapter. -/
def EncodedArg (sil : ast.Sil A S Expr) (api : Products P ActorId Err Expr)
    (a : A) (products : P) (id : ActorId) (i : Usize) (encoded : List U8) : Prop :=
  ∃ arg size leaves, ∃ payload push : alloc.vec.Vec U8,
    api.context_arg products id i = .ok (some arg) ∧
    sil.expr a arg = .ok (.Array (.FixedBytes size) leaves) ∧
    size.val = payload.val.length ∧
    List.Forall₂ (fun leaf byte => sil.expr a leaf = .ok (.Byte byte)) leaves.val payload.val ∧
    api.data_push products payload.deref = .ok (some push) ∧ push.val = encoded

/-- The embedded contract has the backend's complete bytecode and state span.
Its base template hash and the receipt's Sil hash are derived from the same
bytes outside that span. -/
structure BaseBinding (api : Products P ActorId Err Expr) (products : P) (base : Compiled)
    (embedded : Embedded) (receipt : Receipt) (pre post : Slice U8) where
  frame : embedded.frame = base.frame
  span : stateEnd base.frame ≤ base.frame.bytecode.val.length
  prefixBytes : pre.val = base.frame.bytecode.val.take base.frame.offset.val
  suffix : post.val = base.frame.bytecode.val.drop (stateEnd base.frame)
  hash : api.template_hash products pre post = .ok embedded.template_hash
  receiptHash : receipt.sil_template_hash = embedded.template_hash

/-- Without generated fields the receipt uses the base frame. Otherwise it
keeps the concrete script through exactly the generated state pushes, and the
bytes after the state span. Both frames have the same bytes outside state. -/
def ContextBinding (sil : ast.Sil A S Expr) (api : Products P ActorId Err Expr) (a : A)
    (products : P) (id : ActorId) (label pre post : Slice U8) (receipt : Receipt)
    (context : Option Compiled) : Prop :=
  receipt.suffix = post ∧
  api.template_hash products receipt.prefix receipt.suffix = .ok receipt.hash ∧
  match context with
  | none => receipt.context_fields.val = 0 ∧ receipt.prefix = pre
  | some compiled =>
    let f := compiled.frame
    let fields := receipt.context_fields.val
    0 < fields ∧ compiled.name = label ∧ stateEnd f ≤ f.bytecode.val.length ∧
    pre.val = f.bytecode.val.take f.offset.val ∧ post.val = f.bytecode.val.drop (stateEnd f) ∧
    ∃ cut : Nat, ∃ pushes : List (List U8),
      pushes.length = fields ∧ cut = f.offset.val + pushes.flatten.length ∧ cut ≤ stateEnd f ∧
      receipt.prefix.val = f.bytecode.val.take cut ∧
      f.bytecode.val.slice f.offset.val cut = pushes.flatten ∧
      ∀ (i : Usize) push, pushes[i.val]? = some push → EncodedArg sil api a products id i push

/-- The actor key, ABI link, receipt and retained source path identify the same
backend contract. The leading physical layout determines the context case. -/
def ActorBinding (sil : ast.Sil A S Expr) (api : Products P ActorId Err Expr) (a : A)
    (products : P) (id : ActorId) (key : Str) (hasContext : Bool) : Prop :=
  ∃ label base embedded receipt pre post context,
    api.name_bytes products key = .ok label ∧
    api.base products id = .ok (some base) ∧
    api.contract products key = .ok (some embedded) ∧
    api.receipt products key = .ok (some receipt) ∧
    api.actor_contract products key = .ok (some label) ∧
    base.name = label ∧ receipt.actor = label ∧ receipt.contract = label ∧
    embedded.source_path.val = [115#u8, 105#u8, 108#u8, 47#u8] ++ label.val ++
      [46#u8, 115#u8, 105#u8, 108#u8] ∧ -- sil/<actor>.sil
    BaseBinding api products base embedded receipt pre post ∧
    LeadingFields api products id receipt.context_fields.val ∧
    api.context products id = .ok context ∧ context.isSome = hasContext ∧
    ContextBinding sil api a products id label pre post receipt context

/-- Every selected actor position has a bound artifact contract and receipt.
The product counts account for all positions and exactly the context cases.
The model and product readers supply the resolved identities and map counts. -/
def Verified (sil : ast.Sil A S Expr) (modelApi : check.Model M ActorId Err Entry Resolved)
    (api : Products P ActorId Err Expr) (a : A) (model : M) (products : P) : Prop :=
  ∃ app counts, ∃ contexts : List Bool,
    modelApi.app model = .ok app ∧ api.counts products = .ok counts ∧
    counts.bases = app.actor_count ∧ counts.actors = app.actor_count ∧
    counts.contracts = app.actor_count ∧ counts.receipts = app.actor_count ∧
    contexts.length = app.actor_count.val ∧
    counts.contexts.val = contexts.count true ∧ counts.requests = counts.contexts ∧
    ∀ i : Usize, i.val < app.actor_count.val →
      ∃ id key flag, modelApi.actor model i = .ok (some (id, key)) ∧
        contexts[i.val]? = some flag ∧ ActorBinding sil api a products id key flag

end Backend
