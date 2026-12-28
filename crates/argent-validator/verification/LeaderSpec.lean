import Validator

open Aeneas Aeneas.Std Aeneas.Std.WP Validator
open Validator.check.leader

namespace Leader

def spelling (opcode : String) : List U8 :=
  opcode.toUTF8.data.toList.map fun b => U8.ofNat b.toNat (Nat.le_of_lt_succ (UInt8.toNat_lt b))

variable {A S E : Type*} (sil : ast.Sil A S E) (a : A)

/-- The named local reads exactly the active input's covenant ID. -/
def ActiveCovenant (s : S) (server : Slice U8) : Prop :=
  ∃ value opcode args active,
    sil.stmt a s = .ok (.Let server (.FixedBytes 32#usize) (some value)) ∧
    sil.expr a value = .ok (.Call opcode args) ∧
    opcode.val = spelling "OpInputCovenantId" ∧ args.len = 1#usize ∧
    Slice.index_usize args 0#usize = .ok active ∧
    sil.expr a active = .ok .ActiveInputIndex

/-- The equality reads covenant slot zero and compares it to the active input. -/
def SlotZero (s : S) (server : Slice U8) : Prop :=
  ∃ condition lookup active op args cov slot,
    sil.stmt a s = .ok (.Require condition) ∧
    sil.expr a condition = .ok (.Binary .Eq lookup active) ∧
    sil.expr a lookup = .ok (.Call op args) ∧
    op.val = spelling "OpCovInputIdx" ∧ args.len = 2#usize ∧
    Slice.index_usize args 0#usize = .ok cov ∧ sil.expr a cov = .ok (.Ident server) ∧
    Slice.index_usize args 1#usize = .ok slot ∧ sil.expr a slot = .ok (.Int 0#i64) ∧
    sil.expr a active = .ok .ActiveInputIndex

def RequireAt (body : Slice S) (position : Usize) : Prop :=
  ∃ stmt condition, Slice.index_usize body position = .ok stmt ∧ sil.stmt a stmt = .ok (.Require condition)

def PermitsZero : outputs.Emits → Prop
  | .Exact n => n = 0#i64
  | .Range fixed minimum _ => fixed = 0#i64 ∧ minimum = 0#i64

/-- A serving entry needs its own slot-zero check when it carries physical
state or declares outputs, unless the ordinary group rules already force
slot zero. A batchable entry on a delegate-capable actor is covered by
those rules exactly when its own output bounds permit zero continuations. -/
def Independent {B Entry Input Output Auth Route : Type*}
    (source : ast.Source A Entry Input Output Auth Route S E)
    (foreign : ForeignOutputs A Entry) (boundsApi : ast.Bounds B)
    (entry : Entry) (bounds : B) (entries : Slice Entry) (layout : Layout)
    (authored : Slice Auth) : Prop :=
  serves source a authored = .ok true ∧ source.kind a entry = .ok .Leader ∧
  (∃ inputs, source.inputs a entry = .ok inputs ∧ inputs.val = []) ∧
  layout.leads_delegate = false ∧
  (has_delegate source a entries = .ok false ∨
    (has_delegate source a entries = .ok true ∧
      ∃ emits, check.outputs.declared source boundsApi a entry bounds = .ok (some emits) ∧
        ¬ PermitsZero emits)) ∧
  (layout.physical_fields ≠ 0#usize ∨ has_outputs source foreign a entry = .ok true)

/-- The first push is checked at position zero. The next two statements
bind the covenant ID and test slot zero. Then comes the selector. -/
def ServerPosition (body : Slice S) : Prop :=
  ∃ binding guard,
    Slice.index_usize body 1#usize = .ok binding ∧ ActiveCovenant sil a binding SERVER ∧
    Slice.index_usize body 2#usize = .ok guard ∧ SlotZero sil a guard SERVER ∧
    RequireAt sil a body 3#usize

end Leader
