import Validator

open Aeneas Aeneas.Std Validator

namespace Inventory

section
variable {A Observe Observed Spawn SpawnOutput F C Entry Input Output Auth Route PS PE Ty S E : Type*}
variable (api : check.inventory.Syntax A Observe Observed Spawn SpawnOutput F C Entry
  Input Output Auth Route PS PE Ty S E)

abbrev program := api.helpersRangeSourceInst.SyntaxInst.astProgramInst

abbrev Call := Slice U8 × Usize

/-- The reserved digest namespace, determined by the leading bytes. -/
def DigestName (bytes : Slice U8) : Prop :=
  bytes.val.take check.helpers.DIGEST_PREFIX.val.length = check.helpers.DIGEST_PREFIX.val

def DeclarationAt (a : A) (functions : Slice F) (i : Nat) (bytes : Slice U8)
    (entrypoint : Bool) : Prop :=
  ∃ f, functions.val[i]? = some f ∧
    (program api).func_name a f = .ok bytes ∧ (program api).entrypoint a f = .ok entrypoint

def UniqueDeclaration (a : A) (functions : Slice F) (i : Nat) (bytes : Slice U8)
    (entrypoint : Bool) : Prop :=
  DeclarationAt api a functions i bytes entrypoint ∧
    ∀ j f, j ≠ i → functions.val[j]? = some f → (program api).func_name a f ≠ .ok bytes

/-- A position in a reader list terminated by its first absent element. -/
def BeforeEnd {X : Type*} (read : Usize → Result (Option X)) (start i : Usize) : Prop :=
  start.val ≤ i.val ∧ ∀ j : Usize, start.val ≤ j.val → j.val < i.val →
    ∃ x, read j = .ok (some x)

/-- Calls at expression heads and in any indexed child. -/
inductive ExpressionCall (a : A) : E → Call → Prop where
  | head {e head} : api.termsTreeInst.head a e = .ok head → head.kind = .Call →
      ExpressionCall a e (head.«name», head.arity)
  | child {e head i label child call} : api.termsTreeInst.head a e = .ok head →
      i.val < head.arity.val → api.termsTreeInst.child a e i = .ok (some (label, child)) →
      ExpressionCall a child call → ExpressionCall a e call

def Subblock (node : ast.Stmt S E) (body : Slice S) : Prop :=
  match node with
  | .Block block | .For _ _ _ _ block => body = block
  | .If yes no => body = yes ∨ no = some body
  | _ => False

/-- Calls exposed by statement readers, including operands and nested bodies. -/
inductive StatementCall (a : A) : S → Call → Prop where
  | head {s call} : api.statement_call a s = .ok (some call) → StatementCall a s call
  | operand {s i e call} : BeforeEnd (api.termsTreeInst.operand a s) 0#usize i →
      api.termsTreeInst.operand a s i = .ok (some e) → ExpressionCall api a e call →
      StatementCall a s call
  | nested {s node body inner call} {i : Nat} : api.termsTreeInst.astSilInst.stmt a s = .ok node →
      Subblock node body → body.val[i]? = some inner → StatementCall a inner call →
      StatementCall a s call

/-- A successful slice read supplies an item with the stated property. -/
def ReaderContains (read : Result (Slice X)) (property : X → Prop) : Prop :=
  ∃ items, read = .ok items ∧ ∃ item ∈ items.val, property item

def RangedObservation (a : A) (observe : Observe) : Prop :=
  let ranges := api.helpersRangeSourceInst
  let ranged := fun o => ranges.observed_cardinality a o = .ok .Range
  ReaderContains (ranges.observed_inputs a observe) ranged ∨
    ReaderContains (ranges.observed_outputs a observe) ranged

def RangedSpawn (a : A) (spawn : Spawn) : Prop :=
  let ranges := api.helpersRangeSourceInst
  ReaderContains (ranges.spawn_outputs a spawn) (fun o => ranges.spawned_cardinality a o = .ok .Range)

/-- A range clause in any of the source readers requires the range helper. -/
def RangedEntry (a : A) (entry : Entry) : Prop :=
  let source := (program api).SourceInst
  let ranges := api.helpersRangeSourceInst
  ReaderContains (source.inputs a entry) (fun i => ∃ bytes, source.input a i = .ok (bytes, .Range)) ∨
  ReaderContains (ranges.observes a entry) (RangedObservation api a) ∨
  ReaderContains (ranges.spawns a entry) (RangedSpawn api a) ∨
  (∃ outputs, source.emits a entry = .ok (.Outputs outputs) ∧
    ∃ o ∈ outputs.val, ∃ bytes, source.output a o = .ok (bytes, .Range))

def RangeNeeded (a : A) (entries : Slice Entry) : Prop :=
  ∃ entry ∈ entries.val, RangedEntry api a entry

/-- The function declaration sources known before inspecting references. -/
def ListedDeclaration (a : A) (functions : Slice F) (entries : Slice Entry)
    (authored dispatch : Slice (alloc.vec.Vec U8)) (i : Nat) : Prop :=
  (∃ bytes, authored.val[i]? = some bytes ∧ UniqueDeclaration api a functions i bytes.deref false) ∨
  (∃ entry ∈ entries.val, ∃ bytes, (program api).SourceInst.entry_name a entry = .ok bytes ∧
    UniqueDeclaration api a functions i bytes true) ∨
  (∃ bytes ∈ dispatch.val, UniqueDeclaration api a functions i bytes.deref false) ∨
  (RangeNeeded api a entries ∧
    UniqueDeclaration api a functions i check.helpers.RANGE_INDEX false)

/-- Every location where the retained readers expose calls. The Boolean
records whether the location is in an entry body. -/
inductive CallSite (a : A) (contract : C) (functions : Slice F) : Bool → Call → Prop where
  | constant {count i e call} : (program api).constants_len a contract = .ok count →
      i.val < count.val → api.constant_initializer a contract i = .ok (some e) →
      ExpressionCall api a e call → CallSite a contract functions false call
  | field {count i e call} : (program api).fields_len a contract = .ok count →
      i.val < count.val → api.field_initializer a contract i = .ok (some e) →
      ExpressionCall api a e call → CallSite a contract functions false call
  | attribute {f count attr i e call} : f ∈ functions.val →
      api.helpersRangeSourceInst.SyntaxInst.attributes_len a f = .ok count →
      attr.val < count.val → BeforeEnd (api.attribute_argument a f attr) 0#usize i →
      api.attribute_argument a f attr i = .ok (some e) →
      ExpressionCall api a e call → CallSite a contract functions false call
  | body {f entry body s call} : f ∈ functions.val →
      (program api).entrypoint a f = .ok entry → api.statements a f = .ok body →
      s ∈ body.val → StatementCall api a s call → CallSite a contract functions entry call

/-- Each retained slot belongs to the supplied declaration inventory or to
a digest helper referenced by an entry body. -/
def AccountedFor (a : A) (contract : C) (functions : Slice F) (entries : Slice Entry)
    (authored dispatch : Slice (alloc.vec.Vec U8)) (i : Nat) : Prop :=
  ListedDeclaration api a functions entries authored dispatch i ∨
    ∃ call : Call, CallSite api a contract functions true call ∧ DigestName call.1 ∧
      call.2 = 1#usize ∧ UniqueDeclaration api a functions i call.1 false

/-- A digest call occurs in an entry body, takes one operand, and resolves
to a unique helper declaration. -/
def DigestCallsResolved (a : A) (contract : C) (functions : Slice F) : Prop :=
  ∀ entry (call : Call), CallSite api a contract functions entry call → DigestName call.1 →
    entry = true ∧ call.2 = 1#usize ∧ ∃ i, UniqueDeclaration api a functions i call.1 false

/-- The inventory and resolution guarantees refer to the same retained
function slice read from the selected contract. -/
structure Verified (a : A) (contract : C) (entries : Slice Entry)
    (authored dispatch : Slice (alloc.vec.Vec U8)) : Prop where
  inventory : ∃ functions, (program api).funcs a contract = .ok functions ∧
    (∀ i < functions.val.length, AccountedFor api a contract functions entries authored dispatch i) ∧
    DigestCallsResolved api a contract functions

end
end Inventory
