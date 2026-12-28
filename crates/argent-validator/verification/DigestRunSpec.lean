import DigestUseSpec
import StateRunSpec

open Aeneas Aeneas.Std Validator TermRun
open DigestSpec DigestSpec.Execution
open check.access (Environment Input InputField)
open check.values (Terms)

namespace DigestRun

variable {B Ty S E V : Type} (terms : Terms B Ty S E) (b : B)
    (env : Environment) (src dst : Eval E V)

local notation "api" => terms.accessSyntaxInst
local notation "tree" => terms.accessSyntaxInst.termsTreeInst

/-- Source digest semantics. An authored value is hashed by its resolved
layout. A singleton input supplies the physical slots, including commitments
to any opened records. -/
structure Source (ops : Primitives V) (slots : Input → InputField → V) : Prop where
  record : ∀ {e arg id record data},
    Unary tree b e arg (spelling "digest") →
    (SiteState api b env arg id ∨ RangedState api b env arg id) →
    src arg record → StateBytes ops env record id data → src e (ops.array (ops.blake3 data))
  input : ∀ {e arg handle input decl data},
    Unary tree b e arg (spelling "digest") → Unary tree b arg handle (spelling "state") →
    Resolves api b env handle input → input.authored = true → input.range = none →
    env.states.val[input.state.val]? = some decl →
    InputBytes ops input (slots input) decl.fields.val data → src e (ops.array (ops.blake3 data))

/-- Read an inline operand at this program point. The operand is a local
or a resolved active physical field. Its value is unique even when packing
an empty record requires no Sil read. -/
def Readable (e : E) : Prop :=
  ∀ {arg id}, Unary tree b e arg (spelling "digest") →
    SiteState api b env arg id → InlineSource api b env arg →
    ∃ record, src arg record ∧ ∀ v, src arg v → v = record

/-- Inversion of individual Sil operations. A failed expression has no
result. In particular no lookup is assumed for an unbound identifier. -/
structure Target (ops : Primitives V) : Prop where
  ident : ∀ {e e' label v}, Named tree b e .Ident 0#usize label →
    Named tree b e' .Ident 0#usize label → dst e v → dst e' v
  field : ∀ {e receiver label v}, Field tree b e receiver label → dst e v →
    ∃ x, dst receiver x ∧ v = ops.field x label
  empty : ∀ {e v}, Empty tree b e → dst e v → v = ops.array []
  /-- Addition is overloaded. Its concatenation law applies only after
  the two operand proofs establish byte values. -/
  concat : ∀ {e left right v}, Concat tree b e left right → dst e v →
    ∃ x y, dst left x ∧ dst right y ∧
      ∀ xs ys, x = ops.array xs → y = ops.array ys → v = ops.array (xs ++ ys)
  encode : ∀ {e arg packing v}, Encoding tree b e arg packing → dst e v →
    ∃ x, dst arg x ∧ v = ops.array (ops.encode packing x)
  hash : ∀ {e arg v}, Hash tree b e arg → dst e v →
    ∃ x, dst arg x ∧ ∀ xs, x = ops.array xs → v = ops.array (ops.blake3 xs)

/-- A direct slot carries the exposed value. An expanded slot carries
the commitment stored alongside the components of its opening. -/
structure Aligned (slots : Input → InputField → V)
    (bindings : SlotRun.Bindings V) (pre : SlotRun.Prelude V) (records : StateRun.Records V) : Prop where
  direct : ∀ {input : Input} {decl field slot}, input ∈ env.inputs.val → input.range = none →
    input.authored = true → env.states.val[input.state.val]? = some decl →
    field ∈ decl.fields.val → SelectsField input field.name.deref slot → field.slot = .Direct →
    slots input slot = StateRun.slotValue bindings records input slot
  expanded : ∀ {input : Input} {decl field slot nested id components},
    input ∈ env.inputs.val → input.range = none → input.authored = true →
    env.states.val[input.state.val]? = some decl → field ∈ decl.fields.val →
    SelectsField input field.name.deref slot → field.slot = .Expanded nested →
    slot.access = .Opened id components →
    pre.lookup (bytes field.name.deref) = some (slots input slot)

/-- Visibility and layout agreement for helper calls in this contract.
The assumptions mention neither the declaration's return nor the answer. -/
def Context (ops : Primitives V) : Prop :=
  ∃ (A Obs Observed Spawn Out F C Entry Input Output Auth Route D H : Type)
    (inv : check.inventory.Syntax A Obs Observed Spawn Out F C Entry Input Output Auth Route S E Ty S E)
    (a : A) (c : C) (layout : check.helpers.DigestLayout D H) (d : D),
    DigestCatalog.Checked inv a layout d c ∧ PackedExecution.Agreement layout d env ∧
    ∀ {target arg value} {id : Usize} {decl},
      env.states.val[id.val]? = some decl →
      Unary tree b target arg (bytes decl.digest_helper.deref) → dst target value →
      DigestUse.Site inv a c api b env target ∧ DigestUse.Calls inv a c api b target ops dst

def Laws (domain : Domain V) (e : E) : Prop :=
  ∃ ops slots bindings pre records, Source terms b env src ops slots ∧
    Readable terms b env src e ∧ Target terms b dst ops ∧
    Aligned env slots bindings pre records ∧ StateRun.Aligned env domain bindings pre records ∧
    SlotRun.Target tree b domain pre dst ∧ StateRun.Target tree b domain records dst ∧
    Context terms b env dst ops

end DigestRun
