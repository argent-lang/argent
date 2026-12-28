import FieldRunSpec
import LocalRunSpec
import DigestRunSpec
import CtorRunSpec

open Aeneas Aeneas.Std Validator TermRun
open check.values (Terms)
open check.access (Environment Input Output Range)

namespace AccessRun

variable {A Ty S E V : Type} (terms : Terms A Ty S E) (a : A)
    (env : Environment) (domain : Domain V) (src dst : Eval E V)
    (P : E → Prop) (world : FieldRun.World V) (pre : SlotRun.Prelude V)

local notation "api" => terms.accessSyntaxInst
local notation "tree" => terms.accessSyntaxInst.termsTreeInst

/-- One transaction and one live prelude at the point of the read.
No clause assumes that a whole access returns the expected source value.
In particular, the minimum size comes from the entry guard. The checked
range helper must still justify the bound on a dynamic subscript. -/
structure Context : Prop where
  inputs : SlotRun.Aligned env domain world.inputs pre
  locals : LocalRun.Aligned env domain world.inputs pre
  states : StateRun.Aligned env domain world.inputs pre world.records
  fields : FieldRun.Aligned env domain world pre
  inputMinimum : ∀ {i : Input} {r}, i ∈ env.inputs.val → i.range = some r →
    r.position.minimum.val ≤ world.inputs.count r.position
  outputMinimum : ∀ {o : Output} {r}, o ∈ env.outputs.val → ValuesSpec.OutputRange o r →
    r.minimum.val ≤ world.inputs.count r
  ranges : IndexRun.Catalog tree a domain dst
  sourceSlot : SlotRun.Source terms a env domain world.inputs src
  sourceLocal : LocalRun.Source api a env domain world.inputs pre.active world.records src
  sourceState : StateRun.Source tree a domain world.records src
  sourceField : FieldRun.Source api a env domain world src
  targetSlot : SlotRun.Target tree a domain pre dst
  targetState : StateRun.Target tree a domain world.records dst
  targetField : FieldRun.Target tree a domain world dst
  construction : CtorRun.Laws terms a env domain src dst
  digest : ∃ ops slots,
    DigestRun.Source terms a env src ops slots ∧ (∀ e, P e → DigestRun.Readable terms a env src e) ∧
    DigestRun.Target terms a dst ops ∧
    DigestRun.Aligned env slots world.inputs pre world.records ∧
    DigestRun.Context terms a env dst ops

def Laws : Prop :=
  ∃ world pre, Context terms a env domain src dst P world pre

end AccessRun
