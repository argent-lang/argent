import InlineCoinSpec

open Aeneas Aeneas.Std Validator
open Validator.check
open Validator.check.shell

namespace IdentityShell

/-- The four inputs of a single call to the production shell checker. -/
structure Row where
  source : Source
  plan : layout.SourceLayout
  physical : Slice PhysicalField
  contract : Contract

variable (r : Row) (facts : transition.Materialized)

def Accepted : Prop :=
  check.shell.check r.source r.plan r.physical r.contract = .ok (.Ok ())

/-- The transition reader walks the same physical fields as the shell
reader. For a storage field it looks up a source lowering. An identity
lowering copies its source name. This imposes no restriction on what a
virtual field may read, including a generated observation witness. -/
structure Projection : Prop where
  physical : facts.layout.storage_physical_identity = true → r.plan.generated = none
  count : facts.layout.fields.val.length = r.physical.val.length
  authored : facts.layout.source_storage_identity = true →
    ∃ mapping, r.plan.source_relation = .Identity mapping ∧
      ∀ {i : Nat} {field assignment key},
        r.physical.val[i]? = some field → field.id = .Storage key →
        facts.layout.fields.val[i]? = some assignment →
        ∃ lowering ∈ mapping.val, ∀ fromId toId, lowering = .Identity fromId toId →
          assignment.value = .Copy fromId.field

/-- The identity flags and cross-reader agreements above, together with
the actual shell check, exclude generated positions and virtual fields.
No assumption that the assignments are all copies is needed. -/
structure Verified : Prop where
  contract : Shell.ContractVerified r.source [] r.physical r.contract
  stored : ∀ {i : Nat} {assignment}, facts.layout.fields.val[i]? = some assignment →
    ∃ key, assignment.value = .Copy key
  aligned : StorageSpan.Aligned facts r.physical.val

def Sound : Prop :=
  ∀ {r : Row} {facts : transition.Materialized},
    Accepted r → Projection r facts → TransitionsSpec.IdentityLayout facts → Verified r facts

end IdentityShell
