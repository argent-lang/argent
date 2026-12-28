import PhysicalSpanSpec
import ShellSpec

open Aeneas Aeneas.Std Validator
open Validator.check

namespace StorageSpan

/-- The materialization adapter's storage assignments that cannot name a
routing binding. An observed virtual field can instead use `Generated`. -/
inductive Value : transition.FieldValue → Prop where
  | copy (key) : Value (.Copy key)
  | digest (key fields) : Value (.Digest key fields)
  | zero : Value .ZeroTemplate

/-- The transition adapter and the shell describe the same physical positions.
On a storage position the adapter uses a storage value form. -/
structure Aligned (facts : transition.Materialized) (fields : List PhysicalSpan.Field) : Prop where
  size : facts.layout.fields.val.length = fields.length
  storage : ∀ (i : Nat) {field assignment},
    fields[i]? = some field → facts.layout.fields.val[i]? = some assignment →
    PhysicalSpan.generated field = false → Value assignment.value

/-- The checked storage-only shell and its materialization need no generated
payload readbacks. The statement concerns the production recipes at every
position, including indices outside the physical layout. -/
def Sound : Prop :=
  ∀ {source : shell.Source} {physical : Slice PhysicalSpan.Field} {contract : shell.Contract}
    {facts : transition.Materialized} {bindings : Assign.Bindings} {h : Lineage.Hashes}
    {env : Lineage.Env} {payloads : List Lineage.Bytes},
    Shell.ContractVerified source [] physical contract → Aligned facts physical.val →
    PhysicalSpan.Readbacks h env (RouteOutput.recipes bindings facts) physical.val payloads

end StorageSpan
