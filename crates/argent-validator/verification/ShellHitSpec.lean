import StorageCodecSpec
import DirectDemandSpec

open Aeneas Aeneas.Std Validator
open Lineage (Plan Hashes)
open IdentityShell (Row)

namespace ShellHit

/-- Use precisely the snapshot read by the outer actor traversal. -/
def row (inputs : check.shell.Inputs) : Row :=
  ⟨inputs.source, inputs.plan, alloc.vec.Vec.deref inputs.physical, inputs.contract⟩

variable (r : Row) (h : Hashes) (p : Plan) (layouts : PhysicalOperands.Layouts)
    (bindings : Nat → Assign.Bindings) (a : RouteStep.Invocation)

/-- One actor snapshot serves every reached route in this invocation.
For each inline route the adapter relates the two projections and the
encoder emits pushes of source width for the evaluated state. -/
def Reads : Prop :=
  DirectDemand.RemainingFor h p layouts bindings a fun facts source =>
    IdentityShell.Projection r facts ∧ StorageCodec.Encodes a.codec r.source source

/-- Each reached inline use gets the physical fields of the checked actor.
Other materializations pass through with their original obligations. -/
def Sound : Prop :=
  ∀ {r h p} {layouts : PhysicalOperands.Layouts} {bindings} {a : RouteStep.Invocation}, IdentityShell.Accepted r →
    r.physical.val = layouts a.entry.caller.val →
    Reads r h p layouts bindings a → DirectDemand.Remaining h p layouts bindings a

end ShellHit
