import BackendRootSpec
import PhysicalReadSpec

open Aeneas Aeneas.Std Validator
open Lineage (Coin Plan Presented Hashes Actor Env)
open Selection (Build)
open BackendRoot (Products)

namespace EmbeddedInput

/-- The executing script has the embedded length and bytes outside the
state span. Field reads start at the embedded offset. No successful
decode or revalidation of state push opcodes is assumed here. -/
structure Read (f : check.frames.CompiledFrame) (layout : List PhysicalSpan.Field)
    (script : Lineage.Bytes) (env : Env) : Prop where
  length : script.length = f.bytecode.val.length
  pre : RootFrames.bytes (script.take f.offset.val) = f.bytecode.val.take f.offset.val
  post : RootFrames.bytes (script.drop (Backend.stateEnd f)) = f.bytecode.val.drop (Backend.stateEnd f)
  fields : env.fields = PhysicalRead.fields layout (script.drop f.offset.val)

/-- For this input the frame is read by its artifact slot. The VM checks
the locking script and supplies the actual witnesses and payload slices. -/
structure PresentedAt (x : RootReplay.Artifact) (layouts : Actor → List PhysicalSpan.Field)
    (h : Hashes) (seen : Presented) (coin : Coin) (a : Actor) (env : Env)
    (script : Lineage.Bytes) : Prop where
  frame : ∃ f, x.raw (x.slot a) = some f ∧ Read f (layouts a) script env
  observed : seen.redeem script
  lock : coin.lockingScript = h.lock script
  witnesses : seen.Witnesses env

/-- The opened script uses this retained contract's compilation result.
The same script and the offset reads supply the lineage opening. -/
def Sound : Prop :=
  ∀ {b : Build} {x : Products b} {p : Plan} {layouts : Actor → List PhysicalSpan.Field}
    {h seen coin env script},
    Selection.Readers b → Selection.Accepted b → BackendRoot.Readers x p →
    BackendRoot.Accepted x →
    ∀ {t : Invoked.Target b}, Invoked.Selected t →
    PhysicalSpan.Models p t.actor.val (layouts t.actor.val) →
    PresentedAt x.artifact layouts h seen coin t.actor.val env script →
    InputOpening.Read h p seen coin t.actor.val env script ∧
    ∃ base, x.compile t.owner t.contract = some base ∧
      Read base.frame (layouts t.actor.val) script env

end EmbeddedInput
