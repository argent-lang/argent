import EntryFixedSpec
import BackendRootSpec
import FixedSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)
open Lineage (Plan Hashes)
open RootFrames (bytes)

namespace ArtifactLock

/-- The fixed-script checker reads the artifact through a smaller interface
than the backend checker. Both operate on this build's retained contracts. -/
structure Objects where
  P : Type
  api : check.fixed.Products P
  data : P

variable {b : Build} (x : BackendRoot.Products b) (z : Objects) (p : Plan) (h : Hashes)

def Accepted (b : Build) (products : Objects) : Prop :=
  check.fixed.check b.api b.dispatch.ModelInst b.contracts products.api
    b.reader b.model b.compiled products.data = .ok (.Ok ())

/-- The two readers must return the same bytecode and state span for
the same local actor. The lock primitive includes the version bytes. -/
structure Readers : Prop where
  same : ∀ {i : Usize} {id label item frame},
    b.dispatch.ModelInst.actor b.model i = .ok (some (id, label)) →
    z.api.artifact_contract z.data label = .ok (some item) →
    x.artifact.raw (x.artifact.slot i.val) = some frame →
    item.bytecode.val = frame.bytecode.val ∧ item.state_span_len = frame.len
  encoding : ∀ {code encoded} (raw : Lineage.Bytes),
    z.api.versioned_p2sh z.data code = .ok encoded → code.val = bytes raw →
    encoded.val = bytes (h.lock raw)

/-- Target resolution for an in-app use. Among the local actors only
this ordinal generates the named constant. No value or lock is supplied. -/
def Identifies (b : Build) (z : Objects) (p : Plan) (key : Slice U8) (target : Usize) : Prop :=
  target.val ∈ p.actors ∧
    ∀ i : Usize, i.val ∈ p.actors → ∀ actor,
      FixedProgram.ActorNames b.dispatch.ModelInst z.api b.model z.data i actor →
      (actor.constant.deref = key ↔ i = target)

/-- The initial environment interprets literal bytes of a uniquely
declared constant. This law mentions neither the target nor its script. -/
def Initializes (t : Invoked.Target b) (d : PathRun.Context b) : Prop :=
  ∀ {key ty value literal} (raw : Lineage.Bytes),
    Fixed.DeclaredConstant b.api b.reader t.contract key ty value →
    ast.bytes b.api.SourceInst.SilInst b.reader value = .ok (some literal) →
    literal.val = bytes raw →
    d.initial.frame.globals key = some (d.effects.world.script raw)

/-- At every reached statement of this matched suffix, the generated local
holds the lock of the selected target's actual empty-state redeem script.
Linked actors and caller-supplied dynamic hashes are outside this claim. -/
def Sound : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {z p h}
    {t : Invoked.Target b} {entries resolved k} {d : PathRun.Context b}
    {tx : Lineage.Tx} {j : Nat} {script target},
    Selection.Readers b → Selection.Accepted b →
    BackendRoot.Readers x p → BackendRoot.Accepted x → Readers x z h → Accepted b z →
    Invoked.Selected t → Invoked.Origin t entries resolved k →
    StableLocal.Readers b.api.SourceInst.SilInst b.reader (PathRun.view k) →
    d.call.runtime.entry = true →
    (FixedEnv.scripts k.prefixFacts.current.locals.actors.val)[j]? = some script →
    Identifies b z p script.constant.deref target → Initializes t d →
    FixedEnv.Lookup b.api.SourceInst.SilInst b.reader
      (EntryWindow.prefixModel (PathRun.site k d tx t.fn)) script →
    ∀ s rt, (PathRun.call k d).runtime.valid s rt →
      rt.frame.globals script.name.deref =
        some (d.effects.world.script (h.lock ((p.frame target.val).redeem [])))

end ArtifactLock
