import EntryFixedSpec
import BackendRootSpec
import FixedSpec
import RouteGuardSpec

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

/-- The local is available at every reached statement of this suffix. -/
def Live (k : EntryPath.Cut b) (d : PathRun.Context b)
    (script : check.current.Local) (lock : Lineage.Bytes) : Prop :=
  ∀ s rt, (PathRun.call k d).runtime.valid s rt →
    rt.frame.globals script.name.deref = some (d.effects.world.script lock)

/-- A checked direct route that uses this local compares the actual
output lock. This applies to a singleton or one executed iteration.
The route-to-actor association is still a premise. -/
def Enforces (k : EntryPath.Cut b) (d : PathRun.Context b)
    (script : check.current.Local) (lock : Lineage.Bytes) : Prop :=
  let m := (PathRun.call k d).runtime
  let a := k.bodyFacts.readers.transitions
  let w := d.effects.world
  ∀ {route : check.transition.Route} {actor ys i array visible result st out},
    route.output = .Current actor → TransitionsSpec.Strategy route actor = some .Fixed →
    actor.fixed = some script.name →
    RouteGuard.Readers b.transitions a (PathRun.view k) →
    (∀ {s}, m.valid s st → RouteGuard.Laws b.transitions a m d.call.domain w st (m.dst s st)) →
    TransitionsSpec.Body b.transitions a route ys i array visible result →
    ControlRun.Run (PathRun.view k) m.entry (ControlRun.right (PathRun.view k) m)
      (.sequence (RouteGuard.code ys i result.next.val)) st out →
    ∃ j coin, RouteSlot.Slot d.call.domain w st.frame.globals route.location j ∧
      w.outputs[j]? = some coin ∧ coin.lockingScript = lock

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
    let lock := h.lock ((p.frame target.val).redeem [])
    Live k d script lock ∧ Enforces k d script lock

end ArtifactLock
