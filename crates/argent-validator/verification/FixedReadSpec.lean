import ArtifactLockSpec

open Aeneas Aeneas.Std Validator Statements ControlRun
open Selection (Build)

namespace FixedRead

variable {b : Build} (k : EntryPath.Cut b) (d : PathRun.Context b)

/-- An input identity check may occur before the authored suffix.
Include just the sites on a complete run with these endpoint stores. -/
def whole :=
  { d.call.runtime with
    valid := fun s st =>
      Reaches (PathRun.view k) d.call.runtime (.sequence k.body.val)
        d.initial (.next d.final) s st }

/-- The VM starts with no value for the generated alias. The checked
declaration is its only write. Any successful read, including in the
prelude or inside a range loop, returns the artifact's actual P2SH lock. -/
def Sound : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {z p h}
    {t : Invoked.Target b} {entries resolved k} {d : PathRun.Context b}
    {j : Nat} {script target s st value},
    Selection.Readers b → Selection.Accepted b →
    BackendRoot.Readers x p → BackendRoot.Accepted x →
    ArtifactLock.Readers x z h → ArtifactLock.Accepted b z →
    Invoked.Selected t → Invoked.Origin t entries resolved k →
    StableLocal.Readers b.api.SourceInst.SilInst b.reader (PathRun.view k) →
    d.call.runtime.entry = true →
    (FixedEnv.scripts k.prefixFacts.current.locals.actors.val)[j]? = some script →
    ArtifactLock.Identifies b z p script.constant.deref target →
    ArtifactLock.Initializes t d →
    FixedEnv.Lookup b.api.SourceInst.SilInst b.reader (whole k d) script →
    d.initial.frame.globals script.name.deref = none →
    (whole k d).valid s st → st.frame.globals script.name.deref = some value →
    value = d.effects.world.script (h.lock ((p.frame target.val).redeem []))

end FixedRead
