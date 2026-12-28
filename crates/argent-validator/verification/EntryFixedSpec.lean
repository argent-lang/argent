import InvokedSpec
import FixedEnvSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)

namespace EntryFixed

/-- From the selected entry and the actual initial constant, recover the
script local at every reached suffix statement. The caller supplies
ordinary identifier semantics. Both scans, their common interval and
the nested fallthrough check must come from the same matched function. -/
def Sound : Prop :=
  ∀ {b : Build} {t : Invoked.Target b} {entries resolved k}
    {d : PathRun.Context b} {tx : Lineage.Tx} {j : Nat} {script lock},
    let c := PathRun.site k d tx t.fn
    let sil := b.api.SourceInst.SilInst
    Invoked.Selected t → Invoked.Origin t entries resolved k →
    StableLocal.Readers sil b.reader (PathRun.view k) → d.call.runtime.entry = true →
    (FixedEnv.scripts k.prefixFacts.current.locals.actors.val)[j]? = some script →
    FixedEnv.Pair k.prefixFacts.templates j script →
    FixedEnv.Lookup sil b.reader (EntryWindow.prefixModel c) script →
    d.initial.frame.globals script.constant.deref = some (d.effects.world.script lock) →
    ∀ s rt, (PathRun.call k d).runtime.valid s rt →
      rt.frame.globals script.name.deref = some (d.effects.world.script lock)

end EntryFixed
