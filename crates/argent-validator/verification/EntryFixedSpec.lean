import InvokedSpec
import FixedEnvSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)

namespace EntryFixed

/-- From the selected entry and its initialization rule, recover the
script local at every reached suffix statement. The caller supplies
ordinary identifier semantics. The two scans identify the same local
and constant by their shared statement position in the matched body. -/
def Sound : Prop :=
  ∀ {b : Build} {t : Invoked.Target b} {entries resolved k}
    {d : PathRun.Context b} {tx : Lineage.Tx} {j : Nat} {script lock},
    let c := PathRun.site k d tx t.fn
    let sil := b.api.SourceInst.SilInst
    Invoked.Selected t → Invoked.Origin t entries resolved k →
    StableLocal.Readers sil b.reader (PathRun.view k) → d.call.runtime.entry = true →
    (FixedEnv.scripts k.prefixFacts.current.locals.actors.val)[j]? = some script →
    FixedEnv.Lookup sil b.reader (EntryWindow.prefixModel c) script →
    (∀ ty expr, Fixed.DeclaredConstant b.api b.reader t.contract script.constant.deref ty expr →
      d.initial.frame.globals script.constant.deref = some (d.effects.world.script lock)) →
    ∀ s rt, (PathRun.call k d).runtime.valid s rt →
      rt.frame.globals script.name.deref = some (d.effects.world.script lock)

end EntryFixed
