import EntryFixedSpec
import EntryWindow
import FixedEnv

open Aeneas Aeneas.Std Validator ControlRun

namespace EntryFixed

theorem sound : Sound := by
  intro b t entries resolved k d tx j script lock c sil chosen origin readers mode
    atScript paired lookup initial s rt reached
  obtain ⟨_, _, _, _, _, _, selected, _⟩ := chosen
  obtain ⟨_, first, last, compiled, locals, aliases, before⟩ := origin.checked.locals
  cases Result.ok_injective (selected.symm.trans compiled)
  obtain ⟨mid, front, visit⟩ := reached
  have ran := EntryWindow.annotatePrefix (c := c) front
  have later : PreludeLet.Later (PathRun.view k) (EntryWindow.prefixModel c)
      k.body k.cursor.val mid rt :=
    .inr ⟨_, s, SuffixScope.relabel visit (EntryWindow.prefixModel c).valid⟩
  exact FixedEnv.sound (api := b.prelude) (m := EntryWindow.prefixModel c)
    (w := d.effects.world) readers mode
    origin.checked.retained locals aliases before atScript paired
    origin.checked.fallthrough lookup initial ran later

end EntryFixed
