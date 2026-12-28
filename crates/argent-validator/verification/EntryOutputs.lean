import EntryOutputsSpec
import EntryWindow
import GuardTrace
import OutputReady
import SourceSlots

open Aeneas Aeneas.Std Validator ControlRun
open EntryRun (Site)
open RouteStep (Invocation)

namespace EntryOutputs

theorem sound : Sound := by
  intro a c p tx site checked body
  obtain ⟨execution⟩ := GuardTrace.execution (body := c.body) site.entry checked.stack
    checked.guards site.ran
  obtain ⟨scans, groups, partition, layout⟩ :=
    OutputReady.sound checked.source checked.leader checked.outputs execution
  obtain ⟨indices, size⟩ := SourceSlots.sound checked.indices (layout p.range checked.order)
  have supplies : RouteBinding.Supplies c (names c p) (AuthRun.positions c.call a.effects) := by
    intro _ s r valid external x l plan visible ys i result _ _ _ _ items named
    cases external with
    | true => exact named
    | false =>
      obtain ⟨⟨handle, atHandle, spelling⟩, evidence⟩ := named
      refine ⟨?_, evidence⟩
      obtain ⟨mid, pre, reached⟩ := (site.visits s r).mp valid
      have later : PreludeLet.Later c.view (EntryWindow.prefixModel c)
          c.body c.cursor.val mid r :=
        .inr ⟨_, s, SuffixScope.relabel reached (EntryWindow.prefixModel c).valid⟩
      obtain ⟨slots, found, bound⟩ := OutputEnv.sound
        (m := EntryWindow.prefixModel c) checked.readers site.entry
        checked.values checked.current checked.boundary scans layout (IndexMap.total checked.ledger)
        (EntryWindow.annotatePrefix (c := c) pre) later atHandle spelling
      rw [indices x l found]
      exact bound
  exact ⟨groups, partition, size, indices, supplies, EntryWindow.sound site body supplies⟩

end EntryOutputs
