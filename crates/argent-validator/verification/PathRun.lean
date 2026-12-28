import PathRunSpec
import GuardPrimitives
import SuffixScope
import EntryFrame
import SourceSlots
import DeclaredOutputs

open Aeneas Aeneas.Std Validator

namespace PathRun

/-- Reach the same checked window for every entry mode. -/
theorem start {b : Selection.Build} {k : EntryPath.Cut b} {d : Context b}
    {id entries resolved target eff}
    (checked : EntryPath.Checked id entries resolved target k)
    (entry : d.call.runtime.entry = true) (empty : EntryFrame.Empty d.initial)
    (laws : Setup k d) (run : Runs k d) :
    EntryWindow.Start (window k d eff target) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, checked.coverage, checked.function,
    entry, ?_, ?_, ?_, run⟩
  · exact ⟨laws.calls.expressions, laws.calls.statements⟩
  · exact SuffixScope.sound (view k) d.call.runtime (k.body.val.take k.cursor.val)
      (k.body.val.drop k.cursor.val) d.initial d.final
  · intro mid ran
    exact (EntryFrame.sound (d := view k) (m := d.call.runtime)
      checked.scope entry empty ran).2
      ⟨laws.sourceStack, laws.globals ran⟩

theorem sound : Sound := by
  intro b k d tx id entries resolved target checked laws ledger run
  constructor
  · exact start checked laws.entry laws.targetStack laws.toSetup run
  · obtain ⟨_, emitted, aligned⟩ := laws.declarations
    obtain ⟨source, order⟩ := DeclaredOutputs.sound emitted aligned laws.leader
      checked.outputs checked.current
    have readers := GuardPrimitives.readers laws.readers laws.require
    refine ⟨order, source, laws.leader, checked.outputs, checked.current,
      checked.boundary, laws.readers, laws.targetStack,
      GuardPrimitives.sound laws.entry readers laws.primitives, ?_, ledger,
      SourceSlots.canonical_source d.effects k.group (count d tx)
        k.prefixFacts.current.outputs.val.length (range k)⟩
    -- The same operands serve the guard and the authorized index initializer.
    exact {
      active := fun _ h e => laws.primitives.activeInput h e
      integer := fun _ h e => laws.primitives.integer h e
      subtract := fun _ h e => laws.primitives.subtract h e
      count := fun _ h e => laws.primitives.countOutput h e
      authorized := laws.lookup
    }

end PathRun
