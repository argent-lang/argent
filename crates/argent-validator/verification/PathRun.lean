import PathRunSpec
import SuffixScope
import EntryFrame
import SourceSlots
import DeclaredOutputs

open Aeneas Aeneas.Std Validator

namespace PathRun

theorem sound : Sound := by
  intro b k d tx id entries resolved target checked laws ledger run
  constructor
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, checked.coverage, checked.function,
      laws.entry, ?_, ?_, ?_, run⟩
    · exact ⟨laws.calls.expressions, laws.calls.statements⟩
    · exact SuffixScope.sound (view k) d.call.runtime (k.body.val.take k.cursor.val)
        (k.body.val.drop k.cursor.val) d.initial d.final
    · intro mid ran
      exact (EntryFrame.sound (d := view k) (m := d.call.runtime)
        checked.scope laws.entry laws.targetStack ran).2
        ⟨laws.sourceStack, laws.globals ran⟩
  · obtain ⟨_, emitted, aligned⟩ := laws.declarations
    obtain ⟨source, order⟩ := DeclaredOutputs.sound emitted aligned laws.leader
      checked.outputs checked.current
    exact ⟨order, source, laws.leader, checked.outputs, checked.current,
      checked.boundary, laws.readers, laws.targetStack, laws.guards, laws.values, ledger,
      SourceSlots.canonical_source d.effects d.group (count d tx)
        k.prefixFacts.current.outputs.val.length (range k)⟩

end PathRun
