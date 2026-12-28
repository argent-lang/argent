import PathRunSpec
import GuardPrimitives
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
    have readers : GuardPrimitives.Readers b.api.SourceInst.SilInst b.reader (view k) := by
      refine ⟨laws.require, ?_⟩
      intro s label init stmt
      obtain ⟨cmd, value, binder, binding⟩ := laws.readers.declaration stmt
      have named : label = binder.name := laws.readers.noWrite.binder stmt binding
      exact ⟨cmd, value, binder, binding, named.symm⟩
    refine ⟨order, source, laws.leader, checked.outputs, checked.current,
      checked.boundary, laws.readers, laws.targetStack,
      GuardPrimitives.sound laws.entry readers laws.primitives, ?_, ledger,
      SourceSlots.canonical_source d.effects d.group (count d tx)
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
