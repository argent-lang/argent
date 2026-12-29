import EntryReadersSpec
import CodecProgram
import ReaderCall
import SourceCalls

open Aeneas Aeneas.Std Validator

namespace EntryReaders

theorem sound : Sound := by
  intro b t tx i e k accepted selected laws
  obtain ⟨_, _, _, app, bound, actor, lookup, _⟩ := selected
  obtain ⟨⟨helpers, inventory, codec, _⟩, _⟩ :=
    CodecProgram.selected accepted app bound actor lookup
  rw [← laws.readerAligned] at codec
  obtain ⟨named, prim, globals, generated, interpreted, invert⟩ := laws.retained
  have catalog := laws.catalog inventory
  refine ⟨alloc.vec.Vec.deref helpers, ?_⟩
  intro s mid valid stmt l
  obtain ⟨other, authored⟩ := laws.authored stmt l
  rw [authored]
  exact ⟨codec, catalog, (SourceCalls.sound _ _ _ _ _ _ other).source,
    ReaderCall.sound (runtime := e.d.call.runtime) (stmt := s) (caller := mid)
      (named := named) (primitive := prim) (invert valid) generated codec catalog
      laws.params laws.statements interpreted (laws.literal valid)⟩

end EntryReaders
