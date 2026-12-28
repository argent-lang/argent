import BindReplaySpec
import BindRun
import EntryValue
import BindSlice

open Aeneas Aeneas.Std Validator ControlRun

namespace BindReplay

theorem sound : Sound := by
  intro A R T B C Q M F VF TypeId Ty Field Contract Entry Input Output Auth Route
    CodecContract CodecEntry CodecInput CodecOutput CodecAuth CodecRoute
    S E Authored SourceRoute Key V D
    functionsApi values transitions bindings codec namesApi sourceApi readers names key
    call scripts target node before after cursor next checked laws d l r out related exec
  have shape := checked
  obtain ⟨matched, _, _, _, _, accepted, rfl, first, _⟩ := shape
  obtain ⟨live, result, rfl, run⟩ := BindSlice.run laws.syntaxViews call.flags laws.entry accepted exec
  have sem := laws.primitive first (live first) run
  obtain ⟨st, i, source, aligned⟩ :=
    BindRun.step (src := call.runtime.src) laws.frontend sem
      ⟨fun read pos term => EntryValue.sound.term term (laws.point related read pos (live pos) (.inl rfl)),
        fun read pos hash term => EntryValue.sound.term term
          (laws.point related read pos (live pos) (.inr ⟨_, hash⟩))⟩ checked related run
  exact ⟨_, ⟨st, i, rfl, source⟩, .next aligned⟩

end BindReplay
