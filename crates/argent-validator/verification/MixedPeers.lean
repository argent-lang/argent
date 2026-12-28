import MixedPeersSpec
import MixedSlots
import PeerDistance

open Aeneas Aeneas.Std Validator

namespace MixedPeers

/-- A singleton declared on either side of the range has the lookup and
actor guard for its original source handle and expected peer. -/
theorem sound : Sound := by
  intro A Decl Input Output Auth Route S E M Id Err Entry EntryModel
    api modelApi reader range j input handle accepted distinct atInput one
  have inside : j.val < reader.handles.len.val := (List.getElem?_eq_some_iff.mp atInput).1
  obtain ⟨slot, read, active, ordinal⟩ := MixedSlots.sound accepted j inside distinct
  refine ReaderPeers.singletonReadWith api modelApi reader j input handle slot
    atInput one read (fun lookup lookupRead => ?_)
  simpa [ordinal, Slice.len] using PeerDistance.sound lookupRead active

end MixedPeers
