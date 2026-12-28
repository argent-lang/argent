import SourcePointSpec
import SourceCalls
import LogicalReads
import Evaluation

open Aeneas Aeneas.Std Validator TermRun

namespace SourcePoint

theorem sound : Sound := by
  intro b V k tx wire active schema other dst contract helpers scope x y result laws checked run src
  let world := MatchedReply.world tx wire active schema
  have rules := SourceCalls.sound b.values.TermsInst b.names k.bodyFacts.readers.values
    b.model k.bodyFacts.key world other
  have ctx : LiveCall.Context k tx wire active schema src dst contract helpers :=
    ⟨laws.checked, laws.catalog, rules.source, laws.target⟩
  have dispatch := DispatchLink.sound b.codec k.bodyFacts.readers.codec contract helpers
    b.values.TermsInst b.names k.bodyFacts.readers.values b.model k.bodyFacts.key
    world src dst laws.checked laws.catalog rules.source laws.target
  have point : EntryValue.Point b.values.TermsInst b.names k.bodyFacts.readers.values
      b.model k.bodyFacts.key scope wire.domain src dst x :=
    ⟨⟨laws.bindings, ⟨laws.primitive, rules.andResult, rules.orResult⟩, dispatch, laws.ordinary⟩,
      laws.access⟩
  obtain ⟨_, closed, live, access⟩ := point.access
  exact ⟨TermRun.sound _ _ _ _ _ _ _ _ _ checked point.laws closed live access _ run,
    fun path => (LogicalReads.sound ctx checked point run path).2⟩

end SourcePoint
