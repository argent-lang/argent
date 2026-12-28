import SourcePointSpec
import SourceCalls
import ReaderCall
import LogicalReads
import Evaluation

open Aeneas Aeneas.Std Validator TermRun

namespace SourcePoint

theorem sound : Sound := by
  intro b V k tx wire active schema other dst contract helpers scope x y result laws checked run src
  let world := MatchedReply.world tx wire active schema
  have rules := SourceCalls.sound b.values.TermsInst b.names k.bodyFacts.readers.values
    b.model k.bodyFacts.key world other
  obtain ⟨T, m, view, stmt, caller, globals, named, op, prim,
    same, ordinary, generated, readers, interpreted⟩ := laws.ordinary
  subst dst
  let dst := m.dst stmt caller
  have target := ReaderCall.sound (runtime := m) (stmt := stmt) (caller := caller)
    (named := named) (primitive := prim) ordinary.target generated laws.checked laws.catalog
    laws.params readers interpreted laws.literal
  have ctx : LiveCall.Context k tx wire active schema src dst contract helpers :=
    ⟨laws.checked, laws.catalog, rules.source, target⟩
  have dispatch := DispatchLink.sound b.codec k.bodyFacts.readers.codec contract helpers
    b.values.TermsInst b.names k.bodyFacts.readers.values b.model k.bodyFacts.key
    world src dst laws.checked laws.catalog rules.source target
  have point : EntryValue.Point b.values.TermsInst b.names k.bodyFacts.readers.values
      b.model k.bodyFacts.key scope wire.domain src dst x :=
    ⟨⟨laws.bindings, ⟨laws.primitive, rules.andResult, rules.orResult⟩, dispatch, ⟨T, _, _, _, _, ordinary⟩⟩,
      laws.access⟩
  obtain ⟨_, closed, live, access⟩ := point.access
  exact ⟨TermRun.sound _ _ _ _ _ _ _ _ _ checked point.laws closed live access _ run,
    fun path => (LogicalReads.sound ctx checked point run path).2⟩

end SourcePoint
